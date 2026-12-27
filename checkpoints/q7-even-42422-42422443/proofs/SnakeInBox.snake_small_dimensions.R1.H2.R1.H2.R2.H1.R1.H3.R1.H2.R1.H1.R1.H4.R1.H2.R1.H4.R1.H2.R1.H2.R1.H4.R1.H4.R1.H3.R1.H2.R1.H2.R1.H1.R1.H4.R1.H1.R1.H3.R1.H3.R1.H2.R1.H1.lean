import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s23024 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008913530592428078) (lf 90117) (lf 90117)) (node (lf 12349415590) (lf 138553498501216) (lf 12349415590) (lf 12349415590)) (node (lf 64327135158341) (lf 122609505992784) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672121417788) (lf 7748524324844804292664) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1171471) (lf 1080981571400237142) (lf 1171471) (lf 1171471)) (node (lf 925713) (lf 122608163454984) (lf 925713) (lf 925713)) (node (lf 778319) (lf 91266713174024) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 111057923014730) (lf 3178761) (lf 3178761))) (node (node (lf 12416458901) (lf 8855446040869469945872) (lf 12416458901) (lf 12416458901)) (node (lf 103916332482716) (lf 1004413777510744084) (lf 103916332482716) (lf 103916332482716)) (node (lf 108807751488355205487820840) (lf 90167201529868) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359055)) (node (node (lf 10805813393) (lf 11543412780) (lf 10805813393) (lf 10805813393)) (node (lf 13960298692) (lf 105015709335608) (lf 13960298692) (lf 13960298692)) (node (lf 9224480056519836713138) (lf 7305676355290286866468) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441023))) (node (node (node (lf 1335431) (lf 16107044931) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 8043744299713359953998) (lf 1417261) (lf 1417261)) (node (lf 1843415) (lf 122610311331932) (lf 1843415) (lf 1843415)) (node (lf 1056879) (lf 891816087292264508) (lf 1056879) (lf 1056879))) (node (node (lf 1140957193) (lf 9297861653864642740240) (lf 1140957193) (lf 1140957193)) (node (lf 65424767508531) (lf 122610311200776) (lf 65424767508531) (lf 65424767508531)) (node (lf 827427) (lf 945857082320945160) (lf 827427) (lf 827427)) (lf 3490079)) (node (node (lf 14698111115) (lf 136349911810076) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 882795693293994020) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314407980) (lf 936857579513495564) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3490139)) (node (node (lf 10773348921001831055364) (lf 100067235512366) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092566125297862) (lf 1004417079266902084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 945846088681275428) (lf 8121147495) (lf 8121147495)) (lf 1008895936393117712))) (node (node (node (lf 2483200005) (lf 1080971125167358006) (lf 2483200005) (lf 2483200005)) (node (lf 103365704237220) (lf 1117024657037197396) (lf 103365704237220) (lf 103365704237220)) (node (lf 8191345281055680184474) (lf 6979420168) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 9002902928456405270596) (lf 2056415) (lf 2056415))) (node (node (lf 10403094675) (lf 9297933711458680799248) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297257) (lf 101161445556236) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990819) (lf 936856480001851400) (lf 1990819) (lf 1990819)) (lf 3408175)) (node (node (lf 990879889489084564) (lf 8855211866882985787432) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 963883583311200390) (lf 1098968476817285156) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943791) (lf 747678908983590932) (lf 16040943791) (lf 16040943791)) (lf 3228003)) (node (node (lf 127005875314855) (lf 9298276001523035996206) (lf 127005875314855) (lf 127005875314855)) (node (lf 15101206735) (lf 909835982755938374) (lf 15101206735) (lf 15101206735)) (node (lf 66528440393833) (lf 936839988938145830) (lf 66528440393833) (lf 66528440393833)) (lf 981891931620196380))) (node (node (node (lf 9740061023700435124228) (lf 981897981551394894) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071961176664227982) (lf 105015306608690) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839366271999406669852) (lf 882795691481792520) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056865) (lf 7674755370644922777670) (lf 1056865) (lf 1056865))) (node (node (lf 10537312389) (lf 9150404794865009737744) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 6980100108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134155788124324) (lf 990907372917112840) (lf 134155788124324) (lf 134155788124324)) (lf 3506497)) (node (node (lf 1269911) (lf 123156577386536) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 936853737262678058) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541456) (lf 882786898073387028) (lf 140753663541456) (lf 140753663541456)) (lf 3375481)) (node (node (lf 57727112241161) (lf 138552290541646) (lf 57727112241161) (lf 57727112241161)) (node (lf 102157552558725185994768402) (lf 945866978798223434) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599019) (lf 7305793456577180106802) (lf 16980599019) (lf 16980599019)) (lf 11544059948)))) (node (node (node (node (lf 90119) (lf 1135014320159031342) (lf 90119) (lf 90119)) (node (lf 90068884532266470469812234) (lf 1080963973643927606) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995510293) (lf 1098992666073096272) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224719069) (lf 9002956965054864048184) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9731956875) (lf 1080983770423492698) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 108864469516296) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827023) (lf 93465468026888) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 1098992666073170000) (lf 3244301) (lf 3244301))) (node (node (lf 101165808402580) (lf 6346436651858344083484) (lf 101165808402580) (lf 101165808402580)) (node (lf 1564859) (lf 1004418175557320724) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 846777889042399244) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 15100813457) (lf 136350985551916) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 909830485197799484) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389332) (lf 7231952429390097743908) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 783715955024183312))) (node (node (node (lf 1597579) (lf 16643981379) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 9298122896727891165262) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794139) (lf 14966161512) (lf 1794139) (lf 1794139)) (node (lf 1007711) (lf 945859282820808764) (lf 1007711) (lf 1007711))) (node (node (lf 10738606222) (lf 6715371526736136437776) (lf 10738606222) (lf 10738606222)) (node (lf 135802102669491) (lf 12818677768) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892581) (lf 1098979471933243400) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 33537050976269) (lf 981870486714220572) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 1004411579561197604) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 990907372917112844) (lf 7584211023) (lf 7584211023)) (lf 3277149)) (node (node (lf 774711505958748292) (lf 117659421818926) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8781650092016033906830) (lf 990899676537126980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 1098968476817391652) (lf 7986667575) (lf 7986667575)) (lf 1116999919636250640))) (node (node (node (lf 13221666949) (lf 107214866645050) (lf 13221666949) (lf 13221666949)) (node (lf 103365704237220) (lf 9150566962934502342742) (lf 103365704237220) (lf 103365704237220)) (node (lf 1810525) (lf 846758097832804360) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 936856481880997956) (lf 1958079) (lf 1958079))) (node (node (lf 12013756563) (lf 8855220860888101011472) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 107758515421196) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 107759387836424) (lf 7852597349) (lf 7852597349)) (lf 3326259)) (node (node (lf 990895282853224596) (lf 7600842277067709333544) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 5436399685) (lf 1004410480183771174) (lf 5436399685) (lf 5436399685)) (node (lf 8855513644349823500462) (lf 9002839851673342902292) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178861)) (node (node (lf 8486322021408760414342) (lf 131953610063926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 132505178595473) (lf 990900776048754758) (lf 132505178595473) (lf 132505178595473)) (node (lf 13872528070710259515448) (lf 91266713714726) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 878297596123529256))) (node (node (node (lf 5033517067) (lf 1080977173353726030) (lf 5033517067) (lf 5033517067)) (node (lf 3154452497) (lf 120959097626716) (lf 3154452497) (lf 3154452497)) (node (lf 123709890977949) (lf 90166933094408) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018097) (lf 9002947965552190685254) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237139) (lf 8855364976076177129488) (lf 1237139) (lf 1237139)) (node (lf 4094124077) (lf 134148203995148) (lf 4094124077) (lf 4094124077)) (node (lf 16040911047) (lf 1098999263142838280) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 1564823) (lf 8265069178910537269288) (lf 1564823) (lf 1564823)) (node (lf 12175328519691862294538) (lf 122606955855914) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 9002947938064399990804) (lf 7852679251) (lf 7852679251)) (lf 3506553)) (node (node (lf 31338833158153) (lf 16107044948) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605361377491) (lf 111063493050442) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315707) (lf 891810589734125618) (lf 16846315707) (lf 16846315707)) (lf 107213927120940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431499) (lf 8265123232001670463546) (lf 102815948431499) (lf 102815948431499)) (node (lf 12618104422856248672326) (lf 122609640210514) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153060609606975708) (lf 7305793462074738245692) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11745222795) (lf 1117015865977405536) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 111057050353672) (lf 133603213598867) (lf 133603213598867)) (node (lf 12987084341976450596896) (lf 891810587452260360) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3277077) (lf 1098993765584797778) (lf 3277077) (lf 3277077))) (node (node (lf 6107389979) (lf 756690504942682140) (lf 6107389979) (lf 6107389979)) (node (lf 499745) (lf 122605479460884) (lf 499745) (lf 499745)) (node (lf 16040943787) (lf 103361072824332) (lf 16040943787) (lf 16040943787)) (lf 3359063)) (node (node (lf 417827) (lf 8855256905078282829868) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 103361341546556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028069) (lf 7305793448880598712356) (lf 139104933028069) (lf 139104933028069)) (lf 819744752043212816))) (node (node (node (lf 1089541) (lf 837769597188259894) (lf 1089541) (lf 1089541)) (node (lf 7315234853) (lf 981902372551442516) (lf 7315234853) (lf 7315234853)) (node (lf 104576584825608357357895706) (lf 81365202731016) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093889000144529899614) (lf 103361341620284) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 114359947894926) (lf 8264898028930557345808) (lf 114359947894926) (lf 114359947894926)) (node (lf 9076653869361651925142) (lf 134155384815624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 936852081955274760) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 85837127663781805736280084) (lf 8265123215508996046876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125357547602052) (lf 945846088077295652) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449927727) (lf 1098999263142838284) (lf 7449927727) (lf 7449927727)) (lf 3375457)) (node (node (lf 1026915284114751620) (lf 138550143057966) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465169) (lf 122608700686404) (lf 5436465169) (lf 5436465169)) (node (lf 16712130743) (lf 846767996390572070) (lf 16712130743) (lf 16712130743)) (lf 837759151358033948))) (node (node (node (lf 2617319431) (lf 1080966176089964602) (lf 2617319431) (lf 2617319431)) (node (lf 11142328842320922066958) (lf 8855446081551400173658) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 68725718605909) (lf 990873288056143880) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067577) (lf 945863681135755332) (lf 8658067577) (lf 8658067577))) (node (node (lf 1220629) (lf 9664364560) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446281242) (lf 111057050353676) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7315693637) (lf 990900775847247880) (lf 7315693637) (lf 7315693637)) (lf 3522871)) (node (node (lf 778267) (lf 8855220874082240544808) (lf 778267) (lf 778267)) (node (lf 5436399625) (lf 105014501376038) (lf 5436399625) (lf 5436399625)) (node (lf 62129722695761) (lf 8117414150532183326740) (lf 62129722695761) (lf 62129722695761)) (lf 3342701)) (node (node (lf 31338833174565) (lf 123157785346106) (lf 31338833174565) (lf 31338833174565)) (node (lf 1080987069898670224) (lf 122608834904134) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17249018101) (lf 882798992701292586) (lf 17249018101) (lf 17249018101)) (lf 927848736896958504))) (node (node (node (lf 13624369291) (lf 123156241842260) (lf 13624369291) (lf 13624369291)) (node (lf 7583686673) (lf 81370235961352) (lf 7583686673) (lf 7583686673)) (node (lf 15101304989) (lf 828753594659684360) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 9003002008747719229510) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 1080943082922999824) (lf 12282159251) (lf 12282159251)) (node (lf 4094009373) (lf 1004393986301149204) (lf 4094009373) (lf 4094009373)) (node (lf 15503777959) (lf 882786895388639244) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 8191210140627507527822) (lf 1134999473396285480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698504331) (lf 1004410480989077554) (lf 14698504331) (lf 14698504331)) (node (lf 16846332147) (lf 990873288862040084) (lf 16846332147) (lf 16846332147)) (lf 3375485)) (node (node (lf 7046897705) (lf 136353804124246) (lf 7046897705) (lf 7046897705)) (node (lf 1089990970954113218) (lf 111057922941002) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298289549712696230074) (lf 846777892263657528) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1008913530458210348)))) (node (node (node (node (lf 1335429) (lf 15033720928) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810658) (lf 1008919572671791182) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16577650899) (lf 120959097700444) (lf 16577650899) (lf 16577650899)) (node (lf 1139548161054572732) (lf 8117450201319434911804) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 13892968591) (lf 1135039060579942512) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376418857106) (lf 115455096930312) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101206689) (lf 882806686598234120) (lf 15101206689) (lf 15101206689)) (node (lf 3391773) (lf 1098999263142969436) (lf 3391773) (lf 3391773))) (node (node (lf 14698127515) (lf 95667980976156) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 1004393987374891044) (lf 565315) (lf 565315)) (node (lf 68727060930667) (lf 945863679390810124) (lf 68727060930667) (lf 68727060930667)) (lf 3490135)) (node (node (lf 1466531) (lf 1116987273641623596) (lf 1466531) (lf 1466531)) (node (lf 131405666967751) (lf 909834889686761540) (lf 131405666967751) (lf 131405666967751)) (node (lf 136355885498596) (lf 891802893152731172) (lf 136355885498596) (lf 136355885498596)) (lf 927848735286345744))) (node (node (node (lf 4630585349) (lf 107214598209590) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 1080983764853276756) (lf 59927477723173) (lf 59927477723173)) (node (lf 138003407855819) (lf 107756703023112) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 7748524331441874059332) (lf 2105567) (lf 2105567))) (node (node (lf 5570207763) (lf 6420241635954756255760) (lf 5570207763) (lf 5570207763)) (node (lf 3825655849) (lf 105014500835340) (lf 3825655849) (lf 3825655849)) (node (lf 1990891) (lf 103361341259784) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 103914654638229) (lf 6420241649148895789096) (lf 103914654638229) (lf 103914654638229)) (node (lf 47834057990151) (lf 105014367158308) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194343) (lf 7231862348601457147924) (lf 16175194343) (lf 16175194343)) (lf 3490145)) (node (node (lf 100617059377319) (lf 9150548926545760272430) (lf 100617059377319) (lf 100617059377319)) (node (lf 7584096337) (lf 1098986074036666436) (lf 7584096337) (lf 7584096337)) (node (lf 16577781943) (lf 882796793678037030) (lf 16577781943) (lf 16577781943)) (lf 89620667334684))) (node (node (node (lf 11208417415) (lf 113260637093966) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 9298239996915272777818) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555767837) (lf 747687700647411720) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034801) (lf 9003002007648207601732) (lf 8658034801) (lf 8658034801))) (node (node (lf 1243039678052057092) (lf 131951059927056) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 138001394393267) (lf 122609640030220) (lf 138001394393267) (lf 138001394393267)) (node (lf 6778560549) (lf 936859778536783880) (lf 6778560549) (lf 6778560549)) (lf 3522875)) (node (node (lf 1319063) (lf 102265856147496) (lf 1319063) (lf 1319063)) (node (lf 7046995977) (lf 882798991828877354) (lf 7046995977) (lf 7046995977)) (node (lf 111225898279995991999184976) (lf 7305793440084505690132) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3482023)) (node (node (lf 2751782921) (lf 13825114190) (lf 2751782921) (lf 2751782921)) (node (lf 50033483997203) (lf 1099000917913403462) (lf 50033483997203) (lf 50033483997203)) (node (lf 8389615707) (lf 945849387216158762) (lf 8389615707) (lf 8389615707)) (lf 1008913530189774888))) (node (node (node (lf 9887652990688889487364) (lf 981902379597906006) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583670289) (lf 122606552645640) (lf 7583670289) (lf 7583670289)) (node (lf 1826911) (lf 936839987327189000) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 936859780147445834) (lf 3227907) (lf 3227907))) (node (node (lf 14429905047) (lf 8265105194513416765456) (lf 14429905047) (lf 14429905047)) (node (lf 103916399599773) (lf 1004410478975811604) (lf 103916399599773) (lf 103916399599773)) (node (lf 8121098345) (lf 1098959680723648524) (lf 8121098345) (lf 8121098345)) (lf 3244363)) (node (node (lf 270353) (lf 95669054717996) (lf 270353) (lf 270353)) (node (lf 14832771275) (lf 1004423675128807474) (lf 14832771275) (lf 14832771275)) (node (lf 16577880243) (lf 1098959680724369428) (lf 16577880243) (lf 16577880243)) (lf 3539325)) (node (node (lf 101166412513444) (lf 136354072559706) (lf 101166412513444) (lf 101166412513444)) (node (lf 8929206034056095482002) (lf 990906273606893648) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329366077) (lf 8117450199120411656248) (lf 68727329366077) (lf 68727329366077)) (lf 13087653934))))) (node (node (node (node (node (lf 155653) (lf 1080959579020197934) (lf 155653) (lf 155653)) (node (lf 12349415588) (lf 136355548954736) (lf 12349415588) (lf 12349415588)) (node (lf 46734814781461) (lf 114362027966544) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067245789) (lf 891813888269008952) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3154255887) (lf 1135024766928781398) (lf 3154255887) (lf 3154255887)) (node (lf 11216124825265393434640) (lf 107764957872136) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1843423) (lf 1098969576328445960) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 1098989367538286666) (lf 3211529) (lf 3211529))) (node (node (lf 1319061) (lf 9150593946049359642640) (lf 1319061) (lf 1319061)) (node (lf 138551150198956) (lf 936830092729516052) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925227) (lf 91266444738572) (lf 1925227) (lf 1925227)) (lf 3440975)) (node (node (lf 15100813469) (lf 119858310889516) (lf 15100813469) (lf 15100813469)) (node (lf 14765654218) (lf 122607895380024) (lf 14765654218) (lf 14765654218)) (node (lf 2007157) (lf 765702103586127908) (lf 2007157) (lf 2007157)) (lf 3506559))) (node (node (node (lf 1597575) (lf 16107724912) (lf 1597575) (lf 1597575)) (node (lf 3020251173) (lf 8265105228598277226574) (lf 3020251173) (lf 3020251173)) (node (lf 2040023) (lf 1099000919389798492) (lf 2040023) (lf 2040023)) (node (lf 1056863) (lf 909830485801779260) (lf 1056863) (lf 1056863))) (node (node (lf 44531361882121) (lf 6346436645261274316816) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512781245968695318) (lf 12818645000) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 876647) (lf 990893079265738760) (lf 876647) (lf 876647)) (lf 3522847)) (node (node (lf 14698373275) (lf 138548935098396) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 1004410480049553444) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590572) (lf 108858631045132) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539291)) (node (node (lf 10773348923200854310916) (lf 102266258800686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8191291231262545068174) (lf 945863686705791044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 990882084955062308) (lf 8121147479) (lf 8121147479)) (lf 1008913528579162128))) (node (node (node (lf 4630683653) (lf 927843788759089210) (lf 4630683653) (lf 4630683653)) (node (lf 103365704237220) (lf 1135039055815114836) (lf 103365704237220) (lf 103365704237220)) (node (lf 9224371956933029675162) (lf 7247855624) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 909834883848290372) (lf 2023663) (lf 2023663))) (node (node (lf 12013707411) (lf 95667175669776) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 122607894986764) (lf 16711622839) (lf 16711622839)) (node (lf 8929278100447367282850) (lf 945863679390810120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211569)) (node (node (lf 8117414157133615939732) (lf 9150359772062875484200) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035941177349128326) (lf 1099000915631702052) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 9002758786880050085908) (lf 16040911055) (lf 16040911055)) (lf 3309923)) (node (node (lf 100617059360903) (lf 12214501430) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174948559) (lf 936857580520210502) (lf 16174948559) (lf 16174948559)) (node (lf 70926621122665) (lf 945847188192903206) (lf 70926621122665) (lf 70926621122665)) (lf 1008892084880695324))) (node (node (node (lf 1138699) (lf 1008919577168183374) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 105015709261880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839492374438441811996) (lf 891802890870751240) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249050873) (lf 909835983359918150) (lf 17249050873) (lf 17249050873))) (node (node (lf 85771907383428) (lf 927820693713305616) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 14966128652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 115455700910088) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 1269903) (lf 131952670539816) (lf 1269903) (lf 1269903)) (node (lf 12175328519692063694914) (lf 936842187357421610) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 140753663541456) (lf 9002893894868871446548) (lf 140753663541456) (lf 140753663541456)) (lf 3424633)) (node (node (lf 3825541157) (lf 14362001492) (lf 3825541157) (lf 3825541157)) (node (lf 102158438002440724053245970) (lf 1004418179181199434) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599003) (lf 7748515314347014651954) (lf 16980599003) (lf 16980599003)) (lf 13087637548)))) (node (node (node (node (lf 155655) (lf 13087719478) (lf 155655) (lf 155655)) (node (lf 102816082665643) (lf 8855401025763917086774) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045589) (lf 990907373118521426) (lf 64327672045589) (lf 64327672045589)) (node (lf 141304224719037) (lf 990893080071340088) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9731956871) (lf 1135026965952036954) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 108858027065352) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12987084341976450695248) (lf 93465736462344) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293453) (lf 1098992666073202768) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 6420223628153316507676) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 990873288258060308) (lf 1564855) (lf 1564855)) (node (lf 7449960523) (lf 882806686598234124) (lf 7449960523) (lf 7449960523)) (lf 3227987)) (node (node (lf 303139) (lf 138550008840236) (lf 303139) (lf 303139)) (node (lf 61028331806795) (lf 936852082962071612) (lf 61028331806795) (lf 61028331806795)) (node (lf 13724918087124272316500) (lf 828752498369429540) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 878297594512916496))) (node (node (node (lf 1335443) (lf 16644595832) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 8265123242996786741326) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398278219) (lf 134148204068959) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 9002956967253887303740) (lf 974959) (lf 974959))) (node (node (lf 114359947894926) (lf 7600815242275805528080) (lf 114359947894926) (lf 114359947894926)) (node (lf 135801968418983) (lf 7248535560) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925349) (lf 882808885621522440) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 51129237020685) (lf 1008892084881096732) (lf 51129237020685) (lf 51129237020685)) (node (lf 6778691653) (lf 909817291058266148) (lf 6778691653) (lf 6778691653)) (node (lf 7584210991) (lf 115455700910092) (lf 7584210991) (lf 7584210991)) (lf 3293533)) (node (node (lf 1026915284316102818) (lf 123156980039726) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1712209) (lf 1004423676336767044) (lf 1712209) (lf 1712209)) (node (lf 16712130803) (lf 765703203097755686) (lf 16712130803) (lf 16712130803)) (lf 1135014318145765392))) (node (node (node (lf 13221798021) (lf 963877535123947578) (lf 13221798021) (lf 13221798021)) (node (lf 12617883812) (lf 9298140915524447191126) (lf 12617883812) (lf 12617883812)) (node (lf 53332555817045) (lf 882786895388639240) (lf 53332555817045) (lf 53332555817045)) (node (lf 1827007) (lf 9002947964452679057476) (lf 1827007) (lf 1827007))) (node (node (lf 14161240211) (lf 100065222246416) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 122608700391436) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 1098986069003108360) (lf 7047258181) (lf 7047258181)) (lf 3359031)) (node (node (lf 270359) (lf 783718699776720936) (lf 270359) (lf 270359)) (node (lf 7047012421) (lf 1004411579695415334) (lf 7047012421) (lf 7047012421)) (node (lf 1974385) (lf 7231970434992514236436) (lf 1974385) (lf 1974385)) (lf 3244397)) (node (node (lf 8486322024707295297670) (lf 136351656640566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16175079633) (lf 1004423676470984774) (lf 16175079633) (lf 16175079633)) (node (lf 13872528070710259417144) (lf 1098969576328986662) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 11275624488))) (node (node (node (lf 11476787339) (lf 1135020368882270286) (lf 11476787339) (lf 11476787339)) (node (lf 7583686697) (lf 12817891336) (lf 7583686697) (lf 7583686697)) (node (lf 16980353243) (lf 90167201529864) (lf 16980353243) (lf 16980353243)) (node (lf 17249018081) (lf 8117513257211776352326) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237127) (lf 9150512881256066826256) (lf 1237127) (lf 1237127)) (node (lf 4094124061) (lf 134155384815628) (lf 4094124061) (lf 4094124061)) (node (lf 16040911015) (lf 7248609288) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 1826967) (lf 981877083783987240) (lf 1826967) (lf 1826967)) (node (lf 14698537163) (lf 105014769844266) (lf 14698537163) (lf 14698537163)) (node (lf 7852679219) (lf 8117513229723985657876) (lf 7852679219) (lf 7852679219)) (lf 3539321)) (node (node (lf 57728185999397) (lf 16912449620) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953375891) (lf 111057654505546) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250203) (lf 945853785262669874) (lf 16846250203) (lf 16846250203)) (lf 963877534184423468)))) (node (node (node (node (lf 1106053) (lf 14362632278) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 9298167921729048674362) (lf 129205167038635) (lf 129205167038635)) (node (lf 12618104422856248672278) (lf 115455969452114) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606975676) (lf 7453367414664683094076) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 13892706443) (lf 1135030262339436640) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 122609103093768) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101305041) (lf 945853783786012680) (lf 15101305041) (lf 15101305041)) (node (lf 3293461) (lf 1098993765584830546) (lf 3293461) (lf 3293461))) (node (node (lf 10537361555) (lf 8264898035527627112476) (lf 10537361555) (lf 10537361555)) (node (lf 466977) (lf 81371108990996) (lf 466977) (lf 466977)) (node (lf 16846250187) (lf 103361341259788) (lf 16846250187) (lf 16846250187)) (lf 3408215)) (node (node (lf 1351843) (lf 9150404810258172526636) (lf 1351843) (lf 1351843)) (node (lf 114912858300615) (lf 891820491177246788) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982863588) (lf 882795693897973796) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 878301992559493136))) (node (node (node (lf 872488965) (lf 927841589735833654) (lf 872488965) (lf 872488965)) (node (lf 4094009357) (lf 1008923970718318676) (lf 4094009357) (lf 4094009357)) (node (lf 121510733439179) (lf 91262015340552) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 1098981670956892220) (lf 2105595) (lf 2105595))) (node (node (lf 13959954577) (lf 8855193839290336739344) (lf 13959954577) (lf 13959954577)) (node (lf 9076653869361651826838) (lf 81370235961356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 945859281344233480) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 85837127663781805736280076) (lf 9298140883638609985564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 1004418176631062564) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 7248609292) (lf 7449731119) (lf 7449731119)) (lf 3408225)) (node (node (lf 1368103) (lf 9150512897748741242926) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 107764958199876) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880279) (lf 7305793449980110340134) (lf 16577880279) (lf 16577880279)) (lf 878304192388087836))) (node (node (node (lf 4764803079) (lf 1080971125435793466) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 9150593986731289870426) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398294557) (lf 81370839941128) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067569) (lf 9002956971651933814852) (lf 8658067569) (lf 8658067569))) (node (node (lf 1243008891726479364) (lf 117657408552976) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11585104750433446215706) (lf 114355585286156) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7315693605) (lf 108858631045128) (lf 7315693605) (lf 7315693605)) (lf 3359035)) (node (node (lf 188431) (lf 9150368779262130241576) (lf 188431) (lf 188431)) (node (lf 7047012361) (lf 105014501408806) (lf 7047012361) (lf 7047012361)) (node (lf 7584194665) (lf 846758100785922068) (lf 7584194665) (lf 7584194665)) (lf 3244399)) (node (node (lf 22542605918217) (lf 131953878499386) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 108864469827654) (lf 1728595) (lf 1728595)) (node (lf 16712114361) (lf 891806191687614506) (lf 16712114361) (lf 16712114361)) (lf 107213658685480))) (node (node (node (lf 13624500363) (lf 123158389325908) (lf 13624500363) (lf 13624500363)) (node (lf 368681) (lf 122605478772744) (lf 368681) (lf 368681)) (node (lf 139103322218653) (lf 846767993437601800) (lf 139103322218653) (lf 139103322218653)) (node (lf 3187075) (lf 108858899759174) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 1116971880478834704) (lf 14429642899) (lf 14429642899)) (node (lf 8389107757) (lf 1004396185324437524) (lf 8389107757) (lf 8389107757)) (node (lf 1108016365720617126) (lf 945837291111350284) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162439)) (node (node (lf 2214830097) (lf 8265123222106065813544) (lf 2214830097) (lf 2214830097)) (node (lf 15772246155) (lf 1004411580500721714) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 9003001981259928535060) (lf 16443662547) (lf 16443662547)) (lf 3391869)) (node (node (lf 7046766601) (lf 138552827412566) (lf 7046766601) (lf 7046766601)) (node (lf 981902380672499858) (lf 1098989367538212938) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2072701) (lf 7305793459875714990136) (lf 2072701) (lf 2072701)) (lf 1080958479508570156)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 1080977167783460942) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16577650887) (lf 120953259155548) (lf 16577650887) (lf 16577650887)) (node (lf 1153060609204125884) (lf 882808888037507132) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 7600842263877932630150) (lf 6198808649475800924176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 122609640030216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9445746397716005126304) (lf 891813885987192840) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490077) (lf 134148204101736) (lf 3490077) (lf 3490077))) (node (node (lf 12550627475) (lf 102265050841116) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 1004396186398179364) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 107759119400972) (lf 68727060930605) (lf 68727060930605)) (lf 3539287)) (node (node (lf 1351717) (lf 8855419034664868462636) (lf 1351717) (lf 1351717)) (node (lf 114912858267791) (lf 909834883244310596) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554908754148) (lf 891802893421166628) (lf 138554908754148) (lf 138554908754148)) (lf 107212048072720))) (node (node (node (lf 1409392645) (lf 981884785264377910) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 1135026961187029076) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410684874907) (lf 108856348868616) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 8117459212916736180292) (lf 2105535) (lf 2105535))) (node (node (lf 3422773267) (lf 94567664025616) (lf 3422773267) (lf 3422773267)) (node (lf 8120639543) (lf 122606686879756) (lf 8120639543) (lf 8120639543)) (node (lf 1925315) (lf 1098981670956531720) (lf 1925315) (lf 1925315)) (lf 3195179)) (node (node (lf 121506840682645) (lf 94569274638376) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 90166933577764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194319) (lf 738671709728833556) (lf 16175194319) (lf 16175194319)) (lf 3514795)) (node (node (lf 96218610196615) (lf 9298140893534214635566) (lf 96218610196615) (lf 96218610196615)) (node (lf 6510223377) (lf 1098986069003329604) (lf 6510223377) (lf 6510223377)) (node (lf 16577650871) (lf 9002893904764476096550) (lf 16577650871) (lf 16577650871)) (lf 107212853379100))) (node (node (node (lf 13355901063) (lf 113262784577614) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 9150666047623862812768) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057693) (lf 765702099425329160) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 107759388131396) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182981046450943836164) (lf 136349106503696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399583387) (lf 120952655151116) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443547845) (lf 111057654333448) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 1319055) (lf 113260972589096) (lf 1319055) (lf 1319055)) (node (lf 7047094281) (lf 1004410480452206634) (lf 7047094281) (lf 7047094281)) (node (lf 140753663541456) (lf 7748515297854340235284) (lf 140753663541456) (lf 140753663541456)) (lf 3277173)) (node (node (lf 7046766631) (lf 123159127523406) (lf 7046766631) (lf 7046766631)) (node (lf 63228026216531) (lf 936859785985917002) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615675) (lf 990885383489945642) (lf 8389615675) (lf 8389615675)) (lf 1080956280485314600))) (node (node (node (lf 9887652997286160605194) (lf 1008923977362178134) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 335889) (lf 105014500835336) (lf 335889) (lf 335889)) (node (lf 794719) (lf 945847186716147720) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 9002947967751213940810) (lf 3285391) (lf 3285391))) (node (node (lf 12416376981) (lf 8855401004873196158992) (lf 12416376981) (lf 12416376981)) (node (lf 139100906021037) (lf 891794096455729172) (lf 139100906021037) (lf 139100906021037)) (node (lf 66528037642281) (lf 765702099425329164) (lf 66528037642281) (lf 66528037642281)) (lf 3260747)) (node (node (lf 6509830161) (lf 8855220876281263800364) (lf 6509830161) (lf 6509830161)) (node (lf 14832722117) (lf 97863514972210) (lf 14832722117) (lf 14832722117)) (node (lf 16846315731) (lf 6789149506826970382372) (lf 16846315731) (lf 16846315731)) (lf 3359103)) (node (node (lf 101166412513444) (lf 138553095848026) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132995625029) (lf 1004423677142073424) (lf 51132995625029) (lf 51132995625029)) (node (lf 68726792364093) (lf 882806689014251576) (lf 68726792364093) (lf 68726792364093)) (lf 878304193596047406))))) (node (node (node (node (node (lf 286725) (lf 1080971124630487086) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 138554572243056) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 114356457824336) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067245757) (lf 9002902921859335503928) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5301739535) (lf 1008926174237950042) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 107758515421192) (lf 1466419) (lf 1466419)) (node (lf 1827035) (lf 882798990016725000) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 1098989367538319434) (lf 3178765) (lf 3178765))) (node (node (lf 1515669) (lf 9298167898639304491024) (lf 1515669) (lf 1515669)) (node (lf 138551150198940) (lf 1004417076045676564) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449976939) (lf 93465468026892) (lf 7449976939) (lf 7449976939)) (lf 3457359)) (node (node (lf 1319057) (lf 123156845821996) (lf 1319057) (lf 1319057)) (node (lf 14765605060) (lf 882810542942093372) (lf 14765605060) (lf 14765605060)) (node (lf 68727329415253) (lf 765702103854563364) (lf 68727329415253) (lf 68727329415253)) (lf 878294295977984016))) (node (node (node (lf 1204363) (lf 16643981347) (lf 1204363) (lf 1204363)) (node (lf 3020251149) (lf 8855401038958056620110) (lf 3020251149) (lf 3020251149)) (node (lf 2040033) (lf 12818677864) (lf 2040033) (lf 2040033)) (node (lf 1007735) (lf 936852083566051388) (lf 1007735) (lf 1007735))) (node (node (lf 2214731789) (lf 6420223621556246741008) (lf 2214731789) (lf 2214731789)) (node (lf 11437512781245968597014) (lf 6980100104) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 942187) (lf 101162049536008) (lf 942187) (lf 942187)) (lf 3178789)) (node (node (lf 8043618171440365453450) (lf 7896134290838605381660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 891817740586237988) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314358828) (lf 111057654333452) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178845)) (node (node (lf 95119098552453) (lf 113261375242286) (lf 95119098552453) (lf 95119098552453)) (node (lf 8781650092566125297806) (lf 945863680263340100) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147447) (lf 90167202086948) (lf 8121147447) (lf 8121147447)) (lf 1080953530431176720))) (node (node (node (lf 4630814725) (lf 927848738104918074) (lf 4630814725) (lf 4630814725)) (node (lf 11611226276) (lf 8265123247394833252438) (lf 11611226276) (lf 11611226276)) (node (lf 9224371956933029609626) (lf 738671705165299720) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 909834884116725828) (lf 2023647) (lf 2023647))) (node (node (lf 14161191059) (lf 783705505637187600) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 103360468844556) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 990899676335603720) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 990895282853224602) (lf 9297933724652820332584) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1035945575395639430) (lf 1004400584578973734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 7231952420594004721684) (lf 16040911023) (lf 16040911023)) (lf 3342691)) (node (node (lf 8486322024707362447522) (lf 117659958689846) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027448465) (lf 1004417079401119814) (lf 14027448465) (lf 14027448465)) (node (lf 66528306077753) (lf 9002956955159259398182) (lf 66528306077753) (lf 66528306077753)) (lf 1080971123422527516))) (node (node (node (lf 2885787659) (lf 1008919579315667022) (lf 2885787659) (lf 2885787659)) (node (lf 385069) (lf 107764958093380) (lf 385069) (lf 385069)) (node (lf 15101305051) (lf 936838887815544840) (lf 15101305051) (lf 15101305051)) (node (lf 17249050865) (lf 936857581124190278) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237015) (lf 7896134284241535614992) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 12818677772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 1098993765584617480) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 1826971) (lf 136350717116456) (lf 1826971) (lf 1826971)) (node (lf 12175256455500754599946) (lf 1004423674591936554) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17181843664) (lf 891794097059708948) (lf 17181843664) (lf 17181843664)) (lf 3449251)) (node (node (lf 2751766537) (lf 14630469716) (lf 2751766537) (lf 2751766537)) (node (lf 102158438020455122562727954) (lf 990902975072010314) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980598971) (lf 882803390479368242) (lf 16980598971) (lf 16980598971)) (lf 819749701120606252)))) (node (node (node (node (lf 155659) (lf 13087752250) (lf 155659) (lf 155659)) (node (lf 96218878664843) (lf 8265123229802647207990) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135043605) (lf 1004423677276291154) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224522429) (lf 101162318364728) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745239183) (lf 1080987066810892384) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 122608834625544) (lf 102816619585683) (lf 102816619585683)) (node (lf 12987084341976450695200) (lf 846774590507466760) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326221) (lf 990907373722501202) (lf 3326221) (lf 3326221))) (node (node (lf 3959660571) (lf 92369446043676) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 1004423673115541524) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 101162049536012) (lf 7181262891) (lf 7181262891)) (lf 3277139)) (node (node (lf 319523) (lf 819749695819005996) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 103361073111100) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936101522781798484) (lf 846766896878944292) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 10939924496))) (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (node (lf 4094009381) (lf 8855446074954330406990) (lf 4094009381) (lf 4094009381)) (node (lf 67626206978123) (lf 134155384815720) (lf 67626206978123) (lf 67626206978123)) (node (lf 974943) (lf 990895279094595644) (lf 974943) (lf 974943))) (node (node (lf 13959831694) (lf 756683907872915472) (lf 13959831694) (lf 13959831694)) (node (lf 7010591510958326464662) (lf 14966161416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 891816085010481160) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 51131384569877) (lf 1080949679992766492) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940565910645915652) (lf 936838888822538276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960527) (lf 1098993765584617484) (lf 7449960527) (lf 7449960527)) (lf 3342685)) (node (node (lf 8412490009117514285188) (lf 131953073193006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510223439) (lf 107764958167108) (lf 6510223439) (lf 6510223439)) (node (lf 16712130791) (lf 801732000116785190) (lf 16712130791) (lf 16712130791)) (lf 13087506460))) (node (node (node (lf 107763146588293) (lf 981886984287633466) (lf 107763146588293) (lf 107763146588293)) (node (lf 1433647) (lf 8855446079352376918102) (lf 1433647) (lf 1433647)) (node (lf 68725987057755) (lf 891794094777597960) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 8117513256112264724548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161436819) (lf 102264245534736) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487963) (lf 122608834625548) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047258149) (lf 909835981346619400) (lf 7047258149) (lf 7047258149)) (lf 3408183)) (node (node (lf 778273) (lf 7895990182247599030312) (lf 778273) (lf 778273)) (node (lf 4765294601) (lf 1004418176765280294) (lf 4765294601) (lf 4765294601)) (node (lf 7584211053) (lf 7453331363877431509012) (lf 7584211053) (lf 7584211053)) (lf 3260781)) (node (node (lf 1384489) (lf 138550679928886) (lf 1384489) (lf 1384489)) (node (lf 15101206673) (lf 108864469794886) (lf 15101206673) (lf 15101206673)) (node (lf 16712130805) (lf 7305793452179133595690) (lf 16712130805) (lf 16712130805)) (lf 878301994170105896))) (node (node (node (lf 13624270987) (lf 117660831105108) (lf 13624270987) (lf 13624270987)) (node (lf 385041) (lf 6375440392) (lf 385041) (lf 385041)) (node (lf 14832853149) (lf 765703198936973320) (lf 14832853149) (lf 14832853149)) (node (lf 17248952545) (lf 945864780378947654) (lf 17248952545) (lf 17248952545))) (node (node (lf 1499287) (lf 981863889644453904) (lf 1499287) (lf 1499287)) (node (lf 8389107771) (lf 738671709124853780) (lf 8389107771) (lf 8389107771)) (node (lf 16577781959) (lf 134148204068872) (lf 16577781959) (lf 16577781959)) (lf 3260741)) (node (node (lf 1564815) (lf 1008898681950863400) (lf 1564815) (lf 1564815)) (node (lf 15772278987) (lf 122606955888682) (lf 15772278987) (lf 15772278987)) (node (lf 7718199347) (lf 945837292588253204) (lf 7718199347) (lf 7718199347)) (lf 3187075)) (node (node (lf 57727112224777) (lf 123159664394326) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092909203) (lf 122609103339594) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846250171) (lf 7231970454783723536440) (lf 16846250171) (lf 16846250171)) (lf 981879287706239020)))) (node (node (node (node (lf 1138821) (lf 14362894422) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 963883575726997582) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248573974) (lf 122609640243282) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445872513900345000124) (lf 7674728343549600366652) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745222791) (lf 1135030264486920288) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620322978) (lf 114355585286152) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 17248821469) (lf 97863514603528) (lf 17248821469) (lf 17248821469)) (node (lf 3326229) (lf 120953527664732) (lf 3326229) (lf 3326229))) (node (node (lf 10537361547) (lf 94568469331996) (lf 10537361547) (lf 10537361547)) (node (lf 1056825) (lf 122605479493652) (lf 1056825) (lf 1056825)) (node (lf 15772246187) (lf 1098981670956531724) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 1368227) (lf 8855274919476792344620) (lf 1368227) (lf 1368227)) (node (lf 131405666967755) (lf 891820484734795844) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135043461982863588) (lf 882795694166409252) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 878304191582781456))) (node (node (node (lf 1409359877) (lf 927848737836482614) (lf 1409359877) (lf 1409359877)) (node (lf 7315365933) (lf 1080981565829988436) (lf 7315365933) (lf 7315365933)) (node (lf 138003542139091) (lf 101158827950088) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 7453376426261984362564) (lf 2105591) (lf 2105591))) (node (node (lf 1204243) (lf 9150341744470226436112) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 122605478772748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 990895278289027080) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 103914386186389) (lf 8855446047466539712540) (lf 103914386186389) (lf 103914386186389)) (node (lf 5839118407) (lf 990882084351082532) (lf 5839118407) (lf 5839118407)) (node (lf 110620845065368920025317422) (lf 134148204068876) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3440993)) (node (node (lf 88859811084653856798556166) (lf 1008901980485746734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412305) (lf 107759388057668) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 7748515307749944885286) (lf 16577880247) (lf 16577880247)) (lf 927831143905607708))) (node (node (node (lf 11208351879) (lf 1135009371618508858) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 9298167939321234718810) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 81371108376584) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 990899677141106756) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182981046450943836164) (lf 119856431841296) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 122609505796108) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 108858899480584) (lf 7852564549) (lf 7852564549)) (lf 3391803)) (node (node (lf 10551960966120767406094) (lf 9297942731852075089960) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7047094341) (lf 1099000915765919782) (lf 7047094341) (lf 7047094341)) (node (lf 7584194641) (lf 846758101054357524) (lf 7584194641) (lf 7584194641)) (lf 3285391)) (node (node (lf 57727112241189) (lf 136351925076026) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618231379) (lf 108858899685446) (lf 50033618231379) (lf 50033618231379)) (node (lf 17249018041) (lf 891806191956049962) (lf 17249018041) (lf 17249018041)) (lf 963877533915988008))) (node (node (node (lf 24740957921293) (lf 131948912214051) (lf 24740957921293) (lf 24740957921293)) (node (lf 368657) (lf 105014366601224) (lf 368657) (lf 368657)) (node (lf 16980353181) (lf 882796790993436680) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 1098987168515031110) (lf 3195139) (lf 3195139))) (node (node (lf 12282159239) (lf 1134986279256752144) (lf 12282159239) (lf 12282159239)) (node (lf 8389107741) (lf 1004400583371014164) (lf 8389107741) (lf 8389107741)) (node (lf 7584161895) (lf 990873288056143884) (lf 7584161895) (lf 7584161895)) (lf 3457353)) (node (node (lf 270365) (lf 8855419032465845207080) (lf 270365) (lf 270365)) (node (lf 8634058124478159274122) (lf 909824987639660594) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 81371109064724) (lf 16443662515) (lf 16443662515)) (lf 3416479)) (node (node (lf 57728185999369) (lf 123159932829786) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089988771729391762) (lf 945870277333106768) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727732019293) (lf 7674728341350577111096) (lf 68727732019293) (lf 68727732019293)) (lf 1080971124496269356)))) (node (node (node (node (lf 1138823) (lf 16107044899) (lf 1138823) (lf 1138823)) (node (lf 8633913990596238000266) (lf 1117005965339295822) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9076798001593970114710) (lf 122610311299164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056891) (lf 882808888305942588) (lf 1056891) (lf 1056891))) (node (node (lf 1187857) (lf 85771570872336) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 120959097602056) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 909828284765110280) (lf 843877) (lf 843877)) (lf 3522845)) (node (node (lf 14698111123) (lf 10469670940) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 1004400584444756004) (lf 614467) (lf 614467)) (node (lf 13429788193594314408036) (lf 107759387836428) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359067)) (node (node (lf 10773096719422698307588) (lf 8855446056262632734764) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 131405532717255) (lf 1004413780731969604) (lf 131405532717255) (lf 131405532717255)) (node (lf 138555110105316) (lf 909817291662245924) (lf 138555110105316) (lf 138555110105316)) (lf 963859940119330832))) (node (node (node (lf 2483134469) (lf 981891933365026870) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723149) (lf 1080987063388209236) (lf 59927477723149) (lf 59927477723149)) (node (lf 138003407790235) (lf 114354578096136) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 891820485338775620) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 8264916043329066860560) (lf 5570453523) (lf 5570453523)) (node (lf 8120639529) (lf 105014769303564) (lf 8120639529) (lf 8120639529)) (node (lf 1925283) (lf 891820483057057800) (lf 1925283) (lf 1925283)) (lf 3244331)) (node (node (lf 121508719730837) (lf 6715389554328785485864) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 122606553202724) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194287) (lf 7231871355800711905300) (lf 16175194287) (lf 16175194287)) (lf 3539297)) (node (node (lf 127005338443943) (lf 8855446057362144362542) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965201) (lf 1099000917779185732) (lf 7583965201) (lf 7583965201)) (node (lf 9150697582724241866934) (lf 891803992664358950) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 963877533110681628))) (node (node (node (lf 13356032135) (lf 963883583041880142) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 9298240000213807661152) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718556701) (lf 828752495148040200) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056889) (lf 1098986069003403332) (lf 1056889) (lf 1056889))) (node (node (lf 1243039678521843716) (lf 138548129792016) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 7010609527555859234970) (lf 122610311200780) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547813) (lf 114356189265928) (lf 16443547813) (lf 16443547813)) (lf 3375425)) (node (node (lf 1564833) (lf 11274977320) (lf 1564833) (lf 1564833)) (node (lf 1477237857751449608) (lf 891817740988891178) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 17181843694) (lf 8117450179329202356244) (lf 17181843694) (lf 17181843694)) (lf 3309941)) (node (node (lf 31338833174537) (lf 131955220676686) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618214931) (lf 936859779543466058) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255135803) (lf 93465736970282) (lf 8255135803) (lf 8255135803)) (lf 1080971124227833896))) (node (node (node (lf 9887652997285959254020) (lf 1080981565829988387) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 925737) (lf 122606686879752) (lf 925737) (lf 925737)) (node (lf 778331) (lf 990883183660941320) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 990902975675990090) (lf 3318163) (lf 3318163))) (node (node (lf 1237141) (lf 8265123208911926280208) (lf 1237141) (lf 1237141)) (node (lf 139100906021021) (lf 1004411578487455764) (lf 139100906021021) (lf 139100906021021)) (node (lf 7584161833) (lf 846766893925957644) (lf 7584161833) (lf 7584161833)) (lf 3293515)) (node (node (lf 794657) (lf 100067101294636) (lf 794657) (lf 794657)) (node (lf 14832771269) (lf 122607492726834) (lf 14832771269) (lf 14832771269)) (node (lf 16846315699) (lf 7674593222366639472676) (lf 16846315699) (lf 16846315699)) (lf 3383707)) (node (node (lf 11342758052) (lf 131956428636256) (lf 11342758052) (lf 11342758052)) (node (lf 64327672045651) (lf 114362027933776) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658419804) (lf 882806689282687032) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 927848737299611694))))) (node (node (node (node (node (lf 548869) (lf 1116999921649516590) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 138555109113976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045637) (lf 122609506025552) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067049149) (lf 936849884542795832) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5301985295) (lf 1008926176385433690) (lf 5301985295) (lf 5301985295)) (node (lf 63225878470707) (lf 122608700391432) (lf 63225878470707) (lf 63225878470707)) (node (lf 1827031) (lf 891806189405683720) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 114356457898064) (lf 3195149) (lf 3195149))) (node (node (lf 1515681) (lf 9298275985030361579536) (lf 1515681) (lf 1515681)) (node (lf 138551150084252) (lf 945837291984273428) (lf 138551150084252) (lf 138551150084252)) (node (lf 7315742795) (lf 93465736462348) (lf 7315742795) (lf 7315742795)) (lf 3490127)) (node (node (lf 1843361) (lf 131952938975276) (lf 1843361) (lf 1843361)) (node (lf 14765654212) (lf 882808887433527356) (lf 14765654212) (lf 14765654212)) (node (lf 68727597867093) (lf 6936804524210208047140) (lf 68727597867093) (lf 68727597867093)) (lf 774708755769425936))) (node (node (node (lf 1335435) (lf 16644333688) (lf 1335435) (lf 1335435)) (node (lf 7315234859) (lf 9150548944137946316878) (lf 7315234859) (lf 7315234859)) (node (lf 16644833494) (lf 7248609375) (lf 16644833494) (lf 16644833494)) (node (lf 1007727) (lf 936852083834486844) (lf 1007727) (lf 1007727))) (node (node (lf 5435957261) (lf 92368640737296) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 14966128648) (lf 101717107957927) (lf 101717107957927)) (node (lf 106994141370981130044981282) (lf 101162317971464) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)) (node (node (lf 1286173) (lf 8265069172313467502620) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 891802892548751396) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 114356189265932) (lf 1957999) (lf 1957999)) (lf 3244381)) (node (node (lf 125905692598437) (lf 11677630510) (lf 125905692598437) (lf 125905692598437)) (node (lf 8781650092566125265038) (lf 1004418178778546244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798647) (lf 1098968476817358884) (lf 7986798647) (lf 7986798647)) (lf 1080971122617221136))) (node (node (node (lf 11074183301) (lf 102265520816186) (lf 11074183301) (lf 11074183301)) (node (lf 12617883818) (lf 8855419057754612645974) (lf 12617883818) (lf 12617883818)) (node (lf 9224371956382669815962) (lf 747678904554258440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 936856481612562500) (lf 1958111) (lf 1958111))) (node (node (lf 12013723795) (lf 8264925050528321617936) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475176) (lf 107764957872140) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315726437) (lf 107759119400968) (lf 7315726437) (lf 7315726437)) (lf 3162419)) (node (node (lf 990895282651873428) (lf 95668786282536) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8486466157489704943750) (lf 882796792805621798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 7748461254658811691028) (lf 16040714415) (lf 16040714415)) (lf 3211625)) (node (node (lf 8486285992611741450374) (lf 119858981978166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 123709085573265) (lf 1004418178912763974) (lf 123709085573265) (lf 123709085573265)) (node (lf 13872528070710259515496) (lf 990883184466690086) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1134996726765027356))) (node (node (node (lf 5033271307) (lf 1080977171206242382) (lf 5033271307) (lf 5033271307)) (node (lf 385065) (lf 115461539487826) (lf 385065) (lf 385065)) (node (lf 139103322218715) (lf 990882084149297160) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050849) (lf 936857581392625734) (lf 17249050849) (lf 17249050849))) (node (node (lf 5838921751) (lf 8265069165716397735952) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 7248535564) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 120953259130888) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 1237135) (lf 138549740404776) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 105014769811498) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 9002920916466635718676) (lf 1990771) (lf 1990771)) (lf 3473785)) (node (node (lf 7046766629) (lf 15033172052) (lf 7046766629) (lf 7046766629)) (node (lf 102158438020456222074355730) (lf 1004423676739420234) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315739) (lf 882803390747803698) (lf 16846315739) (lf 16846315739)) (lf 94568939421740)))) (node (node (node (node (lf 286739) (lf 13826023502) (lf 286739) (lf 286739)) (node (lf 129204361732267) (lf 7896134307331279798330) (lf 129204361732267) (lf 129204361732267)) (node (lf 1761367) (lf 115455701016658) (lf 1761367) (lf 1761367)) (node (lf 139104664395965) (lf 1098979471933636664) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13892722831) (lf 1080987068958376032) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 111063492804616) (lf 133603213631667) (lf 133603213631667)) (node (lf 106390194929471084095471648) (lf 882803388063301640) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227925) (lf 9003002015344788996178) (lf 3227925) (lf 3227925))) (node (node (lf 6107144219) (lf 7600815248872875294748) (lf 6107144219) (lf 6107144219)) (node (lf 499769) (lf 81370840555540) (lf 499769) (lf 499769)) (node (lf 16040943819) (lf 882808885621522444) (lf 16040943819) (lf 16040943819)) (lf 3293523)) (node (node (lf 352291) (lf 8264961094718503436332) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 122608163815484) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028083) (lf 846766897147379748) (lf 139104933028083) (lf 139104933028083)) (lf 13087408144))) (node (node (node (lf 7158066364012550996100) (lf 16913031292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020201997) (lf 9298167932724164952142) (lf 3020201997) (lf 3020201997)) (node (lf 104576584825608357357961242) (lf 134148204101727) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 909407) (lf 9003002003250161090620) (lf 909407) (lf 909407))) (node (node (lf 114359947894926) (lf 7895963147455695224848) (lf 114359947894926) (lf 114359947894926)) (node (lf 9076653869361651925158) (lf 134148203995144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 909830483788398600) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 51131384569869) (lf 1134992876326518812) (lf 51131384569869) (lf 51131384569869)) (node (lf 15369543813) (lf 1004417077119418404) (lf 15369543813) (lf 15369543813)) (node (lf 7449927759) (lf 120953259130892) (lf 7449927759) (lf 7449927759)) (lf 3318163)) (node (node (lf 1026913085091496068) (lf 136351119769646) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7583965263) (lf 107759119622212) (lf 7583965263) (lf 7583965263)) (node (lf 16712130775) (lf 828753597881057318) (lf 16712130775) (lf 16712130775)) (lf 819744752848519196))) (node (node (node (lf 1105927) (lf 1008913531397734458) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 9298167937122211463254) (lf 3154468903) (lf 3154468903)) (node (lf 53332555816989) (lf 945837291111350280) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 945863680867319876) (lf 2105473) (lf 2105473))) (node (node (lf 7748434236364146507923) (lf 113259361976336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584825526706189451290) (lf 111063492804620) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 7852630117) (lf 936857579513495560) (lf 7852630117) (lf 7852630117)) (lf 3424567)) (node (node (lf 221207) (lf 8264925063722461151272) (lf 221207) (lf 221207)) (node (lf 7047094343) (lf 1004423674323501094) (lf 7047094343) (lf 7047094343)) (node (lf 7584211049) (lf 7674692292762348781588) (lf 7584211049) (lf 7584211049)) (lf 3309933)) (node (node (lf 2751782949) (lf 12482936890) (lf 2751782949) (lf 2751782949)) (node (lf 16174948497) (lf 108858631249990) (lf 16174948497) (lf 16174948497)) (node (lf 16712130745) (lf 882798992432857130) (lf 16712130745) (lf 16712130745)) (lf 878304193193394216))) (node (node (node (lf 11476885643) (lf 119859854393428) (lf 11476885643) (lf 11476885643)) (node (lf 925743) (lf 14965374984) (lf 925743) (lf 925743)) (node (lf 16980386013) (lf 801731996492808200) (lf 16980386013) (lf 16980386013)) (node (lf 1157563659344281824) (lf 990900776652734534) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1761431) (lf 1008885487811330064) (lf 1761431) (lf 1761431)) (node (lf 68723570860061) (lf 1004392886789505044) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 846758097832804364) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 1826959) (lf 1080956277062533160) (lf 1826959) (lf 1826959)) (node (lf 13893197963) (lf 882810542271004722) (lf 13893197963) (lf 13893197963)) (node (lf 16577896691) (lf 9002956945263654748180) (lf 16577896691) (lf 16577896691)) (lf 3219847)) (node (node (lf 3825541129) (lf 131955757547606) (lf 3825541129) (lf 3825541129)) (node (lf 133605361344659) (lf 111063493083210) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846119099) (lf 846777891995222072) (lf 16846119099) (lf 16846119099)) (lf 1008900885470511148)))) (node (node (node (node (lf 1204357) (lf 14631329882) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 981897974504915022) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134471) (lf 1099000918718709842) (lf 14430134471) (lf 14430134471)) (node (lf 1153060609606779068) (lf 7748515319844572790844) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 13892706439) (lf 1117024662070427760) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177395601554) (lf 122609505796104) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 17248821457) (lf 846777889042399240) (lf 17248821457) (lf 17248821457)) (node (lf 3375389) (lf 1098999263142936668) (lf 3375389) (lf 3375389))) (node (node (lf 12550643867) (lf 9297933718055750565916) (lf 12550643867) (lf 12550643867)) (node (lf 1441222253529727008) (lf 1099000914557960212) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1126030764498567338) (lf 891820483057057804) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3473751)) (node (node (lf 1400995) (lf 1008900880974118956) (lf 1400995) (lf 1400995)) (node (lf 114912858300559) (lf 1004411581708681284) (lf 114912858300559) (lf 114912858300559)) (node (lf 138555110105330) (lf 7674737337554715590692) (lf 138555110105330) (lf 138555110105330)) (lf 927831143100301328))) (node (node (node (lf 2483101701) (lf 100066497560630) (lf 2483101701) (lf 2483101701)) (node (lf 7315234829) (lf 1008926169741606996) (lf 7315234829) (lf 7315234829)) (node (lf 121510733439131) (lf 103358119641096) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105583) (lf 7674737355146901635140) (lf 2105583) (lf 2105583))) (node (node (lf 3422724115) (lf 9297915697060171284496) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 90166329114636) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 103361072824328) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 121506572230805) (lf 9298167905236374257692) (lf 121506572230805) (lf 121506572230805)) (node (lf 6912925767) (lf 1004423674189283364) (lf 6912925767) (lf 6912925767)) (node (lf 16175194347) (lf 6936714443421567451156) (lf 16175194347) (lf 16175194347)) (lf 3473761)) (node (node (lf 88859811120682653817520134) (lf 1135002771931168814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434513) (lf 122608700719172) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781975) (lf 882796793409601574) (lf 16577781975) (lf 16577781975)) (lf 927848736091652124))) (node (node (node (lf 13355835527) (lf 1135014320964337722) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 9150666044325327929434) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057749) (lf 1098959680723648520) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056893) (lf 990899677409542212) (lf 1056893) (lf 1056893))) (node (node (lf 1243039678521843730) (lf 123154966773776) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 103916399648923) (lf 115455096930316) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564517) (lf 1098987168514752520) (lf 7852564517) (lf 7852564517)) (lf 3506491)) (node (node (lf 1319067) (lf 100066832859176) (lf 1319067) (lf 1319067)) (node (lf 5436383241) (lf 882810541734133802) (lf 5436383241) (lf 5436383241)) (node (lf 7584161873) (lf 9002857866071852417044) (lf 7584161873) (lf 7584161873)) (lf 3457393)) (node (node (lf 3825541159) (lf 138550948364346) (lf 3825541159) (lf 3825541159)) (node (lf 63228026200147) (lf 122608834936902) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153058410315284664) (lf 909820590197129258) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 981891932425502760))) (node (node (node (lf 80999653353768227677749252) (lf 131954482479188) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 925741) (lf 90166329114632) (lf 925741) (lf 925741)) (node (lf 1135030266232520860) (lf 909818389160312840) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3219847) (lf 1098987168515063878) (lf 3219847) (lf 3219847))) (node (node (lf 14429642887) (lf 8043744265628499492880) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 882810540257738772) (lf 68723570745373) (lf 68723570745373)) (node (lf 8121032805) (lf 81370839941132) (lf 8121032805) (lf 8121032805)) (lf 3162443)) (node (node (lf 6509830173) (lf 8855446054063609479208) (lf 6509830173) (lf 6509830173)) (node (lf 14027415749) (lf 936846585403932722) (lf 14027415749) (lf 14027415749)) (node (lf 16577880275) (lf 1098959680724336660) (lf 16577880275) (lf 16577880275)) (lf 3506557)) (node (node (lf 101716168335525) (lf 131956025983066) (lf 101716168335525) (lf 101716168335525)) (node (lf 1089990970752647314) (lf 1004418179583852624) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329366109) (lf 7748515317645549535288) (lf 68727329366109) (lf 68727329366109)) (lf 1135001675037114412)))) (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 1135020364117213262) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16711950551) (lf 120953527591004) (lf 16711950551) (lf 16711950551)) (node (lf 1056887) (lf 9002893916859104002108) (lf 1056887) (lf 1056887))) (node (node (lf 1140973581) (lf 702640712344371216) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796967) (lf 120952655151112) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 936849882931986440) (lf 876645) (lf 876645)) (lf 3359007)) (node (node (lf 12550627467) (lf 131951865233436) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 882810541331480612) (lf 680003) (lf 680003)) (node (lf 13429734148749317144620) (lf 1098986069003108364) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 9298167914032467279916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813078204559) (lf 936856481008582724) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 936838889426518052) (lf 2023543) (lf 2023543)) (lf 963877532305375248))) (node (node (node (lf 4630618117) (lf 1008913531129298998) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059301) (lf 1135030259721961556) (lf 103915460059301) (lf 103915460059301)) (node (lf 9224371956933029675210) (lf 120952453169160) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 891820485607211076) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 8855211853688846254096) (lf 10134659219) (lf 10134659219)) (node (lf 12416639145) (lf 122607492284428) (lf 12416639145) (lf 12416639145)) (node (lf 1990851) (lf 909834881834975240) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 846764701413228692) (lf 8264916056523206393896) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1035945575865442498) (lf 90167202013220) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943823) (lf 7748380189865518874644) (lf 16040943823) (lf 16040943823)) (lf 3162467)) (node (node (lf 100616656707719) (lf 9150593962542034059310) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192721) (lf 909835989198389318) (lf 62128917192721) (lf 62128917192721)) (node (lf 2039929) (lf 909818391173873702) (lf 2039929) (lf 2039929)) (lf 981874339434151964))) (node (node (node (lf 891803995751956615) (lf 981897979403911246) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1071961176664260750) (lf 105013293342740) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12839492374438441861204) (lf 846766893925957640) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8657969249) (lf 1098986069003436100) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537312403) (lf 819734302656217104) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 12818645004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369543845) (lf 114356457701384) (lf 15369543845) (lf 15369543845)) (lf 3408193)) (node (node (lf 1826977) (lf 117659019165736) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 1004411579963850794) (lf 1663051) (lf 1663051)) (node (lf 16175186128) (lf 882786897804951572) (lf 16175186128) (lf 16175186128)) (lf 3252619)) (node (node (lf 57728185999399) (lf 136353267253326) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020456222141603906) (lf 1004417079669555274) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599027) (lf 1098971775352242218) (lf 16980599027) (lf 16980599027)) (lf 783720904101576748))) (node (node (node (lf 9887652997286160605188) (lf 1080981569252753494) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583637521) (lf 105015708942344) (lf 7583637521) (lf 7583637521)) (node (lf 778327) (lf 91266444738568) (lf 778327) (lf 778327)) (node (lf 3326211) (lf 9003002010946742485066) (lf 3326211) (lf 3326211))) (node (node (lf 1515671) (lf 8855419019271705673744) (lf 1515671) (lf 1515671)) (node (lf 139100905906333) (lf 909808494965243924) (lf 139100905906333) (lf 139100905906333)) (node (lf 8121032745) (lf 90166933094412) (lf 8121032745) (lf 8121032745)) (lf 3342667)) (node (node (lf 1319069) (lf 102266124582956) (lf 1319069) (lf 1319069)) (node (lf 120960239354052) (lf 1099000916571226162) (lf 120960239354052) (lf 120960239354052)) (node (lf 16309182643) (lf 747687705076613156) (lf 16309182643) (lf 16309182643)) (lf 3408255)) (node (node (lf 101166412513444) (lf 136354475212896) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132995624981) (lf 114356189388880) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672658288700) (lf 9002893914660080746552) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963877534318641198))))))
set_option maxRecDepth 524288 in
private def p23024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55234fc6a302a919fe34f8154802319fc00846798cf2004233ac675002119c633880109f0f0dd41c983869e07062c2678f02885f11f4217441188fe1042209c47f0825105623f8414872312041c84365863a0d921b4c31d06d10d8e18e836287cb0c7c1f24f8588f61232245c47b091534fe0be8d3e8a4312142904f558c7e3d527aec1971eb93d2e1848f4a9eaf0c9c7ab4f178afe3c5a76cc3191db13bb62698eec8a4b0c34292425d861a0972131c30d04c506be0c981ae8353064c0d441ab832606aa1d4c4890751085e0cb82168437065c10d4219832e086221fc485087d0dd619283749d5b066475643a389120e8a1d0c48907410e9e24483a6855f0c2c15742b386160aca15ac30b05690fc619383f085cb0c2417242dd86120b720e4c195039107160ca81c4839706540e5421d832e0872149c19905250a5e0cc829687f30c9c1fc43f3864e0fca1a2c32306891076243841c85630c2c158459d8122167214dc19905350a560cc82948533066414c421f832e087a1a3c323068d0d0e1918342867f0c8c19f434186460d021fbc32707ed111e2428446888712142214441890a1102222c4850889126e241849a9eeb0c8c7ba4db5858636d27a9c3271ea53d060cb8f409f07137478e4f2d83263cb2784c1991e113b861858ee09f0304d40b847198e761c62367c7650d9d3dfe29e855c9efb082c16e4f7b822e04fa6a1c6ef0eb934f669e8d429ef301547b981c69eef13bc2eb42598c9a09640b84f7580ba13c41a34f73812a02440174f71896a008c0e34db5861616c407682b09a7f11ec330848c87eb0c9c1fa4d3d9a7a34fc2068db49a7b10142008d3c9edf0c3404685249c9b10147264f6d881a10147274f6b8cb611fc7b483d50e3a1c7c3be87750e621c4c246814b08251a76372869c9ed304442ee83d5085d3d9e0c28108892311ec2484f65890e120c2134f638a7214dc26142ad861603b41564c518e6a1d8e3b28762987f32dc620812918a530c67b18c3f025a04bc6184c3f98a204a461f4f63989230dc0958cb4835b137c0d64e8f9ae639642018e8e9ec318d431e861087eb15fc1fa4dc5822a04fa6ddc6650c25350e6a18dc5080636ea715cd571c56100c70f43f5819a0fd27afc6651e163d442614f5d864a145426142e186120b827adc15702c204227acc15f02d604227abc0c507ed3d5631b86169ea7121424383f09ea313bc275864c85bf082c16f428983220a227a7c17f02113d3619380c507e93d2e2f282e09e1719947854f49864e0fd27a3c0ed05650b8e18482e29e8b0c242f282e29e87045c0a24f418a2a01cc10e4261861a09820d8c19309ba06c279fcf351e753cf612e85458a8a15042614f3b831e019410446b984561ae279cc19303ee0ac40e54f3786ea0e541c34f359d7e1a12681c1f303b2340a640cc8103b633aa799c3090ae215d41724f31807e3cbe268832c8d7313442848319031e019401f82090d720cb2377c72f0ddd3cb626f804b035d165626e85949e573b4c06c46938e5e1a4a794c60f0b2d1a5636d8694835b012c0d64f278306190431983c108e2126a670cce119d210046624f25896212cc2f84eaf89e23aba791c657062d3c860328ef49d7b133c75e4f1f8646122424383469e27062478946c780d2081a059c76d0d8d02b6059815b01593c760c98047035d3c6e0c28f19811e02aa78bc0cd07f13c5624380f7005e044c0b846998eea1a622efc5e10bbe130a789c08d01613c462878548835b064c0d641c7832a071a757c1951d5d0e96244809907493c3e37087398e761ce2786c5dd02220b422f6c3090bda3c2e29b864c9e1315fc0668296829315bc26185ad0b31051e0a3815702913bc62538ef10a453c1e26681a08d071dbc3414f058a7a1582781c23903453c062f2864c9dff19943084efd8e961aa277dc5e30c213be60f6819e9def17dc2914ef58066028c03c4ef3894e3bc63a4876d0e7d3bbe2fb840b0b193bb60c5803d0476068a775c23b0aa23ba6283851e9dcf1424115851e8d2317e424f467b8dda19ec34880d49dcb1bac3a5c75f0e953b7e2fc858c8d733b7c35c4ee383ce067a770c5bb01f20ac237bc6f71dbf1db43734edd8aa6147a76dc6f70eda1a9276cc4d5008610341964ed7880a02e406d4ed589ae068a769c6ab1da31d543484ecf80fa3b3637b876d0d093b2e095807e9d930f0c763c53b0ac1149629e82608a43178c221449f8a4a127c29041018202159607d81708abf157c31b85649d8b141c2914ec3818202fc0b843a58a8e0e9212fc30d04bd186e24485470751186630c86330c353aae0cc8eaa9d8312241d246fd8dfa1ae2379c76d0ded19ce33986f29d7f1db435c4ebd8bf2148a3a3c0ef02e11c3633d870c8cef19dc3a34ebb89be3ada75cc5230dee1bf63b687488d671dbc359425b861a096a33ec67d0df91ac63b686b086630c8419846bd8ebe1af275bc19303613ad606280e29d6706040a040f781e603dc01740f181ea03c40174eb181d603a40174eaf80ba0722756c0c3052d167631d8637041a097a2cbc59d095a165a683c231045e088c6834eab818615d414b4ea582b6058c0a2419f8316067a402cea5100a09b43d34ea9818600bc25f82989d4f15542ab8e309d4b09bc140878a9d4718ec31c8ea180aa01640b84e9f83ee092a74ec17d062d) (q (ReplayFast.packedGroup 6 0x3fae7848feb05293fb62ec86009fd715f422147378e0a1cda7f4c2f91e853f9e06182928d831d543604f379f0a3cdc2ff4083810a020c4d94fe59ee609827f1c327064a11027f0c09904c13f7e2d482a29fbb0dac7ee4fc59f8a1c0a7eec6330c6e11147edc1631d813f5e31a86371fad19fe106825e85a31b4c33f82d101ca0a141584fd982c611127eac1b904ba096c3218fd49faf06e41308fd582ce0aca7e9c4f100ba0d127e8c1b9055d3f3e1058f5f81323d7a7e6c0791f6b1a343784a038df219e2088cfb5140604447d9c3ab0abd3ea60b180b09f2f178c7cb4f7d895612e42cc4a0789ba06aa4f8c4ab0435236e10889f08223236c08880ac93ff1c5439a48db91b604441408f7c88e7199c23949898e221cc4248411182220f3c4c449f1851a00ba4b2c10d12c927560898115005d26264c48a02935f066c12549899f6604424b2c2ef13e120ae08b8f44905318d431e8616904b148c34cc68d0ea1044646d882911b605e441289ff1f5209ec13a826d12ca26244d7853d0d32091c12582050416083410781a7034a044450388278cca1572088c9d50d3220ac41385f305da04440a38ea50a4a06f40dd84c3005e1d7c7bf80c50c6a18cc2cb85809f97199c2f286169f9316cc32645798af219320d8c04703613f1e0238eb69f733e1c1c247398dc21ce42484fa1807e01f27cdc5e308ce185a7c5c20b1f46058c7a2428985de0a22490c45b0caa123a412c825124127e610586330c6e0b8c0b18fa2904b236c4128829879620a2412c9ff11b63ea44128f8b140d20a61408a02904b19840b986991052209417a845b0502123c501827504da262414489af13aa14f41058fa302c60b8c3198f7e93e3176c16946998d3227c24e5c4db06611a667dc83cf0d311d1e24387468d333ee434c89cb075627e44ff8f2f8cda3e6a4fccfa113973ee434c89cb0cda060c79783cb1f71272e34c817f139627c237ac6f50e6d27c62af8fb89397236c4ff826d135e05ec4e549df81c2037c01749cb9f72198417383c313be124439a873d0e2a1b8c74e82b71f723dfc1868fb90d3227e441588270c6a18e47e389cb0b4e27c40778fc9026a038406f8f7302e13f260778f4e9f8f06e415981670a493f1638a84149f87199c2378f788a83096c130854104391a6634c88db1f123ee27e0c1851f5e3efe0b381089f7b0f2c78246998d323ee47c5c66504da3e2a7ddc0f105653ee67da8a029f6f021c1c84fa99f52280a34cc699060d3e9e2f784468d333ed450186991f130f3c05646999f6a280c4908a071f4e0c142af88db13fe116c32a81770756123c39a826d0e2a26bc29e8fa30132277c4fc820b04ba06e44e5816702c606f402a83430b4e27c47bf86350c663e2420e45a7866a14c62d480e708290a262ed810d08b619540bb847b0e621ccc36986990eaa0b4c1688131026618042ff8ea900ca14242b580b70a3e1d2475f80b30e7e081c14485a70a621d027dac28111b63ece13789af1f6302347d7c18501513eb607682b09f4f3e9c5018fab8796157a7d3cfa71f530a0446d4fa783120f34057808d04de26ba7d2c5e902360a441724fa38416097a7c4cf0905c91de61ba83808d3b1a743bc49f992ca09ec7c488da8daf087c12241118892176c32a846d13f2044416986d70e723e127d0c3bb11b53e7e0c3849a88e7060c239849a9f3b11bc24d4f9b83063cba7ccc10f08aa10c62ec84309f2f0dac2224f9589a608ec7768f939dfa148a7c8c1230bde11127c7c35f07093e264b2827d14060f3c7c44f8d9e1e123a7c5cf7f135d3e264b2827d1efb157c5014f7983120f3424d4f6b821e17641ea842e9ed314f412f4f5f8a8e097a7a3c1db18d13cf638686ec9e7317642174f378eaa1cca797c47109353c8637786a09e171d04398415582aa1d12783c53b074d3bde32a845b1f093bbe29e825c8db31b6439e4ed5819a15fc14c4ecb8026007c0714ea98bfe133c3004783832a3d7a12cc30d04b11e061928f368eff3ce40e3477d8b463daa3bdc30b1e8d1dd61868f3c8ee706547bc448d8cb612323b7c03b1d951db62678eee8ecb133c77b475f83323aa23adc3091ef91d6623e8f688e77178478542df861a0b7a363c3191e5d143628686c68e5f08ac790472180823b52372c18b1e0d06760c5819c8413063c1044207831e081a247c47b091d06de0c681b6836b06340da4367863a0d9a0d0c18b0341068e0c581a285170644145432d86320cb21f1c31f07c50cee18d833a87bf0c7c1ef43e7863e0f9a1f0c31f07c110c623e84308d3f1b9434f46e38dca1b8a36cc6e50db11b4637286d082ab1cec0aa469b8e761a6a383c73b0e0d1b6e39d872080231b6c00846af8db61aba346c6db0d191b2636d86c88e571cbc395468b8e5e1a2a387c72f0e1d1d5e3ac87568e0b1d6438246f58eb21bd238ac7650e291d563ba87728e3f1dd438f46d58eea1b523a0c77d0e8119fe3be867e8e3b1df438e47118efa1c42380c77d0e011b4e3be86d28d971df436547538eaa1d6a394c7550e5114d63af85348e4f1d7c39346f98ebe1be2362c75f0d891a263af86888d871dbc361473f8eda1cfa338c76d0ce11c263b687088c631dfc31847458f0618c23a1c7810c611d063bd86308a6b1d4c29a44a78e82129a39fc73f094d1a8e3a284a68d431d0c25341558d42) (ReplayFast.packedGroup 6 0x142413486850d1a1a2c75f87510d5a081c28f826b033d429e2428489214b01cc28a837484d300f4614823b20da09a45d88aa701460ddc6004269863e120c242826907f6100460e8c2d2147183c23b426980ca142401e823b09a63cc437386f11d7e1abc1348206a14315d414c509f9852427c33d8bb101a205bc0af8165154e0dec1bb8c1d0282300405583ff0146227a33dc03b01720c7c201867b1e61427e0958c1d213b0dec1bc8bb11802425c1a48bd0a137422460850998ec6172a841c487090a420a84bc487090a122419f8341096200741ba4aa3808a2a8a847c12b15c54236846909502de120c0af848901520f42846c6470c7230042ad908d211d425632386390ab9424e2068403185a421c608509182961242847c483090e122451183af149942361dc848709120eb4512508b849e06d2844c487090a4212843c5731ea5421606283f2a1070c9c78b5081959a3dd455d507f925e24a62268928a0fb141c5b0c4d116c13cbe1e58f2ea0f706540c981fa891b11ec22b8587091a31442e44f018cca3c027bcc2bf056519ae3358f78a0f30b2410e507384761c82833c4a507c94186033850720c14166321855aa0833bcc82e426984d2067a804c5e3087d400e17f824a9e77019c03c4ed7820e03fc0b84ae585aa0a621b3c0670a0e0d9a3aecae502521d743498ed69e5314241158f3a9deb0a9c0e44edf89ce3fc275cc2a7052d30962dd9008834701140d14c1980ce141c75c83668d8b06d414186c50d69300e0e7819e97fb1ab43778bef808a13641964be996ae093c53a4bdb8ba63ca25e9c0bd0ada0f925e6c00d05152efe28485229727174c2cc4b6b8ba6165a5aec6e30ed51b2614586c90d452b7e5ae874f0a4529ae5638a6b06b22b7a5b3c5090a3d2d861968ee50a3d2d763778ed895472a8c0cf4b3986120c2c8264ae5880a15a476f4abd86120c2c7f34aa988060cb2551d0590d592a7611d819e951f14243b24a8980ce10ac1b44a7b9dfa147a53acb67167229d455184cd14f6419c5548a8f033e2a24354874b208214242838b5d20d22efa547caa303ce29d2544caa315522d9c59c8a75099a067c354874b069e41042848507157a0d4c5448b6120d22f6a544c6a90e961ab434586a50de62a241be837716ce2ce453a8aa3099a2a745478ec50a0e400a554cae514f6419c5e98b6715122ce453a8aa3099a079c0cf86ad0d160d3c601837717de019c03c80a115512a265518a7b20ce2a245e68b9295132a8c53d906715122a0a5b3ca7504622daa59cca75006e00f45354aa3984a2b7c53a8aa3006e134c11d8b3916ce2fa403390730d4a1ab435486f30d161d2c1b4807d1dea148c22a8bfd18320df45e68baca0e73bb453a4b6794ea2b7c11d84d3154600dc8348b6720e607940cf507380ca1ab43459042967314242838b6720d22fa2567cacf007200cc5634acf950600fc5354a75a0f229d459c905117592af655e9069159d41062638a7b0aa6147c1108227046e418c55e45018aa6140259cca7b20a241ca592d0410e9d29d659c8a7b20ce2c941a98a74a0831a2c83646bfa0821afc3459046a0f329ec8338bcd15122a8a5e6ca7b20ce0d641a68bcc96d729ec110906304462daa83bc5731e9141d6032806716ae41a45cc5073a0ce2e4e5c98353150541c645d826d12f12a261a583591511418e184830b061a08648318216927309b449c506f8b8a0442836c06500f141ae25881caa0d30c24186876d8a2a01cc10f46e5806e1b92355c6ab0ed93b4e05b8ed2a0cf0c2c186906589e201740e55063896200740e5500380ce400c03e50618d4a1ab435486f30d161d2c1b38079076e147a82fc06720ad41762a8851ea0b7019c03e50598dde0cb282bc6ad0d1601f282ac5730b25414e066857f053541460258b5389be0cc25a8c04b06612ae613689ac94f72ae45a9864902da18ec0ae8a7b01522d442ae80a10aa62362827c4c71db941362ba8294a097248c17589d6a0931a6403e504780ca01f2822c2c50401410e0508078a0830b2c2848f3aa07f1a24354503d8092272a48dc91b05da248a143c2870e7d1a9e35386770d521d2c26682310aa640f2769c0d91da61b9281ec51f0946140281dc4171e993cae79581a08d571d4c355503980920cc22c5c56b0b1540de15c895c9eaf15cc7ab416982d20574084503589ba06ba783c3c91e0d40ce2ed8740a063056c0b1813e87db12cc1a183eca05f065c0ca825c87db0fb420e502d8cd215722bcc57d0af118062ed86008cff00bc7b9867ea057097c130820f037a130a814c5a30b8d1c5e31a87058c861572310c0850e2e1c4438287310722188480c5027824617bc2214f378caa3cda812c089011600ba811c1871f3b199c7ce502185f63d1280fc46f0cce0bec30b501d8b720ad280dc66120313a8e31b8ea304c140660bd83bb0921405e2d480e70549405680a81f303ca362a80acca503ce3172809c45508a628fa808c5a50549403e11b823119fd40366d2822f1a65402e11a822d1b49402607c841ca00f168c2e45005822604fa801c45506d14006184811702e13ffe08b82e29ffb18cc2b04ffb8a8e02641d34fdf81ce3f7a415c2fd10553fe61dd83ad11d53fde23a86169feb15d42cc4ff3812a070c1304feb9fd604741494ff180a206da7f0c5471fc13fbe12d81670569))) (q (ReplayFast.packedGroup 6 0x18e42ae8a9b000a00cc0b7815f06fa02bc33c8a96800b131c01f8007000200142438b9d169e141c2a982371dba1d24379873f06d20f6c1eb8a348cf315441eec0a707b3121c24288fa809f191c31c855d009d0ce61968fb500f9013e0078361009e42240348c150672155c603837d176e0d64556433982de121c0af8485155a02a458c404f86c2003c03486470c7215748448b510672154c02743398a0e131c2418489046e3b743a7868b1e76027405383d117ed013e2838067063a131c2418487090a08dc76e8b010e921d3c3a586f30d160d9c1b48f3b00fa029c050812708ee17cc1ec832d10ea28d41ed83dd06723bc433c84e3169e013c78f837d17890f66263848707aa0f641eb887d0cf23bc402784e309ca3c7c5464b51a11205bc243815f090a2f8c2a980a915262c6605088fa9603141c0338483090a1bc4375868d0e9601f42918afd824e2bd62f9847691ff139c02881e1036923ee47888ff07aa23ea578c4cd1df12b96266819e8e8b04f42418485214519f61ac8355152d170e27384e50b832c647ba8b2886c30d84007450b8a960f42216c35914e50d860348a7306c20d6457c436186fa2d42007c06915ca19f45868b01001e2c5c5868af9080e132401f832d0dce1bcc033815f02ca05041b08b5506d10d865788407099200fc19686ed0ea61b9c18e848708f21214215842d16120c9c78b8af5032215ac5b485c10b861cfc28583610e8a1c6457e834b08212bf624184870912288c227892495e3121c24484e709ca2bc47ba8afc96d315ac2c485f71629003e58b8069099242b4584856907fa2da457e84e5001d2da62438489067e138c007c00f16ab141c58a4b51960a0d6c539467d95ca2a3a19cc3dd067219c2007c42b063a2a2437d867d0e1a1a8400783e4969f121c24484e709ca2d265a48f75172d2cf6243848916aa3dd45ec4a8f8c7219145474b11890e122427384e515df2d3c7ba8bca95cb01a4572903d07092b968438b0d16022c245728b15070a08ec26d8b5115dd2b9658a84c70a0e2a2437987491db92b8e2ba8aa781860a620d1c4d903451d0e2ba8ae48cf7171c3b1874284930fcc7a9801f09663c7a034c24917da30a42838c01176219ec60e8ae3182210ac1fd8b6900d230b42b483e5001a000c1b486f70d8d01a65718c110cf630741248bed085630045d883fb18522da45e98b7d1d9e2c447558aa700d22cf25b4c5070e161c3437c86ed06d200043634aa79d9e2c447c18c01176205ac243864509123de47ba8bd1069a2a9a034cecf162230045d8867b183a2b8c60883fb04922fb42158c2909a2141c02286c70dce1bac37987090e960da45e9806916fa2da42ba80c305320b545c785fb0472148a767cc01176219ec60e8ae318220fec1248bed1852141c02186c70dce1bcc8574ae38cf630746148c011762121c24283271e2e2df48448b110086102405b86c70de21a5484780d48cf730a41248bed18022ec4283908d090612145718067007e411423b81270cf6424c5889089027a30445c783d5047a3b3c1b4467b890612148228477024e30045d88ae3007e09245f680671852121c36386f10d2a1a3403e823d171e04f4588867b01aa304405a83f2a08b30045d88ae3007e09245f68c2909a2141c2f990450c1e30b484d86c70dd61d2c11b8522a1371034200909b162141162f98c01176200fc1248bed00ce30a42688507211a190431c8b8f0c2608f4843852318221d243a786f30dde0da41ea86c6980342c41be86470c72156c60090ad1822423482283d502de120c0af84892166286451e83b7015623ba859c6470c72156c60090ad1822423482283d502de057c85983b3076a02ac47850b389120ee450d5045a16242b4608909f185a18e43229045080a2a3c588504586fa12242428a17090628dc32386391802156c82250b1a15a304484f8c2d185209245f686410c72121460e861107fa10ac2fb8a3aa15f2a2457150ad890e1214855c3f31ea642a600b84ad0661427e81e909d9eb23d962e98f64a08b0ecc51c4a8f820a175c7b24a5989660a5a4dbc22b151d1afe25c83f88493121c24282491822122435f8375004a0fca35fc249182212e47a9424984922b8a134c483090a24bc51d844f147d0926853908d0c96191c0b7816b0c7219142428489213e2c44614824904d2307435f825f0aba26dc2fb8c2d09ba3e0c2cb859b058a12cc25c857506ea080400e877e936f26dc1ea89bb94b209bc4dd49b7948609bc4db4b838186245e17283048d7f427c58882690492190431c86170c2206c4135c2ff02de429c323825f1f061374023864b02d61914242848901c6009400f80c306ea12c425c877f208a1662134d09f162230a48538b6904560924284831f04d204f413585f30c1e30b4267837b0a462ec43a784010dde3cc2135c483090a11da134cc29214e19040b28b8f05c609a48538b69045601942848483090a11dc1bd812701be2ec401f807d0d7e1a345be875105323af42ba8c2c84d3429c32086390c26091c0d84249a14e30a459e823b04d2092484e8b8f1852190431c815f02ca307430b81450bf604bc48b4269807a427c5888c290476134c8538b6900ca14241348127027a01f460e868d0d161d4435685230eca067c2f98c2d0b2e174c5c181e9154d09a601e8c290476134c8538b6900ca) (q (ReplayFast.packedGroup 6 0x2f4e6878359186d2f461ac8c42978f151c580439987322c025e2c3531b352ef61ac8d0e97632ec411a82331a012ec667e82371b1d2e8602381a8972f076c0f98c729727154c70e835919712e3e06d800d00f92dfe0468b7d830202a25b9c2a7085a3bd25b8c27b117d19fe817867e96db15148154b698c7e3ff23c0c50f0f012d962698eea9553010c554448d8ca212323aec4cf0eb91a9e0f386a68c430ec43104b5fa01e40324e3c177138d2a7601e8a9c96ab0c24780418b831641ca5a8c03f06592d3e2688ec4969b113c8094b4b812a3a8a5a4c4531ed52c5e1158b1695e703d45794af1806e2bc25a2c1e11dbd2d0e0768f78967b179480f492182ee248259bc46b1f2d143618c8f30831f063c286472183161c82599c6611d3923ee1e088fa965f03440514b1d811e3c1a58dc1571f512c660cc819706060c1c08b82e483c740540f181f118d12c5e0328509040d2c560238b11827a038a586cec301c528b624787370721240608c844291d3016c1a043ed82c205640a040f3803e03cc1f648e791d2239c1d883bd1459239e47488e7075e2402584c50f06e923a61dd83b9075a23a2582c46d07ed2c06274834295f3015c0b84af3837e0aca575c1ef20292aee0c0808b02e12ad6203840d1ae12a3e5758a8f15760d4c55a4a8f95d62a3c660834f198d2bae5798abb15d62ad2579ca8f19792bae55d835b1c6d2b666cf83511b312ad655a8e4695770d5c55d4abf957e0d2c1a48e88957f39d41aa8e6895770d641a68e64956b0d6c1a88e3c951f2a3c66e834b199d2a3e1aa834919a529f61ac834d1b7915e62bc8298946b12240478170938f113c7c2499d8e4e1c2a4cdc53f098523ee232836b10fb3f7424d815702b6111431f8ec08a170d9c28383890a16147a3a2c6370c7e18422e0c65b200d0f6e1ed909f0b82001a35cd07f1255192e81b89c28b8710ac8338a888017002c06a45c186a62a1a1edc34b000d0c7e25681ae81b313745c94007800e036482886b90e89092624384850491036624384890b81001e18f8b3d01b2192c1ed803703da133454780070b861014795431f863e034484e40d981b2421c59e40d9890e12141938f1701b221f447d840d07e63d4c854874491f70f6c0f680371da521f684480068eff0bf430a4745890e12245a4472f8682004c19845c3817202dc2e1864b0afe0362372c6ad0d26034a2e1c487090a02d405c83f90c9510b600f829681b3121c24485c281571394273842d07b619f427284e70efe2cf43728b4f093a121c24280350e8a02ac39786ad0d260364855864a81b302e420280d88e8b139c272842d0dca2d3c27183d90e8a2d2a3bfcf6508591d160fb8f2c8e5f07b40d046e589ca139c35cc35907b519f608280068b872dcc7ba8b44885b10b42e1464b890e12245a68f75178d170e27384e5063d10b60688f58863f001418f43db890e12245468f7514f90f662438489067d0f5e0f686e4863f121c244908084d71ac434040ab890e12242e140a3800a2ad4082806902d618e43228ac301460acc55d80ab0bae41bc57540aba1122b6424384851d562afc14f89c7138a0f544e140a38912121c7ba806914de0d4c566400f852e0b92003cab5000b00140348007001e001c00290a715e60f5c58680a3162e19e44db8af90e9e0ddc3458b050e5e29ca051c06907ae001c002864702de18e40af9087161210b457c83770ab62c1453980ab0aa2028c1ec400f86f610b457c400787ae001c002800f00d2429c58d826b166e0c7c59185090456131c1bb8b2f20ba1d3c345872f14f10c7e284822b00ca131c18c803f0cf22d0c8448b3307f63cc435c86e70de21bac16487090d1a1d2c571807d0a462c7422a8bd284d70dec33e8b22801f01a41eb800507ba003c853826b0cfa42243208165174e15a42b68bbd16e21d141718ae284d7422426390a70cfa2d6c5a78ba7031e08ac284831f20820de45d0400f87ba429c0078b5b214e01a41a5909716bd003e115818f07ba01a426390a7211221f4325826b174e0c7c007874907b509ae03483dd211221f432585090456131c18c803f11f6266c2b3826b182e0fec2b686b916fe0b24553426b89ba09ac2cd464ba14e01a4325864702de05ac32284850912138c27384e5167a1374135859b097215d41ba801d1e3e2d2c12f877e933700fc18c85090456063c253873f1de21a24373904708ba3cc247dc18f008e01a424284891622308c26e826b0b36159c25c84a706ea1a240129047024e038a43ec509031e131c43e83190cf22c4460684010ad23c84798487d8a1208ac0c784c7174e2d3c5d5831f0bee15a4778467d86960d6484b8a8c8cf30c6420389b71dca3cc21eec4df008e0cc2135c1b10c8218e4135861687af01a4002909717ae0d4c55643618de21a34836400f8a123afc39f8f290ada15a41648b7115c62ef2003c069001e1aa43a5822f099a0014853800715e60f5c58a4007a14e066c12286470c721574034800f0d521d2c356868b045e00f4266800707ba2db41b0906c87bb120c24285531dba127c4ce899b0a1211345b243db976e2d6c1ebc5091db9001e32386390aba01a4844837b06f219f40038ba686c30284556404f8d5e003e01e84cd045e3b8a002c00f06c20014027400782de057c5d080af0aae0f72002c033155a422401980690c8e) (ReplayFast.packedGroup 6 0x1842856cca9069a37fa66ec11111ae230c46788d30cb63372855d0230b2d42a613682bb1341427608882bb1195426e46e82f51139201e13688069e1f3c3c4614ab985022ae2787c26f11b126fe13689be878f18fc3218f0e8313166430940af8312023c1e380ae8deb01bc846435d8dea0d7284cc65d062d389e2cc86109c4b389c2a98e24a12f236c844908ca12718fc31b80d90c2542462ba8296a11f023c1d14a0b8b461694505508d8a22087a36bc015034a1b5a844c02505314206274833e998305646604f8589523e1283fc05d16013f160ac8fc4a0bb091412582f9043d13860d384e0a08b065c0c98244a07f091c170821e9f0b12ac2a449c58b4627123afc0eb01fe40fa344c185201e190c7d78167011602240478f89203e064c0d28f85005e1a2415f8fad051a1d7c084504192320bd44d84c2985d6268a5c1c91f05d6274a344cfaf011602b47c481850d12407c5c18be3201a0804082813f201e06940478ffd0112059c2cc8331079a30a27c2c4b51f0930a67c68b010326190c213841d064e00bc1f58b091851407e324863f0c8e18dc820500d8c9218fc3238637203d2e0e0c28f891f5e023c044808b02ce2f8c056900f0c7e064c0d2823f20ba403480981090a9212ec01789df1705403615b900d079a4112839c4f919ce419e737834d1ca9417631b8faf011e3e247fe81850d12403c2cc863f0c2202b417f82e7092611247d7808f201e069404581670c862c04213841d1d6a3f0415b8c43208b27f413789aaa083080c0fe82bf203d40fe8098fa89dbf1e041c247038b461c0a2cac5750b2933760be87368e070cd41c887030e021c54398909119b9095e324864704aa095c76f50378026005404d4dd591620eb44554c8b80ae0d0a0a9c5a3066a054c20a4bc5811a02a2111cbc5044608c46ee8dd506a6322a80ac06f02e1403e367900f202a3992815c3cd0159407e7a881caa02b3ec4367827704ca403c4d6501389d60802807c53d0d9e3e24132827511853fbe0c08b1b028130b60b182e4938f11ec61689c69e17176c7858490859f05dc0868c230db20b3a7c6c63f0c6e184a725c197032a06647f74737875a0cd424887371f6d021e04383ad1dd52afe55f8e4a8d9f3e343678f8920e13e367c68986a01b0b9c1d58cce96bb05d417a8f2316ba3d4a7fec4b3097215227efcb0108390abe23a874481eb0ac415780f5038d3f160b380b08d3b117434e4fa9839608027cbc0ef084d3e363678f649f0b12ec2a44f79832a06641574f758ee217fa318c47f1692176438f86309ed713e42e54f6584de25e24cdc54313350f4e0be8661057612441e987349ea719442c385c88fe30ec477546cf8fe21b3a1e9c76307a6160c8034f478376017a614c47707091fc67d88c288fdf1fbc3f884c28d9f14f44c343d38b52039c31f86430e2a1b3c1e94f319b320d346c94f2b876202147754581832e06544bd43d388263f7c1e982850b012bae2b9859883c72bac0f14f2982320fda790c33514593c7e08c81409e2f0afc1014f1380d6086a787c44702c21072775c0e71dd51a762ff869d02613c1e2c3895c9dd70cd42d48eea9e0329f46db41cf83ce073c63f4abf957e39741a78e409afb35f46cf81cf1b8135f60f381db1af9341e0f981d903ca35fa635cd0718d524e630e82d291730adc10148a38cb61242139c939114609cc13388b8914724e44518265114924e613d827512713be607c82b49de3039c20941fb837207ea775cfc507213b9622d82f51885392e55f8e4a9dc719847c68b329847197c248415382a60e4245fce3f184622fa6c8c35906a6364276fc54102e1399e1d68cce99bf399c66f4edd81f20aca76dc0450341399e1a98e669da723641d889dc9ce733ac72d834d1ce53b3e17e861685af032416b4d1383120f340574c5b807a0004608d03f033d2dc676d8368845b08b4118822f1a25250662d8c1116e22502762c343012a096a5e3cd8100ba2f1a504ca4105762822732c2771cc938fe13b8e3e9c6f01640e44e0d9c1a32940ed8c709c1b07cc0ec8dae99f7362462e83591b15329e6538e0c98d733ec6354d8588d618424a8c27712a1360e09182e492a309cc13289509b0301740e34d019e8e316262dc2771c6d2f1662d8bc5044e360c1a98d8098d736141128d0098b731ac1138c5a99f708dc1138cfa9d47333c51e4e9d8b4a12322a0c1630a82096a66bccd719da0d2c66542d785ae0a62744c1050281399613a88d89c7f09d413288c89c6f09d413988b29bfb154c7244ab59abe2ad46bb4dcb8e0e1da26decee50d8d2f166d28bc518d51bd637a84908ed70f3478942a5806a31820a5c7610ed61b2c37182a502960c5a2a0c2db00de15026cdc2db0439363e69a80a119d933f6614826f1f6225e266ec3350829334e2d285c8999f05f439c4ca79bfa0d6465346898d1233060b380a898a30d4c1ac8e3e988734fc7878b328e73198439c8b32985b17747854c29850222ea611c26f050222e260ec1f31901305e0dc8b42982b1a2c79d4689895612a43248be3015228d4046854880ff1a2435a407b8b4a4262000c07f000201ea608c28104fa228a603c3571c493006628849097ef372c0ec8cec92f7023412d48bf917e09b44bd4bed84aa15225f1c15702c602a24bfc98b05da25fa5ecc181027d0a2e2b580b70515)))) (q (q (ReplayFast.packedGroup 6 0x1ce42a3818308e2050408a811916120fb40848257201e058c12d824503ee1786796838484af1ce42a3818308e2050408a81191612044c21083f307da109408b81471e5e095c28885e1047e073c0fe8d4912d535767a0821d1a1712ac505c33107091ce623881830282045c08a816304c2097c2108fd3138610940a385e10e71270e1e08ffa8bc311c433382ff043a12ac25c85e11c4d1ce60c18471028210840b1826107da042479781b304be046408983f3056e10945f18115022e051c1738303041e0dd46b581b90b2e04444e18d0b0ca2161c6ae84f91392282c0a587389ad7165c0888c591a9225ac6ae858711ba09fc5024d499a9204426aec42b1b1e235255acb431eda2ad24b5c59712d604426a4c4ff09f2258a4b5c9671e0e25aa6a3cf41070935160ca82629a473b4c1de83af119d25ae7488d7708563a5c1ff896a9a3312a41984d0b940a0a0446e442b9d063a5c2158e909a0f0f5419a8e6a9a030c94190838499cb03b40844cdd87820e92669ce171c520d646594cb18966166264fc32506420dfa02bc0570741324e2d18f6a96872d0c72e49e39cca22ec140898693b312cc64549c393b2270c4f189e911a214a47954057868a015c7604c5d85fe18621edc63f0c66157215ac0ed056903761ed806881af19a42b1400381ba000c06b4c5993d20a044684c3b83ca2a724dec0b9016e378a4b2c3231875250e4de89648ebb00ec3ae477d88961df2288c511128526fe26c89be8b6714cc7db40f38b6603ca54ec4d31539313e2dd8edc978f13c46c046c983221b22275c4eb178d30ee27484c2986b220444483d510ed30a622f8c078e4e1baa600c4051a312fb62028d4a96873a442018d76963713ac0e249bd84ce09f44de494389d62fb249ec943057624f2579cc3506b2342a51acc3b069631020f0c359069a39d20efc40707f633920e7cd07039e34020eec03920f907566a28d490802351a0e9c4cd1d3507460e981d118d231640ef8c5c83a307540f581d118fd07560ea8ca483a7074c0fa81dd03d235fa0e9c1d31af607846c541d383da074c6d749bf89a2132c6d249b9899a134c26c8e5a83ab075463849b3936610342018e08936737fc2028df6935302dc05c8c92934b26946258c4f0802315a4d2c9a5081a100c67249a59996101466149a18ad216324b2c97704de253a058cfc5163602c451a8c8a9243109c475c0ef083920966fa8c9f06b2381a3d4c7a9196e32ac1aa8cb08f531ea41ad83591c291ea66038e1a8aff08ec7c940cd8afe03323c1c5090456019441280788ebf3e5c08447398cba282c2e447039a2208ec6c646f59ad610046ae46d9869a348a36bc36b07451a26105811705f20b8a1e9c5d9021e1154217428f92421b644b240e9834a080a041d0b71f5642dc074828f0dea020c7c282bf0c863eb4076853b16863b5483f826d077614ec293865b134a26a4042870281071bd432180e9168642dc29d80ed057e3eb41478ed520fe403c3af85370dae2bcc31b86890c9218fc32385270f5226fc7fc88eb01060f4c3c185750c2211240bd826d0cc23c844dc46f58d1203a4076828f216e14ec3218b43057e3eb476a907f19b90a3e07482bf0c863eb43af90b7201e18fc17d828f136616646dd43d3a08a12b40d39097048903a64d08f85201e42dc07489a102223004854826d02f614ec82290b3134a3d8c1da83d301de30a439c891905ce1bd234fc0e70d3e1c6c2d349a18d12235c0888689213a03a485b89a1201d1bd637a8246934314ec85a88cd02fa41144d0873905ce0bac12386f51139300629b81a7048a087c00e901e93431e3c07790c1217a3d8a074c0e91f0a42dc074900f0ebe044432d817b0c6e18fc17d8617089209b48548fb3091e1cd43b1865b0c7e0bec6dd858319a62682074c68911ae044432d8689213a1d7c85b900f0c7e0bec6dd8583136603a429d9045119e232c461878f0b4a3d8c2b990b51b9642fa3afd0b70a76190c3af90b918023a7415f8b431f5a3b542af907f075604447c2852702f609b432d847b135226c478589a2980342e485b900f0c863a7415f8fad15e642cc147904518013a7685c8f85022242e413690a9136205ec4d08e9d134d42e634488d7216e190c85c8b430ebe42ec2af83ab022214ec15f8fad1daa41fc34490c311b91bd60bf86f4a187149c0be865b08f6234c4668f0b8b463c2a83fc64320fe107285dd0b70a7214dc80790450d12190c85c82bf1f5a0a3c86182d5048a069c85d50c3936642ee3c784c2a1731a2446b8689022242740be88dd11963a744684cdd8a4e3372600d0b921763d8a2e0c65b18021702860c0eb034e407a1e9c26d135226944d083b507a503a612581a501d142fe85e811081d303b40748161208a091c1708211052e12fc75850bd91ae234c1e988caa177069c12246f58c92191c288821f0dea01ac0b850b7957242da85cc28f208a0b5484b81a5049542de3448f0e9e6f161c22b8f36a16b0eb44674c2984da30a466750b384da1fe24d9c1a7049509060cb8193048123ae475826d1365372e2938643083a0ccc2e48dcb1f6d3fde17f863f0c6e3fda858c7a304da20027c2c26d135526fe4df89028ebf03b43af4e999ffa3e142cc4e8b9d16124c74c49b584e226d2403c11705f20b823d4c8070f51270613689c0819b03341fb50af88ce) (q (ReplayFast.packedGroup 6 0x105c52683bd11f20614058487388fe11ec1d58ec10742058c20b8b37149d20661f48a4b0cd608e4004847b075620641e3832310e63b042f581631126178c2234873847218fc22383ab149619ac1f4843f08f621cc1de846b133a2412439c239149614ec33583e9075610fc23d846b14b920661d5843f08fe11ec2358a4e87d319ac23f847b13da08e41f483ab001219ac525847b078e0c8c43988190bd521ce3358873149638142c383ab04720fa431f8a5b088e0ef44ce890294b714ec23d842314b5240e23d842312050fa61d58009047219ac525847b064e2e3420b83e90742423c29d899b0f420ef44464b8d88fe11ec4f6444187420e8c31f8fd8887f10fc220863f1fb52c468308eec9533048c7d34a4b8cd611ec24089da948f11ac21f4a2788fa21f623d8a3690e719ac23e847b146e19ac240847b14320eac00482390cd621f423d887307420c8c43885ea90e714ec31f83ab001208e4335887d08f621c44398a3d13360ef41f488ef088e26760ab8f1891ef0fa44cd487d8cd611fc23d8a328cd710942108e050cd6119423e847f149211bc5188587149519ae210866b04720eac43e84211c0a120423f8a15090211fc5138587148e28a22f5c3a11d82105c19e8163092a111a1e3c3c7074112562f385eb098508e6240847f047226741b5849511ee289c23d8a231c0a291c5148587142923de23f847b090210945114239933a0dac24a823900123814210848108f623dc50c4a478cce3bea4cec4950cd6108424a82390012381423e847b11ee28da1a4cbcf06922eba47bcc1b080e102c5d79039161d19ae23e847f08f60eac522866b148e19b47cf466b88fe11f41d58e050cd62924518847d08f611fc52285872046292a335c47d08f611fc522866b077a23da24ac48108fa11fc23d83ab133a2a645108a45092a2c44057ca47077a02bc47b4b1188fa11fc2408ec714412a66240847f08f611941b58a22933b2a641bd899d0842120423e847b14562b241d580a71e3623f254cc421133a381423e847b146e0d5c2008a9904722c425b2c643073a1072588c349179d2a962108a3695170d5c552499d890211ec232836b13b5158633285608473267454582391c0a1324004833106f600c4024804b16220d6c5488a7114ee08ec830818a96230d6c5364a8b933a2a2c1ad8a9e95170d6c0048e051622102c5454b119c0a08e42a885f71d221ca43a6849f0442378c53b823b14d926761aa899c951740e453845239c2a04ac37d872908c1131620b8bc08013381474e8009184e08e61ad8aaa809f013c37f400989be2a2c59d84ad098a120423f832f04720dec5708c1b047600f422f85f7181e3bb435286ad0d5219cc345872b0e963a44291849f0816128c1de8b0f00f240ec004833b179d08e61d58beb0a0e0d8c37f86fb0de61abc386874904722e345888c0f07062b8476e8ed2962311f423f856908be0f7c1f38c1b080a02d45888b0e95170d6c54584df14ee2a441b186f30e922d945364a8b86b60d3c77184a9095a2a2c785836b1e053c2e19f8a99882e2a62781ca99082e0fc2771c35b08be0dec54f4ed383163b4a76ec03d03163c0c587813d17193b4e75a8b0e847308e475e4ebb847a1a4270ac48108fa3852750c363184d3a4623e847b1d210f7e23e847f0ad20f7a74ece9d06ae0d545524e9d975e26761ad8a8488bf11f423f856907fa117c4ce83de88bf11f423d85f707fa117a73ac47d08fe10042b48e750d8d3a462fb845e9ceb3cf41ef4363890211f428383629c2b019c1b24e09825611821f0c47d08fe02e41f04e0786ca1bcc3924e05955e0d6c6154c5d88ea31726fac50706d1300e26c8c029bc7012c75d448f8cbe123a6e6c17d1dc5372e2c78591133536be18585b10c9913c602e84f09b233a840e54c859b9a373c1a98c8498c331846c88f3089e313c41a14c6198d231841a58c629b1f20bc4088d8b8b0e04422bbc57b0aee19326b5c3cb0ac50bde2b8856f0c9904ce0b982f700ea04ca6aec4dd0b35344e2f282e48bfb176422885fc8b5b19a478245ab8b5a16ac2614d0b85861dea680cf3b1d9a0d9a5a9c5b1182d2c6633186109577127c34c80008e730fbc22345e1867e4204239c4ed0c9911c609a824a84af12a40d741838306344c6804183830611c40b18ea50282095c79383c10126025c23983830bc20c944ef8193048a2c6212bc47104ae01b41c2818308e2058c0a0810501c2095c03580292056037c1988b530952080c12287730e71095e81582570136059c0b1848302da2aec680c2571e5e282a55cd0ad1c09282e55c8f0e914b258c140826f11491ce67978201128117860c1847102c605040708ea504ae178417c8f130956145450545e1843e1db4685425788e2095c06f80e10e7235ac12b80fd0842060c2388739032e03841868483200205c408c8115026a35741078d0112d636044e18f4706ea17841254d819fa609846bdc547210135ae0cb8d011ee51ce612b81050e72091412b80fd0e72038406f830d0306120c0c98d6b035e12bc7b98f81048d35ae12b819301fa060c2388483040206ec680896a9a930fec2038e9092d7038406f830d1ee625aa39cc25701c2037c1868183090603f4082873903263f1c0d484af04023dcc0dd896b82e204544ef473984ae0414797900f04be0234101894084af) (ReplayFast.packedGroup 6 0xd3472c43a18a760e82582c1191fc52bde19083231caa33143f4c3531c7509e643b82790fd1186e04c861a95df135421f4839907230944364adda1423b540648520959f12a42598218958f17645a486510b0e1c747ba4abd8af60fc2550c17f20010fa61f4825e92370bd448d4a8b82fe3c7a541c3c309e129ae1768f3694d313c4533c3c30abd2996582814094c719a47bf4a5d8c9a10e452e4a61878a13c252fc20b060a092a4a9c95304da22d252ec57707ed296e3b6838494af09b44a74a4f85f23dea300c2ed0c0128b62998a2c949b258c137894691373b9444d4a4b914e09b44a34a49917609ec49d4a0d92ba09ec468499d941a267446c4a0d84fa0a0445349bf8c1e0e1a4dcc57307ed26ce4dc89bf1b2a131c6c949a18b1e164426145579342155c6fe49a19c8e155472d499d84f6258a4b7c8f104f625ba4cac30d012201c40b849919d4e38924c4c50d007e3f324bcc4b106e91a4611a8690814f029c0948000918b099c13d88c4912712e444948c984fa099c13d88c892eb14f404148a9857622a2165c63520b108261658bcd0411259667f812b1a750f26047853b07923b02451c17b1145240e3328f7e91ff03b471b48f98d9e157247bc5bb1df123ae21980cc9127083c3ba46bb8d761b0c141487d872613c2439ce2f081a3862438c5b11a15206625584b90b351d762038b508eb3093c47f471f849e2c5a389c9890b4d1be62438fc88daf19b46b546b39d86038c07e8f808d470fec33ac4d916a119ae2f286671d9d187e25484b30b35085e10b806b202910d621a83f0885f134c21741d59366075230ecf0712cd17ae1d785291dd515c609e824a8adf3ed4000453f89a2132c26a8e9a885f00f411d8b10850f065c6a242199ec61572055ca6b01562d5c5d98be9162e3afc3a485090432088421740ab958e14fc10c8ac720ea08840558acf00f102ae14386850d6202aa143c267158e0a1c29fc0a1150511e601d812900f910be8278bac87f3134c53d8a9c850f2b1c18683090eda2e6410c822117660a1c58f8a9d007a0a6e60a86ac850f0c34184876d17322ecc56385070432088411f8b8505362dbc56782871e762ee434687511d790a6e184830b20a62ce455e8ba317721d7457b4287861a0c243b68b9917662b1c83a831d0432088453a818d15062b3c0288f3b0d0a1bcc3388df5017a02dc2148ba31eae2bda10cc42f04de0c2418683f9043212e41858217004a0a6c5b78bb3158e08dc7a08b99063a140c53a818d0c9218ec5d6855d09ce413c2638991132a0a1c3a4442f861a2ecc563823712f10fe65d98b5717d2089c1868978815729d454188ff1759004634c9046800f01a4003835b1541001e5fd80070a7e2eaa003c06915422b74051803b085e308426380ab06ee2f9c2838067063a121c242848908f20d4c5e58007031a0cfc1a08675002212cc00f86b30d460fe45a28c0d053a15b414b8b788a7f11045504479890e1224028805315dd11061ac8068887f10045a88d43134110be05c80b716f2420c60643e9978e026427843c788a21d621cfc61f0c3a0f54209842f00331c7c3894009875600640048425215504862338520815f048433540199d3a0eac0568019078e0e7c1988013068612cc58080090756239c057855a878f11ec00c8481073e11fc5118009078e108c2cc43c788f6120423f8a230ae615bc475439f8012136c74e40af8cd219942c94019815e006400483ab0ba23f741cec6090b2d0d261fd8c0e815f02bc11cc47d08f627d2057c01908fa11fc3368421015d0066004847b0756006411c8349073a15c42b983c70162289c1cf8ec10a761be451e43c78472006423e847b06d628da1cec3490472006423d83ab073a0f1c43883e913360dac2f543e9873a0dac00484db07560e021e3c327064a0c8c1e3439d847211f400c887c869308e423f847b003228ca11cc421003211f423f88fb146100661d580191f3e08e42378018867b0aec5ae4239801208e42df85968247048c2f782e0847308e400cc01917190a7e6098403176908e647d801908fa11fc1f4401984720064210847d08f6023c47e83bd1d92294211cc01902c62cdc21185970011006600c83ab0882006411c841700120eac211839d087e11ac2cb423987561b5a00cc3ab0472006476083a3084214fc004847d08f60eac442896509b60e0200cc23907560cf40048019053e105c1a4429f88420a7a19ec543067a0e9a1a4c34906aa0d3c5ca429f8472108c004847d08f60eac52980ef16ca0e9c19e801908f611f41d580ef16ca156c52884f915162eba11cc239001220642b9857508fa11e423d842101de2d9417b830b14ea298452f8a0d053e04145314819801215cc23c80ef16ca0bdc533840307fe29941bd8a6884730eac1d28ec10a7611f423d86f914a2107c40c80090ae615d42b3823890331be423e8a5709fe020c4ba46f9801215cc2ba85670aae08e623e847f17d62dec60780bd07ce1c2c37c8ea080330c9426d8331003208e2335c11d005d11061b58ec0873f058c1cf844687d31094524423986da130a004c47d08f619ac00489f481630e841d1864302ce1072004ca4b0cd608e4004847f08f60fa440c832710e602c4527889311ed02c65258239075602c42358440816308e4525866b07d22064439853b0a86192423f847b0756))) (q (ReplayFast.packedGroup 6 0xf2c42d877d10c221a422984f91d1911a613c842b08ce0f0442d854f10c109e6215846700f611a47e1846f079630d40c1858710921e6c59e82788b0f044427c8ab488d310ac03d811108d20cd4436871d10962cf47e1846f07961fac3cf866b11021ef427c845300ea34ba234c3270646124c735842b08ce04441e581831cda13e443b888908a61f12215c07b02220c8c1928327102210ac32d846910ae225454c888b0b0e220c1ea8b050796226427c83351cd9161e234865b08422252234c81100f617f4382845d08d2161c2fe8705102211740c187c08b0f044425f84af0b261edc40885870bfa11442fa8e8a8bfb17d440881110b0e194432d842b090212fc257859300f60c8c1928327109e20fc54c88870bfa39dc3b88c0d071a3a122fac65b102201ec19283270e0a11445f387050892204422885f508ba04442c386510856120403d8b5708d220f444485290cf511a61928327153211a43d947058f5612fc25785930f6e204408885870f5a1f8c21087ef0bb21c123f7c42b00f60cd438ec325064e2f2a382c7ad097e12bc2c987b7102204442c3870508561f8c1c68651090217fc3b8871d0e811f8e19187bb9ce2124c73447ab8f561eb632d881a8f570bd40c187ac8cb71eac08887b7102220bc22b8b7b0e661d546c7865b00f620345fd85ff05ce2dbc3f147ab82221edc408882f08ae2dec398865b0856120438e8bfb0ff214cc3a0471d90160442215c811022210ac2c387ab10d510ae215871d168a2f3c38e842b10221edc088865b0f56115c5bd87350ec60e843dd47ab968a20245bc83a10f5609c444c479580f6214c3fd82710f291eee0888323064e2484213859f184a171c7a982bb17991c7621588110f6e01ec0888325064e21ac42288651532115c5bd88610e6a1cc438a87630e3a1eec41a85a307aa104e209814f1e711eee2d282bb1ea510ae5828811097e12bc2c9807b02220c9419383cb078221a4435884509f2161c54c8861092610aa3dbcd8f097e12bc2c98abe8e0b0c9473d84931cfd14ae2f282fb1b750dfe2d282bb0b910b7e25f84af097612d442782df04ee1fba16fc5e5097e00b417d828104fa20043d182df0fb101ee1bf818300f50dfe1bf87ac80f7206c408811100f60f1e2ed817d14d500662958019078d0dfe1bf807b80f620ba245cc25084d0dfe40884bf095e01ec2c9811105de161c09382c906420c9c1bf83051c550dfe0938cc480f7291c03d848b1f860f2c1bf879b050221da1bfc07b06fe1c142378453097e12bc2cc8af68e0b1c14245807b022211bc1e587b703061eec3e287bd09f20cd444b47b7884201ea382c48b00f61c141e0877d83061eda382c48b06fe01ec088832106461c1442d845308de0f2c83988688e0b122c1e0807a8a9f0f5442e448b816201ea1bfc07b016204441bf888910de01ec23783c110c213e444b8335084221e21bfc07b079602c6190832508de0dfa03dc07b0cca0c8c1938705124101ee0888323064e224403d8877111e22243be844b1102309442080b109161cd43b185a50576310c2e482e905d6160c3fa8c5d0f8902c61918325064e0eac05883ac80f7205c03d881a8a570f54778407b91220444140852b16f220e4294885b0efa112c41a82bb1a7e1cd42a7807a907322440888323064e2d944e385a30b4a20e24e3c9c717461eea5b2c891050214ac5c283b30bba11f4225848b16ca1cc25c2cb790bba11f4088885b0efa112c41a85a50e82271c39887b709160eac5d6452b8bba11f40888323064a0c9c3cd877d08961e7c5c285a50a561d043988b7b07560ecc05887988a5714a42958799168a1e2a41ec323064e168c2d2883c96cb1d042cf8b64998b00b400d80e2994705fc09f4af786420c8c1938af6993f3314668834b19cd30861a68e42875b0eb41dc8868982b1994607c9750ab92afe1d5832106462afa606c325064e1d0481985d917cd2fee19283270bb617644068a99102d202e19183270b46169440547e385e61f8a5f4c73707421e6239bc5330e6d19ee27c867a907f0c8c19385a30b4a20fa5bcc323064a2de241ac323064e20d4612885c970b0c8c1938b84979b13e4420483d90f2309441e4801979a20025f3c8871532213a5e7c80107422f36137888e9797212c54c88789773176432b85fe9017202c612881489b3136476d42dd822e0b721f3c47f08fa0f9a551c4d915452eae34286f31511246e48d904a94f700dc2698a7b033d01e6050806700f21a1c341c68300c10b7e046820b05be2eac12d4bb38faa0cd43e84bad864211d41c343a187860c8c19283a096f30f14847446788ce2de25d5c1b9052d2e8e190832508ea0e1243dc47b08fe1204432842110b91f5e321825c8f9f1f3c54c87d6907f20fc612887a97330eac7824b858f2630943cf4b7b8cb6122a44bc32106460c9c7378e3d07f639b2448cb7b1122197c44b4b7b8cb2196c4474b79864a0c9c8044b6f8416091a5b2c323064e24825aec66d1f792d5e1e58c9e956b12fc01684af0642006c19380e30b322ad2582c321064a0e02234c4691609291e19283270bc6291a5a2c54716892d2619a86210b4d2d16191832501320ea2588cb1104f6099c3c54b118f0a09b43e44af799c22c4457b8401069a39aa588c32106462c4259cce0b06b2328a58fc323064a14ec1d44b119ce2) (q (ReplayFast.packedGroup 6 0x16aa30ac00f12d518060078fba8bfb003c6e545f5801e236a2f5c00f1335177e007867e8bbb003c8124593801e2db22c3c00f13bd151600785448af7003c3b9454f801e3d8a299c00f0ee9130e0078f148293003c0a444c1801e177a078c00f01e112fe0078eb081ef003c07b402f801e00ba25ec00f098512ee2fb849e896b2b64634424384860e02190c2f5064112be32b860088d30bec7c544678cb2324a222c045180510d604a8f46885715ec21a441589aa1d72208c11d0e710f3e0048b02879300245cf43bf80122a521dac00917fd0ece0048bf8875b00245bb43a980122d8a1d0c00916590e7e0048ad287230024602435d80122f72193c00917e90c960048c08864700245e142e5801e093400c8f7284870e1c23683748483199c7cd415584da0062013c0270057099400c402784821f82010c009171500661918195032e25ec19180210032009c17283d0804f0c8c19280270b0200ac19383b505ca1e92013c323004e16043c64027864a0554191835d05020b240c9819705ca1f6c1c882e70486009a1c8cccf056e41ea1aec323050206640ca8197205e3bbc12d863f185a2142193c021032a065c7778866864b006419182e5111a160414087a085cb06540cb8eee82ab0c8c0ca81971dde0552143cd130601055619180210b020554143802b0f4a0ed44334287832606546be41558646160400c888d04fe1e82015c019064600840aa802b0f41055600c832300420efc1db886280570ecc3cb40278fe60ba442840218132151c143401983060c8c8178197032a096c0b1863f1fc213040158027097a00641ba8465088610847a440198646160481781951fc2065c777825b0102190c725816702c618fc260802b0042006422283f7064a05543cb87a50f2217ac3ce4155864640bc31b8197032a096c0ad8019093600847f0863f02c60e6422280810c86392c0cc82e50a4e0c9c23f835d02e60e4441988591086217c2d480e7021a114c2ee839f02a90e46260802b07ee1fc441d883708a6341a1aec7b50fe21eba193c323205e06547f0819704b6006431f81630042059c260802b088a0fdc1928323032a065c777828110fd0066191902f032a3f840cb8eef04b6056c3218e4b0332058c31f82e502ce149c260802b0042124c7ce846507ee0c9440983270f5e1ec43df87b900321f1a193c327109a20c4423885110aa16a43298630864f064c0cb8c6b208a1fb43fb87e50fce00662d48018864b190c7ef4323a08a1f7c13a82770f123e24401432188aa2ee218ac5cd0ba21932189c72100821b9216fc15b02c605020a7c45308ba116452a408791922292014c96f050209f44564023804632ac1a98e1a80470d341a58cb6801f008c007826f1f621fe2011c00f05021e3a00dc3531be5003e411800f003600a401184b5058a0eb47d4401b8052021c01184b50392006a043c023005212d40e487dd0f9a021c3c2800f08460ea43ea87d91692053c3e840879ede1f241918b1d0fa214cc0078423084a1f5404387d885a314cc043401b895e006c0d781ce83133c0453e83531b65053e1928b4507922c4206ecc9b06963292016c34d06b2380a014c189001e0b0c168887100523dc429e8b450b6236d40d98323064e30940a784bf005a12bc190801b053206bc06e8ab91022100416f40dd897e12bc06e8b550b350b7e0a78321064637cc64c8d8903ca2eca014c00f1b6a0b0c2d884bf005a00a425d801b16a609e418980e305be080c6ae821b1fee40b2189c00f058603b47b38323001e0b0c5a98425064e3094858817d0cc233940ad8b1f101e1fe439b881485bf12fc01684af0036038c571882b0b35062600782c306460c9c61282df029e0c841918327186a062216fc00f1b6a12fc0168325064e2a6414c42d1829e0c841918327031338046fb834d1941053e0c482df029e1e141ae827d0f4d053e16f83a1168a21ec18a8313056e003c1878325064e09ec3e88423084a0ec40428bb30faa1f643e98621169212443e687310b621c041c8862b0c4e1054208814f07aa0b443e7435d801e19a40c482df07422d1418a83130f0a1e64211842503e207bc3cf87a3066a2e641ae42df85be0ea6212800e85bf0e845a28189062a0c4c00783cf11ce0b7c140886908462d4c1d442df968a239c00787990f461e9c2118b5318461e7c16f8792879f0e841d6ca63001d0e860c4800f100a0eb43c58423084a1ffc85883bb20361cc438083a10ffa021419a83910a4e40b21d6c189100a0c54189800f04da108c212879f17d21e8a1d4c841111e1c4c44042df93fe169a0c4cfb10ff2003c2128423062a0c4c137818884f319a42eb41898646208c40d88150ff22c7439b880e816318fc30a407b86b2374a007c00f031202c413c842b00f60f3c16f888e84f32de41e783ad02220ea40588323064e248431a827908922dec39e86e30856179425f802d095e006c2cc80e30c260b9c59982b71f8109e621585e504f10f3e0588323064e0f3c23386431241119e2b0842a875301ec4064189974610aa007c0b1084e02c421584bf095e00a425d8323064a0c9c61280ef083a18d4321863d08ce2c141e88b4507521e540b1800f04360bec0c4400f897e00b4007446786460c9c0778717083909e625f84af1c4d02c6210842b016209e4234842b08ce044419383c108de) (ReplayFast.packedGroup 6 0x1dd448187750c4a3da477780550122093400c822d04420c1c2c384c303ee1bd237cc6f90b6e12f2312c77512061892335c35906a638e472083fd1c7518963ba824d003208b41108a631efe19b4183830302fe085416d8b4b0b0e1d7c1168221060e1dd47bf8b7f04eb19b42af83ab056e08b417382750f4d12360bd866b0c4a12323d3cccf11ad09ae4d28d3d00a206d413580608f4b23cc15d88de844f01ec113878a8f47003c27447a19aea35841ac8c548f3f10cc852479d88061034696479b99e233e42008cf28f33183406d479788e60d0a3cac7951abe314c1a68d648f2b1e541ac834b18991e5662583531ab11e462dc85b50979144e28980da8eeb3ec473246f59ebe13c4111423198c208c43c545d58df23d722e7c4071a6909de11682e704ee3a8a11ac5cf0baa036a116c221045a378c37a823504661e4237ac6f50ee91e4e5e98d108f2334745e88d328f1f01ac04d478d8c7619242ae478b9ce63144664834b19a901ee642878b00f6321a3c5c34b069a322237ac6f5046e2ef468846f58dea38c22d5c5ab0bad1cbe07e81030145008e011872f1c211e265798d0c8f0f13cc260478586fa157a3becbe317b11dd665c8237186d1dce274902c8ee3199439dd00f0ab91b463688d108e73198c30947378c7a18cc2eb472f9c420d64656471d82fe1d1a148c29109791c6e06f81428e230bdc25e422d845a2ec237ac3591c391b462e28d148d93188405146b3818600ba34fcf3f20d91a4e08b81408cfb130430846759eca261a25cc4b90529193602d897c8c8f1ab401d86930d162e3a0ced057033903be07788dc8c8b099c463463989ae01040d044bb9dfa12ea1f2c4a50a060f9421483748b9700f4608859d807a3cea2b4c23b0a0e0fe2297c50716e114b63b69027214910f621e84f78a260dd2166c507063a133c2b48ef31dd1047e08f802e854737541d883bb12d1039e01990428177168c32e8eeb09d6169c15d80e70a5e14b438d87110da21b8c3b082a32132401c2e5856b01760b3427b86c88987056c7df4261861603b405140ef84f60a04136827512ce28144d8898b0c7225d408886d70cba28041dd90190e6a1c54322864705ce0c344168c17139a157c2ae83c313f216744f0891b0b4e05fc4f9824b01de069432682610376130a326c17f012a120c81846478c6a3dfa322cccf056e0aec4e686419fae3dfa31cc28104da281453189b08733036c002839889d7120434f426385ca098a02cc05900aa028a1f4c4eb07d22f1a30ac6150c7235bc2038d5a8c730fec1fe8d628c2b1bd46b945ed80de028a2f0c95700b70aec0884005800a016a239c00508e50c5600283148af300144ca4577800a29722b2c0051541122600286b2890f001476b4217800a085a242c0050af1120e0028614888300142bb42f7800a0bda21fc0050bc110be0028d9087b300146d74259800a2c32124c00516a908be00290008453001412c41a3800a1cea0b8c0051ea105be00285ec820300140804165800a15920afc0051d85036e002864c814700140b84069800a016c1a1400785ea3732002c069000e0adc7ac80d1000a29ba034c069000e0adc31c8483090e19142eb842680d301a481e80d108821dca034c007056e3d62003c0a3000e036c591806907b22ca41a98a7881b7028c0038a7900d20ca439c4007800e11040af400781b619f40af8165000e05bc56583d906fa01a4566834f15a905be0b78bb707b201a41a98bd682df00dc776823b0d5a1a4c345816f024e01f400680d282df05940038483090a05bc1bd837d00d211dc2f9835b1f2a141c5ef416f82ca001c241848515ea3bb4354874b09a608a47ca8b5b0a0e429c5ce416b988626120afc165000e29bc0af8a8706f62a4c556842f06fa2a5a0afc16b14de057c33a86f10d5e08bc0d1416b81b60414539415f881a100c55890871535036e0b5815f0e6e1c72051c0a3165e3d62051d095014605bc32381f704c2057c0548a0a8147028c7968a87159601a4323816f0c72057c054855d0c82028446c40a3814601a42208a6f0996010c0b280070906121412480b908061dc4378869501b6049c0948477150217cc307843f1561092654d824906962a321ecc48709120f64254872e8ee70014565477189962aa22cdc5750b351d7600981ae8e730d64591473781a204222e1c6f30e12170a114c229177d1afe35f83748c83154c5db44d993062614226898a889f16342528ebc82cb0594227426997fa13620b2c16507fe028a0b2c165210e09a45d38441153509a684f816582ca112432086390c2105960b287390e6e09a239cc483090a053c39c844b08a224da39cc4850906053c499845712611cde0b28483090a1cdc494892a8e6f120c242845b08aa28da227c165090612144f389e5089e24720b2c44902ca057c59781408e4311444fa471d800a2b0a389c2370ab11c16136827b129d0f8e05c840307c51b967848a9882ab178c6c2402ba08a055401587868d7711b408c8eb280b7016c57c467f80e6145410d467b82fe3d6c09f4097812e00ba335c17b1e6d196e15d9098853708bc0508037053630ea112c2250d762c5a329c55d09d3190c31b85d688e713a4239400f801e2682318c00f159d18ae0078fe48c4f003c4494495801e125210cc00f043102be00780ae8c43003c4ea45ab801e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a7467d40ab81562e041ac8a7e86ab19941aa8a8f1d8e13b41cd43f58ee200b2165c7170ef500b610087170ef60e6c10082cb0abe0f0c1d5802d1f12152c706878900361fcc050833318e20fd421a8eef041608fc40244358fe6254c220880887eb028464c8ca5194e08841258cfb05ce0fe421a85070d5a1aa43538c9d0dde1d2c1bc850d093e1ef4246845d12250b2e16583cb0c1a080438b83f48c1b080470681ad0c190b2e10082cb06aa0fd63bd81ad07e9202e24983549013295c3f9480592361fd2380c7170ef60e6a220c8a30e621c04220826d1dca2552151c1d10545200e0bf8f5b028120060508d008f9f01ac39741d583aa1f3a3ffccab0142343a3fec005014601a4049802e8ff73cbc21347f9897e017a3c8c7910ef51fae4c682bb133117b66de849e885b12fc7a7427380d617b206ec0c3090900b633683cb07023b1c165842d0fd6143c00e82728037006c01680dc8dfb1bf477347a39f1200ac29b85390f451f9e3f3893a8fef0d646a947f59bde37b41ac8c9689b31a2c000416b92fe13640b547f39162226c45b47f18142089200dcdfb003632623f7c03f16c11fb62848b608fd72da45478ec70f2d1f9e17989668fcb179418045d5828e06c430c45b3a0d21752220c90f0b66242a1f8c44107e11eb64b08967121a0a3c4ac4787a0a20912381c53d0c5512ee26984bb033d049600f812487eb0fd449e44ed89e213b2222c8a911690a26144844489db313c19f88e909da0aca11bc373046d18c681c8380824b0074092805886af053c22b8356888f1c0c71841618e8a1e1a0acc16102b102be0578446845b190c11646158c62185420587ac8fab1f5452647e394be09122ebc6030bc613dc1c240c78192031c2eb82948fc3143c1ba47d584fa1f523efc24504960bec3b647dd801e11da289cffd05ed143e28785128fb713dc58483d887e710cc1f9469f8a121a7a0c0c181149d1f5613389ac8f6701143ea430b86161eca3ecc5fb025e2aea3eac03d008233c23e9c76d024642923cfc3810f3e0e1a139c273070d1f4679281708d8b1e44300415982b204fa241c17f09050dfe32e837e8c5740bc31546278956189a2f3c1ad209d164e2c085928a6716042994283835a0a0a18fc047063d11160bb8ef6886b06b422240eb81d610d2208c5e7082116062c0802a8beb0b54256823f0956422410e4171836605c2229c1ad0d8908ce2298ac6814f08cc05343f984760fe2148c1990be9046e08d8290846f3e2401582368f9f2314456826d129503c61588f7901e11f3612287c9043d0c7e18f8aa68f5b0ffc3d68e528f93091416a824a8c033de430047c7847e245a171c2fb043d0a46013829105c51a6679d86991dd11f166f781f3192d1f061cd87bf999e25823d5cc43199e11241d58fee844b093c11242e1852603cc14a429184260a4417042378a9e08da318ce8f0f56393430a41e583ca368a0d1d07b0cca1e3438b86310ee6068c00747bd967237e23dccd5d04051be637c80da8f6f19a43184563835a19a42b147758eea262a3dac6650c2d1de629e8b1a8d9f06b433488f88ac71b3c2b1477585ea24520facb251dcd07ae3ba81eb1b1a07a465b41eb83d607d462f47759bde361c0f68c968c4b10342028e16850f0a1c18343f5857a0ae44c94223a04e0fd4111417194ea05c2306c93f128a3b94484455b8ab63b1c58445ef86a631922f0c2f312450fde7c883f687df0fbc29045d78612028a2dec027001e184a271c423210110b631d86490ab50d5e225893286ab20941aa835b06ae37ea1aacc9906aa32921a8c35b18c50d3e1a7835118d10b464af8957128e2584168895a879b387465c83591c610e6e2f082bd022109de162820284eb1e447d6406f80de366a139c4650ef108de28b84bc83f304140fc422d8c7a08b2118cf770bae16c40e5422d8a2e1e42111c5ef1b0506b60d682230cca1574110900e835b08c4111855f04ee06b4116822104e609d410083031bc608dc5418226846f08846f181ad045a0b541cd823684eb0884111900f04ee09d42ae4231835a09dc110822304e6080c2af822d03fa0f0c278823106fa0c1c1818117020d0e6e8328ee11fa5041e0838e8884ef3e24111415d82ba05b4054426b800a0d12132c2f70b3212a42de4223844209946f18223035a3c5c4a84265844606b471f80ad12a208dc1328a610401099615f8950844708841328de3035a38fc5f18951044207f483282230c4a3eba132c1ad1c7e254411682210f6a099411b826b17c602b41e282771a260c045be847519163acc2548fc684ef09dc75b8013002e29641a14277895212b4216834284d708841168e3f015a19fc3ba8301061217941358385078a18343cb426b802600744f88eb684cb06b44a887b5046e41940d68e3f045a08844a88201060e0c0c184823717c602b45be839b030201a42548fc71d6e00c400b84e309660adc1d5809d039a0f345328d5d04ee099413542378f1608dc36c47b5835a07f483282308f4f05c421747999e12394219ec5a506791dd66608b7d03020bf40b682168deb181c3cc4625a0c6056c78984b1085d06b63ba86251dde18947af87a7044213c437a81ad044d1ece3c880da8f5f18f416c82b08db31ebc51a83590db11ec60b881c88f5f345c68d835318711eb620486148f5718542068e8e8f4f) (q (ReplayFast.packedGroup 6 0x2a402680270496091425c80cf07d6106423b86f505f64232113cfaf011e109c15f8105011a022c04480a9044e07dc0e584f1095212c425984ef12420fdc0268027048a16cc1c243f786ee0cc4122801707ee087a2d9c3eb2149089e7d7808f1f12109c15f8105011205b40b38163015202740fe819320a2069c0d2854901e60e1406c880f104619bc113841907d61f82113c427019e2484170863d0c8616dc16485b3044d208e828809d0be6186411f869f8f2a1b6401d869e901f059c0b18c8b082e12c40678375204e0b823f5cd411b86100c6db46758fd6203a132cd8b131502a60c280a9011a3e240d68674842f099406d411f81fa065c0af872f023e085a29fc53f098e133c72e460d8f26334c577860d1c651f9630887e50c31207e33184e90e6e16ac30883790a2d206e2548cb0899314fc2648e5d099e396a264c4c70992397a40bcceb03b237223e6c4cf15bd1e76082820280b7016c4e4477592f20cfa178c2f10ee90a1e0c98548804f2f8c2a481970332009c12282868f1f07f40ca85488f0701ec36c87950f1600ec284906d0d0a1a3475f86f10ea21c7c28685e71b6d089e36c87950076089a34fc78b03aa133c3c14227844e01ec36c869f0f151e0e3c586d90f0601ea35fc5f90f1501c6065807108761afa0f2c79d03c9195632a8da5099e369a32ac4cd0992131c6d444b98f9212e43e644638256118a133c78f04cd124632a8490902b37440328d1c9027058c7b447e78fce07cc0ed8c7c8bc306e47f042f185e21782408c1ad20e1203e667899686370c6418d8e34901b11ec23f8481144507960f28ce6901705c40e5411b804a046c10f47b7996e07646d8478f84f6292a133c8a704ce230a390c26d1361112e129878e888331246a981ed1a6d10d62258440876f287447983b714810fd67658fad20190fbe21a83f50e42280208ec11d07dd1ae625b87b68c4f1604313443d80e210f2359c1990d6516f60158f89103d099631a826486af198c2de42498d720d5c1244435886a279a202ccf51a621014694470380ca411c79a8206833b00f40ce46d18da2342214ac98b122a116c4c240c9852e0a540648f448c030afc67241c39fe6070c321860083bf077c67045598cb215622a1c04704b10e8e76083a30a860d121d7c8f1075e238a2efc1bb0bbd170600b8eb909663bd224bc4970cdd0eee205870285b305ec2e042a985520b6406d43a781260e9a1dcc3b911b20eec4fe43b9877a0ee446b480984de269a402c5a513891ff61a58c908ff7333466d834b197d1d1e7af87468133360404a8099068114ce2998fa504b51fe627880228fe706ec24147e799ce07646e347478e8e13c42548ec48dcb1b9414a47d18ff200ba3e0c12b025e354a12dc2e504b51ef60ed81f319051e760f981e718cd02ae4d280a101551e6e01c804318891e3614089fc8f13144c2cc477183fa0afc832475d999e279a3a3cf5f09e214cc4ec825a8e07101c6a547019aae102470f46f9837207f2353c2e504bd15262ee8fae856b0eec1dc88b2812f152406d40938126025a058c637016104ee15a82c6826f04ec09b80a28a9305c42a4461d91ea0bd444f457d9fce3ab42be8ffe8c1b0d6465d452b8bc62af2246c92d077a227a226c7d1038d112e6a48e4f07fa3972220ce971caa100474641df83be330c1fe8cca886b27ac22689e487eb112c22b89fa83c318d40f042cb90e63542124c93708a224c20f0c63d0c861be2063c0c7052d06262c38f4e806312a425884b3154e09d2016c02d00621e8c816416992b20bac4864031805a0b2c274853b09c607841008221049205a4182812707ea08fc26e81af00621e2c36c807b208e1424342868d1d7e1d4438f85e7031231fa1fac02d05961094211853b0a7a0804438844082d300b4165853b09c60d540b44249805a07841fa87a30a56173412443f583c20804016866910e23dfc211842507ea0b2c29d84e9086a11060e882d0886b08fc6ae8f831eb63cca1fac02d084619a41848169059618fc29d843f06ab0c3c01142cba05a00b2117cb431eda35b42008d5e83c31b3c01641d599ae078472083531cb905a601686690aba14ec271801a805b0804380802c80bf0f6c6dd402d840200b402f82e71c1a0b2c2af83ab1e5e1f0202fcf89005600b410081d5045e3c7425580fd01c205fc0b481451d4a045408c86211f72017a0b4c02d02d208040ea822f1e3a12b425580fd01c2037c0bf813705960f6c3c682470e060a5c81f806b014508be0b4802d200607441008597045e1874088422f9bfe383c1ac8ca883ab3834016867b05ce200c22482011886202c4b041698ee20804380802d02d205fc7c4802b003603f40ea813d026a0c0c184822f000a161c036838483ab1e240b480fd194e006c01680e101be05fc7c4802b03aa07fc3fa8fc7047a12a44bf8309022e1ff20eacba103a21f9c3fa4169805a05a40bf8f5b09861d1c3fd40ab8f361e746008d1e805b075401683f504020d541e187010402088433285f30a961e2400d8ca7093e1d4435780ab086a0f6c2208efe83ab0b2c016820106aa124c3328f7f1f120f0c213848d0c0e183c1cd801b082e02ac3cb8ecb03a9123601683f504020d541cd83c30402088433285f30a961e2400d8ca7093e1d4435780ab086a0f6c6dd84418f2e13743ae443583a2) (ReplayFast.packedGroup 6 0x18668e8815036600cc6e880a100c101de01980a1035a374440a875900fe01da251c1051ac1104e486877d114d081e2018e928103204c04040619b72104c028824f00c21a0475f86b1040e128c84546138aa6028434c460d807600d40218c388b1b1894715444f8bf2133c227456b8ad612943e6456b899e16346a1850c841317e42678509177e1d2475f80b30ad608222f7cc53192a0a2c67645dd804e044421283b88983130430b45bb886a378a0b6c4d302d915fe2688ee8896f199c2bf444b80aa112a18dc31d063500c625b80308b6f08f43ec45b3801e2c622bfc5e3215d12d616281a286a3012475a434f896a15f41a783508afb17bc6cb4405880a15f412b83ff1a5915f61fe840b19e5106e20d80988a9315244b342e384960b8c12240d5801a035212bcc5704ae35da297c23b1545095e12b857c80f301440d6807884af15fc62b416d80ce2a7429785070476095c22a816c89fb133437f86f30d5e1d2457284fd1dd115fe67c8d771af2154c26380a1006606b434c8d6706ee0d6c6b441f589a207d22bec3591ac515961bc861a813b30f404e8d268ac739841a98cd88a8719b4607431185da0c4219cc72111b90c464d1826d11990c264b28da285e718fc4808b0885d326d451e42dd8c6a18f4321844c85a341ac10f424393fa3e2446b41238246246c236814684630c240ab8163022e150a0e0c1c10f21088e01f833883a307444c582e913ad07462f982f312fd061677480672091041e04c8ffa80d701ac013817f149e041c2b189e280d7041c2118425022e0c240bf8027005603f408280df01c21cbc1728093044611b40c2811f04e601ac02a821310e2090c82881d103fe0b420c2c423020e038408b83090e5e037c17280270056024c0c2810502fe3ffc16e857d10e201642c3806d0e6e40f41c0406ba14a01ac25586308447108c08380e1022e0c2439780df05ca009c0158093030a05fc7a1418585f204f41c1806d0cfe088c1ba8387027f12ac81c4107822e0c24013802b04620c4411883c3004e05fc08b813f020e0be445f4107846210940838423030908c62128117061205fc01383d10cd2159408280df01c21cbc17282310b6600b402c857b089620ac2bf45b3a07a1dca118c20107a219a408b830900b2112c118882b1e661ee22bfc61f1eed15960bf8a4f084a009c36783d0820f045c184817f004e00ac1bb8379020e050406f80e10e5e0b94049806d01360f4402a802c8623037c0708310811f023c6b041e98f8a07c40f78cb680fb3bb4356868b0d4a1bcc01e850700ce0da47ca807d08522bf20d0c129122900de26b803703d206822a4c2f51219144e3de8bf689df19944a042e19daa309417044978c6a04ea226c0db062a3df40a44435886a40f462e443585fe060220cc2ff200631747c18180882733240ec8db887ef163c10c4399903613743884347896212ac7be867c80df01bc0a0434587824292199cc0706590c46049872e850f0d4c71a42698e6e184212bc03d20be065a113c4ad09522dca10ecf09204e3faa10dc7690e321b6c20942178b2e181410b41e1881a09a20efcf89114d065e01e819e832b065c25f8194823f038406f8197005e18843e7406b81fa038406f817f032e065400e806b0906047a0cac21d04360b942b241858132186a0c0c475028d05960ef866b0869058660e881682bb2e5c3db40ad88ea1862054c4ab1f8d02761a98d20811f04a468e408b8c223d840b040818f8e0c1a013c15d004d01a609a8164804f02b4013806901be03840828b7d0bba089c0ca819303a21f2a034c0270efa009c12b8069058a0adc01382e716fe10947c487ab128501a6013818500d23d6c3af84931d6501a6013877d015202040138f8903022dfc17f82c7092e009c0c28b7d17c6022c0478eb309261aec213844d11ee16ec76a8c2500d23c941cc4081804e1df40548185004e049c7c4809d03023ebc17f8be303c2022c04784971d661aec1be808100d23c943cb40818442073436c81d50f16133c62d8c6103ee08fc040425789862df2113c2870f1d07865f1877d17b63aca0b6c4d30afe2a7208dc473068903ce47b901d068d032639b8738804f009c0c28f89178a1f52046c341067e004c12b408986820cfc0098d1881031a7c0ea8d8b0f05009e0138faf011602240b38185058a042404080470d6636d4828808f011a05b40b18f890192174428982011aba175c3d340c98152009c7d7808b0112059c0c282c50212020402386b31b6a02340b180c904021cdc0e584b1207d03260548faf02c6022c0138185058a059c83d80890102042402386b3015a069c11f8737103e1f1a041c91b0045020613b80279f5e023c046808b0112059c0c28027021240ac2138203008e1acc75a8ee10402072c27884ef1241009e056902b1f5e0afc082808d011205b40b3816301523e24213822706fa411401381a50a92020420b8f0908320fac23b80831e961e5401186d902522e0c1378918810711dc04186f4810302a47d7816302ce05b4044808d057e109c113808f06fa009c82281a50a9203cc06c81f7034e0de422483ab020a0adc04080cf05c21b9423b85f305f603242f290930426046c30981e109e6193c1998f8907ee044425c822f09f227f44ee89ad062228b225cc80913d10fde669860d0eba2fb470f4027820a))) (q (ReplayFast.packedGroup 6 0x11bc1e589cb002a0e0c24d8157013e3f0c0158561014a156c29c8537024216cc57541558116027c33384250b32403c133414ba01e097c45f408b813e3f0c015818308de199c811842507960f0419886110cfa0d1c21080150bca02240459051133a186418081bd05c5042e00983a2817f02843b740a587962da204fc46f0cce136c30885e509be0cbc255818307e2027c07180bf0182061c05181db04a607e4186409f9f86136c26f846f0cce3eac30c83f107a60e0c1e08a0b05ce1d140aa899d18b210841d2840503fa1be420f81b304a60adc7e18425051604440858805013e234c46c88cb0cba052c233409f814a027c14089ef13ba13ac4e4441f89be080c18643d388de199c26d86110c320fc42f281830602055426f87df214a0f4c4e143f188de136c30c86670c2217940c1830109be09121e9c421013109563c384db07a6411410786670c0a052406d8255047e07f418643d3a0a2092a186cb5d0ed6267216ec30d05b909ce186827287330c341cc4217861a085a1dbc30d0899046e186811a823f0c3408f43af861a1e22034c30d00d10aa618682a8812f0c3404b4137861a04da06ec30d01b90e9618683f0824b0c34092438b861a143a1b0c30d0de909ae186826a86bf0c34397435b861a1e5a190c30d0f6108d61868234862b0c3438e4059861a0162002c30d00090bde1868472859b0c3418a42c9861a15da15ac30d09110a2e186848684f30c342424267861a0bda12cc30d087d0926186842e84870c3412c4101861a04020afc30d02bd036e18680da81470c3405141f18cda0f2c2328f9e829f09245a6814f1476116c51b411d804a3df42cc811d06e9076e1868273043d076615a88b1077a25da0ebc1d9058616c413c81d683b3403c186831507b6075e013894116a622fa0e7c1d50d7e008a0b0cf850485057600a80250165043e0fb81a7034a043a097c30d02fe1b22059c5df0c55001e22d8006814f009c1334001839a073c0d6835b064200fc0eb8001025e076c05381610aa6143483e86e70fda31dc0598c6d047e2e8450381ab1e82311c28985f505920a2c63740a7825e076c1ad84cb0002075c190803f035a073c0e6815d02c2154c286907d0de21bb43758c770d1a1d4c3a582cd093e144c2fd8f830fce311c053837918f104be00081d706420d6c0e7812f1902057401f81ad039a143437886950d1a07642898f8318a630fc06a847883b31434375874b0dda1d4c0d6844e825f073c0008c7f03ae0c841ad81cd02c214343738ebf01661c7c644823f1742281c0d581a9095617d400a90790bdd00060eb835b064200fc0d681cf039a07cc05081d9025e144c5038001047e37246d583610a1900060f981d9014200046a081ad02ba04a46e4856f0a1904be0f981d9039e0d6c19081d7014200046a081ad025e05746e481ef8bf215aa097c03f1b92143437386f101661a348368f3b1b5636fc11f8f4105920b541458dac800300fc0d681cd1f062e846e485130a1a1bc4375868d0e9641b40008f3b1b5636fc11f815d0d2204bc2aa87e706f237020ebc35b039e075c0f781f303b238340f881051a8107c619480d1081a1fac148851283af0d6c0e781f118fe075c706810518a6103420185130522338a0f8c35b039e07c40ed8e0d06be0414623435f881a100c289829118f50d6e0e781cd06b607cc0ec8f2d1b6d0d6e0e781cd06b6076c7968c7486b7073c0e68f2d198d0c866818c411a06076c61942cd8bf23af424f84a509f61622148c57301b1089e2a7902c842707dc11381ae837f0a440df821282eb354c1908d3702ea352c6aa844106b635441668d4f19de05b41bb8d4c86b70d6c6a78321088235542a8835e86b735542a98321088234dc6aa835b02ea0ddc6a5435f864234dc0ba8d4b1aaa0dec1adcd4d0ad233ba190c17520a2352a166c35b189105d63fb8c4882e73f8404c841f07a104ce0168086821f082c29940299f56060c013848d02ea0eac8118029077a290a014c17502e612e42128027021e0b34520865105ea0c5c0148a090bc204ca166c3bd02e9043e0ba84b9021e0ef40ba8a3911f604ce1d88a1a821f1b7c3aa86e10db61a6c36e83ab084a009c004810f0bb2115421883d302660d7c1d283b70ca20ef443a8a1b05ea0c841c58fed0e8216841664175804e0eac25188ed204623d40c1889f09720ebc66e835f1f321c8c371802711ea227c30e81748947009c47d83ae82eb009c0ba84251e4600a43d285e1075d084e10982110d89104e81c84ad2075000e095800287d3009c1e8430d8c9218ec186855d031f009c505412d804e4272047c573207501de20b907680e7009c45340618946332468e80a11a3a018470e812901a233240398e5b03e6104a039c0611c3a396c0e681f71b7233240d6805109ce128c06883e900e609340da86b71a3a023c26c407380ee37441f484a303ee36e40d681cd00c2034470e808f1a3a332401a8e5b09ce01440c6878b06b6392400086850d623fc414e80731c8a0c740338671016e02e43cc8de680e701cc28a837907263e1c10e87d280ef0fa466484a31cb607dc6dc84e700a206b40e680611c3a0814127875908a61ad42ab86bd031e39141bc8e57025a01dc68e43e99992028468e406180c2332468e80a1035a08fc03fc0271175018666481ad00c236e40fb83e90f15) (q (ReplayFast.packedGroup 6 0x11ec44283c507860dbc08288fd14a209fc4b982e9083a03dc186c04704050ba623e847b146e0ca42d78a5309f20d2483942c188fa11fc23d880d06d62912135c37904a908c6177869c837f2b8c2ba8eab033213747c181b1008e35741188ff5058206fc8104255817a0ed41ac83be83db0d2c05e411b8856046a05ec037004202f481e84db04d60f3c1da905106620efc1d0801706a607b41918077064e0ba41d9837b04aa0e42174c3ff025611f423d84610e5a1abc54e839084d70ddc1748021207a09ac57f8b13065a4144576426b86fa0c341d1832f064a414459a826b16550cbe60f826b17e10c9623e847b065a0fc45f286ad02561cac230430d8042136c8288331002e0c345f28b35065a307a186c02107fe0c3419785731e92105c192835315560cb4548432f97c20cb4609432597aa0cb45e0430d804229dc59883530ae63d2420b8b2685d32fac613832d20a22cea12ac35d065a0e8205ecbaf04aa2e6c5da80bd079200dc2a98a8506a602840f98b95072621f40028b4700a2139c112845316b209342964255817a3e3a104c1ad009d062e1ff83e0817b2ed401b848103162e6c1b385070de61d2405e418b86f20f2205ec5e7175d013e70a8ecd20b500de01080371566013c81e8ac880e315b405e83e6809f29b41ac8ae0806f2b845368035073e0d64564837720a22b4455b8ae706c606b427e4021804200dc55b804f14d900de8288036809f008401b804f15c22b9c1bb8ad106c61bfc35783d6806f00845648071006e008412a840715b501c601b8209031600e4038420980422b220c5c02114d901c612a84d500422b9c56d83331d2100de027802104aa0de45738ac915a2141c1b186ff0df61bcc357870d0dce1d2476c8ab3006e2fbc1ef8ab715ae0c94038403780422b9c12a840115ae031401b8ab7162a01c656281ad1d7900de0108255020a2b0401b8a6c809f0e7c010c255009e0e4401083b30bee0cbc1e482e9047601c41e7840b0256191c0c540718bee0cbc1e48071064e0824209832284130ed41a983be8043013c12a839100e20c9c01083a1061a0f2410483cf018a0cb41ae83f3082e0c8c1a683be865b12041d2430d86f60c341ae4021809e09541c88021041241441e4420980e20c9c23e847f08f60ca420683af08662a9451840218326013c12a839100e20c9c267848108fa0f3c0628325008e008411e85f918320d741bd843311d60fcc1d6841704120ea43cf83a71ff614ec7c689ba864b031458a430d89020d9c37f86af0d1a01c4193803d0476062c82d8405079d01c603883c9061a0d7422f837b07650c3603883c909020e94174d051074101c601f8e74809f095402784cf06ca01c401f8e75065a0c9437687291d220ba45f0837918150ba61b2807104aa013c267832508fe11ec1748379092628cc20b8bc1069a2a42174c03f099e0cb437687291d220c945f2800506f20ff2038c365009e095417483d306ee0df403880d120a20c32038c2e907a60df41bb8be500e2107a186cb2b17ca2bfc748830d0315107e1e982e906ca013c12a841f17c20f7c38587271d220df45f2441f86ee0f4e1748b9b06ca013c12a848107a62ea42fb8e910e521d344db8b59083e0d1425b836b143d107e513836b090211ec50c43d387a60ba61b28255009e133c240850706ce1bfc379868d0d5e1d2420f82e9164208ec2ce8a9d04fe147a174c36504aa013c24083670df61ca4748841f1752120423e82e908ca0f0450b42e9890211f423d8a19146e0f0c1e2846b147a23bc51f851b0bf2265c5c3823f1ebe0ba220fc37d09020d9c37d87291d221c341ef8c0b083e414459a441f89020d9c37f86af0d1a00f411d818b20b62c2c202c12706a10f4e1bc8b9a874b0d9c37f86af1dd90d961e98365092611ec11c846b14010d961d2836504aa101402743d3874a0d9412a804f07a610165d4803f1cea302c5d48385000a0ff65e4834d153d0f4e12a83d30846362a1e9c49317190e961b2804f20a20df42408b351dda1a94379836708090d9612a804f099e12042fb840707fa102c0388ba520a20ddc598836517c101c602782550bee1124267848100e20f4c828841f15da0ddc1d2441fa0a212041bb9039095a40ec593836517810f4e5ca8005070901c62fb84cf00e22a141a98bae80e30ddc03843a595fe0d9611d8c1880e341442408071165606b460c4071890208ec60c8beb06a62a42027c48108fa01c45da9051167e0ddc5f88c2700ce013c1b2426b80ce120423e8e0707a501c612a84d5083e2f542178c13082e00145f88325074a101c5898f4d183e42142598437020609aa002c41707260d04406807109320012217c25509aa100419283df17e21c341bc86ed082a307a20fc34d155510161bb8be487e308ec57843d388fa11ec70443af873e0d741e484d5074b103419243a388fa11ec5488523153d0cbe23e847b082a101c61443259c2a1bdc5a8430d8d5e1cb212ac255185d0b8e01981ad10010956615825516822abc1ac905117750956557825517760d64615425595d22abc192837705362fca0fcc9cf05da27aa0cfcce906a639c20abc02700560b9410684bf014505560028340824324444b6800712e1022e212808a814b134c7c9819e813f20a427984c08117022c81183c1014a055404f866704aa0eba052c08b0cce) (ReplayFast.packedGroup 6 0x3ec59b83c10726033424540fb81ce183c1c2860b01f60bec16a828d02720aa404d82ab04c600b445f41398c1e039c1c2813901f7183c305857505322b7407d413985f6403a04bc0e70c1e0e1430586050aea066409c80f71fea16c41ec838b0a8a153c04b88708273039c30783850aea182c3028199052e08740128781076d04c61cb83c30295039e2ba80e702620a62073c0e70263005c4e540e7828615d426d8199026217ac09c80e68263039c2ba829705aa136c0cc81308287039c2ba829705aa136c0cc854f0263026c1bb822c81cf183c2ba8297070604c417d84db05ae050c073852103ae2baa0a1c60f0aea0a5c26d860b0c0a06641ec8347061504c626d85750c1e182c3028199026205c415584bd013605bc2f58139028504c617d860b0c0a04c417b85b9201e13ca098c57509b6183c0cc84bd0262050e1b98382826306642ba860509b60b5409884bd06e6145c2f5813981160f42098c237097904a63eb82b2820305c40e340fb804a0dd43ed84ab023903de2f5836d0615039e2ba81990f022c2426d85ea80e33e24015854e8033093400c854480d301a40384005800a40ca06dc0050e81026e305860501b501be788838480d311d40bf80ad00d2009c03781b10b76175440181411516182c162811500563df476f839880df11d4073880302fe05040898069028e0b1454580ad004e00ac0c189b91efa01bc04d804d09b6052416289210e8e1dc204dc0e708ea02b40a3817f00d2200c1628f7d00de05040898027013602b480740e7815a403c05680df01c2080c07d8069058a3df4058802701371a9c04d40b182fe09cc0ca40ad82fe10d417f8475028e10647fb8fe9048e0e1406f80e101661db2034cc5d004e01a405688be80d3039c0bf847500d201c417f80e9016202cc089871a81cf11d40348071004e00ac3a280e704ba097c0dd816701220622073c07100d211d40738f41070a378c10140e782fe11d4013802b022e20ac17e821501ce050c5a5858681cf17943bf40d18cc609a2034c0ad00d20bfc05ec02713c501a60348180815b1994157855c80d302b409c84750e8a317401380df01c201a4172809b904e22fa03ac0e1025d01c620c8027128213bc39d404f8326137416e81bf1f0606c40b38047020a0ac40278ecb01c60094123820102c6094c0e582d11e96187a027c027032604147c181b1008e037c04982470896080201bc3bb0e01008601388bc801719a42c88f8900560fda004c1ad01cd0016004825506f2008401b80bd08fa11ec027800b00e204ac23087250e521c24376818b0a1a002412a8bd5000a304a038c07101a202f2005c07103da2c3c01b80bd007e120423e847f08f604ac23087250e5a1ca433986950dda2d4424e800b0675013e54f80bd06b2306a010c0bd009e10242018c0b00422f240f68c1a809f01c405e8b0b07f62c1c07b80218012001412a4009809e0954249807104aa02f401b8021090211f423d8009013628ac498810106560f1447e80750262053485184770be605440948aff18322c4a0a8c481172230645c4414d809e04c604d847d08f602f40048931090228ac12a803707260de4098812b07f904c604d847d08f602f412a8071090228ac1c98afb06962c3a080c47d08f6026c51b40f795f607b4587409b813611ac010847f08f6165c21189ec8137026c2408255078611ec4ed40d1961e0d64538409b804e0954027836b07a1013e05e83290709002604d82550786049c05e832908fa11fc23d800906f211b423a8a4514a2295451b80d10806013c613829f0696105c5ea404f806e02f401f851b009e2fac5f081ed098903460388037017a00fc57f8b130a36013a004c0bd06520e1423e825501360f1423d836b11fa0f0c52882c107260e5c1ca8071028e0b9c1f68127006e02f401f80210b060024317862d0c52054431183150226045c50880d114a613e42e387610ece1b4c3ab82d30ab209c438985090e0503462d785d10592107204dc09b08fa11ec2408a2b00e209541bc8a8a813711f423d8481145602f4194846d070901c601080710ae63d341358101013602f4194846b070901c604d80bd06520e14080809b153203dc12a8037017a00fc240847b08d611b4068892b0f86249c49b83c3126a082405e832b0042040404d8a9915c60c645f08bf116ea01c42b685190e1e1a8427a8bea81a30404235844901ee026c0688255006e00842c18629090205440a6862308f607c409886970d361b4c3bb85ff145e284c1e282d3120a081403a899f08d609141238d5d08222c520f8c0f708f6274407b810108f611ac1778a00820308e407bc48108fa11fc07b810108422882080c021020215cc2108f4c8203026c07b80d108ca2a640c190090842040207bc3c104a9026e12a809b078203da080c0210b0618a42408151029a188c23f8a15124a28a41188a0e81ef026c240847d08fe009c21088e5144207c41408a248137095407b802707a2026c23e847b090228ac16080bd06520084080826b8846165a080c87d0cca178c17b835b19163b2c01681190201026e04d80f704aa02f41948105004e00b41e8409b8582108c01080f708f6120423e8a2b06e2095401380fd02060f4438b8921087210ec1af8059013608a4332859681ef008407b836b1ead03de1b58255072609ac16080bd08fa)))) (q (q (ReplayFast.packedGroup 6 0x4144212837d005601241bd807c80930df4828802b0846022404e857c80571094013802b017619a42d680d716d201240ca85371396136c13a8013201a04bc151409d86fa108c044809d1a420d4c61e409d884a0df4828842301120dec66f823b013901f66938e871cf201f46cf41d186f63b0402b84c3095240e2040c23f0101072e17c8b6e815306940d381b90151070e013850a80fb08ec03e41bb8b1a05d20cfc50717563cea04ec34f013a01f42b18e7882cb1a2c004415f8fc60c1a0abc0310d65051620681ee827f141c2f34137898e00cc0d68612815f11dc1bc80ae826b00744014133805e09cc12d412f901607fa007c00f1a71033605c80cc823f040c0af40fd8bfa026a073c01d1e9d038600e83508077105c01d40df804e0ee2065c0cb0ffa3252065c34d06b237a2063c3591bd5030e26e859a8163154c0d6898681533f5410680e68147134c0e9403b867e0d04259803a8133030c00e80e280eb084c00985c080bb314c0508cf680b3007433d404989d2035a00ec07500920914024807501be03840bf801d08e2055a00ec05d00b2012403a801d027e417200ec01d023d016602c8a5a80bb01242b880748093016403a804901be03840bf81af0956017407e809880bb01d40708049035e12b42558f2d00b2037c02e80a3026a04540658247043e18ac7f082f30709028e0bf814501be012479680e1020a01d402e823f04b6009c099405d80ea041403480e1009206bc25684ab09523e0c0138f2d00b2037c0bf802b11fe15ec051812f026a0454065805d048e087c0e181650c9607e43fa4099827a04dc12382e503b50166082805900ea0be408b80df01c205fc17286890eb609842f480c680b301d417c824700ea0be408b804902fe009c01582110b0e0164043802d1e5a092a03ac14b00930414024406b833e3a5a024c06b0092009c034833880d7012403a802700d223741408a631409012606f80e101fa012403581d70166098c0ff80a9016101ae0138a0b009201d42f9806b01be05fc013802b0cd209e46da8099095212c430f85aa813319a404c88190ca5026633486530cd20b3481e8267005a17c408c82488093026403a842301fa17cc035817f09d22b8c30f903d1b6a06ec0c7853b005a092409a8048837735ec0e5409980ea108c07e81d109d240f40dd818f0132072a0ddc1bb061e006a0e8c5f300ea01ac0e880df01c202cc816818e83db0bb44e941d984da269a049c027067101d6034859701c205fc0d682030402414407e8075003607540bd8093056a0d52049c02720a2037c070802b01260154225858700da0e1458a824680eb037c070802700560174278809300e9075e013802b0fe5072e013802b01d6120a0d0c23d0341070e00981c2837f00fc0df414d857e0532091c2e70245071e32183f48327064c1cc41bf845607d20ddcfd30059040618180690601012619f80228063041418681bf0026009c0768031055a0ac431a863d02023dfc4ce4031804e0c344ce81bb008e1f24024802d01c20c340df81bb008e004c01881c7039314f441387e2837f06fc023879c837f06fc0e2c027133907061cd801a837f011c0dd824b05ce01240098105005a1de40e486d703c6157c35c896107560e6c66741bb820a0c340a540dd8c7a1ebc06e82b0836309140a5419589b615d4038418b999e263a0bdc265130104e62e8860920a904368058446820f136c57540c5818a15cc09c40bb884a239a022c0450f35003e0218041054900160bd8987000a2814034891f004e23640bc8195139206c40d9800f202e02ec36686cb0a8e3d7c36a86dd08d208144e98b83021a24e418b400f837a103c0ca89c9130e16f40c58f5f041e0aec0888005140a198c0078fd3020e186c1bc8268831706544e489dd0576062a0d8cfe10177009c46c89dd010a05e441083b10176062e0c58110832b261c2de81b90c4e06520ccc1b90c4e16040cac791034e07ea0c5c02711b22d4c4e4842513fa2d240bdc42313dd0016002842513f900162f98b531392009c46c8005123e108c4f781ad13c62d240c5820b1ebe2772002c5bf0bba01a4502806b13a60bb42ed8b53139209340c189fd0cc2009c46c817b032a1cd439887330e2a1d540cc84af0bfe3aa44f48585004e2364410881d084627bc2d48b490a620cdc00285050a6a129a0ccc18313fa115c4f44195830612444fe418b940a20744e9882105110626125814a83031aac31c40cb81963ca201dc01f1e9100d601d8035186d05be22282bd02dd049609281c882df22d415c88e0802300445b340cd807604ac0664151804e00aa0a6c027005612a425881c08297009c0d68a488293071400041438e0a19144584139808e357403480e28263110c290861f092902fe0d680be8253009c0ec40fb8aca0f4207bcb010ab9039e31386c4819b170c342905a812f282c10589e2809b009c2ba804d05f6033414c404d8aea183c0738385026203ec30586050332013426e8fc7140e03dc10c860109320f42026c097002e1d0c30780e7070a04c407d857505ae182c30280ed0272056c1cb9037028604a4082804c82870aac114413986be0132098c0e7137d03ee0138575052e033600b809781ce15d43078385070e025c25580cd209a0a5c10e82fb05aa00940988374819b025c2c880e70c1e0e1c1c2857505ae) (q (ReplayFast.packedGroup 6 0x328c08c816a815704a4072814b017a157c1e1900f104e0c1c080811702fe007417383ab058a150c15f81ad028219d42cb837d03aa00ec055807e8253052c07280bd201e209c16281ad02f50396072900f205a02f2072c111017a06b40a581970c8219347bf864f0abe0eac2a1890302520074073820101ca06cc0ac82e70316169480886cb0ec205ec2e44129817a06b40a581970c82193448182f1060e000c6f884c70402000c2af854b0296080c00f8de306b2007c0d68793079a06243ff8e1300661a62090c281023500de01b82ca818303042af812902ae052c053820b040a1eb2060c157075604840a580c1014d04860a580a702ae082c76a80f50222077c2a487e3060a1654796831f037605a415b812082d31b44050801e82af05a4053814b02f23da4777809502ae091403a84c282f306c479680a71ebe1d1c0a14169814e02440a5820d1ed207120a4c1050f29030610580c081ab0a0406a40c19236052c18280c082870fa454740f5810a0712060c0c103cd021607a808503bd03d60a182c30cd2157435c8a6302861c5c3b987a301ea030c0f141438d72298c0a44085810a109413686b90cd2052c53183db0aba050c4aa85370a761e8c034835705f6252415b81691ccd0216212817904da195c211866914c615742af8143129a269c293853b0756115c4a480851e41079e12589631e5a08fc5c980028183007c0f98002813f25644b08967078e2572017c01d0d6600bc0608916808b3d5404f400f808a1ecc00741db878e047a0a8c151044d03f60a880fc804f009c69140a982a202a2057c151015d04ce0a8813283af05443e840fb804e03ea04bc027012d04c60a881308287009c0a1409f82a2027a0e9c151085907460a884c08387009c18841a382a20b720cfc1510cf9065e0138810832b009c2254173804e31620b7c1510fb903be01380ee82db009c84d413f82a217aa09cc02711a1047e01388cc8237009c46e410d804e232a071c02711a5038601388d6805f054401740d5804e22ba05fc027118102c601388c28133009c455408f804e233a043c02711b101de013889c809f009c4834043804e235201ac1a31829007e65c80030aa606b4263801f195630dc058837d06ee32d465785071dd21d243a786f30d162a2465980e102ea30c401a905a803f30dc65c801f0a1a1b9c379832900460434278800318e6139c61b8cb9003e14343748677009e132c0008500803f007c021801f011e317c20680871975013e00f8105009e32d461b801f1972143437687290dce1c242df808f18be0adc0588027075605d40a38c31017e227c65d84dd0b2e0a442cc85f31966159c23182d907c5013e61b8cb90a1a1bac3a5800301620de409f8cae803f06b4058805900ee124c00f811b0131007e0478c5f0652013c0ba840d080632ec65984dd003d013e0478c5f008e3ad40718cb3023e10040278cba80ef016464b808f18be32d403b8cbb01aa10241fd8175018a32ca06acc9700b201dc65d808f18be035402381038206013c12140d5986e000c2658b510de21a540d6803f02ea30c406a822280ef32d40478c5f0006132c61b85c5080e105437687530b16323403b8c311239046e08d8379195d046e61b806702da32e204cc00309962d4461b4077808e026200fc139004601dc20b801f023505b628386e70dd61bcc3a58369169e10a457a410d986e02c41c4839302e5023e0d6819b02da0ca461b80030162043435686af0dde2a8c011808f196a0de42498cb902de32ba047cc37082a1a8c2048cbb011e05d20c9c40916c1023e0478cb282e70d9c65740b18f5202c48288c5e816326bc2af8003016232e20b6c00303ce317a086c4cd15e2065c61b40cd93722482065c0cb1bca37841a98c8e817f160c2fb8619125d021e20182911965010e08281748007000c7168e311a22010c70d8193196e124c1bc8e2300ce06b40b7868d0011000e0438175000604146f740879c6234440218e1b08121434378868d017e32da021cd111c62064c0138cb706fa38b402181470f82021c71986190bee02844504087800637bc688819306fa38b41bb8e23008605d404380d71c51021e1ff80cd0442378c086404383260ddc711837d1c5a344465b80331c6206b4050829b02e63632001c16d1c3638c40438175008634440ca8e2d08121b1c3788695000506560d6816d1c3634440c983791c46124c718816f0d1a34440c983791c46019c0048cb682df134437f8751038505b6718819306fa38b40c982b71a220ddc71190511b1a07ac0b640f180ce02e45018a88810f0adc04380f11c6232dc6888033032608040d680a102de38b40b98e2306ee062643e802282e734442838f3b033e1a347148751018a1d94719416f9a22064c0b7837d1c3505be65b819306520de471182e307121fe2078c8b9010f062415b81e907ba008c0138d11196e064c05081df0296091c02382b7010e082c20d820d063e03c4757817302dd064e0c9810d0abe092c4c88986832741443d4412f9f122832085c6fd162d041e1ce8f7d032501d60fb807481af174c08340bb88da0272051c66707823e7a04ec01d1515022664f807da0ce0d643f44057a0a2080a024c4d7014500ae0158785058a0712015c37d084600ac02484c303a213a44e5837b0215012681c903d09520dec27480568057) (ReplayFast.packedGroup 6 0x299c001800d001208042788cff20a21b62001c009040213c42af81b3079600ec2a58009000611241bc837d035a008466d8cc700ce13442bf803f030a1d2409386f31bea10a401a8476804306b4004854b003600ec0e6803301420144010806705c63cec34c86850d0e1a3426784d10de61b0c3a88e3d1bea0a0c24f838d071e0c3c5dc86c104a100866108e6280070024101800319ce414403e40038012080c00190510035000e0048203079604d401e8035035a00ec2a5800300920284028807b047e2454010845b017d0146019803b0a9607340df906d1c7a1a1c02986828093331c01f8295047e01ec28486790fda064c67683fb18a603146714003861e000a01ec00900ad00ee00680091b4a157c10083c309e241443c540398496007a006c0090336080a004c03903362d7c006854b039a00e401d803d0ad23a54033800900a2012481e8d7502560672028c54b039a00e401d803d0ad2031c2e5403d807200ec01e800d001207342a580510abe0ddc73e8e8109762a7474186a90e96127c2f98b6a80a3066c5af403b8012014401d8d2480a300e46208d33033607342a5850716be29ea01cc0090072414467f4039807231a4828800880770ddc2af40398012414400680090a9636946d1855f07860ddc6ce80670a0e00ec01c86551b4e17dc28e81650e9d00ee02980511b3213c46bf4039801240f469d800d061236942af83771b3a141c18e854b1b4600cc00f8221030a128407880d71b4100363c28009839a152c00680391cb6346c721831d00ce141c1fc8d9303ee331c1ed8db7006602840d6801f001206340288699044a1a14346849d0a7e373c35886710ea206d40db823f016a127c126829d000617cc0e19091100e05b201cc00d07020f0c00f803900ba018c082822f00761e5420681d480c72dac2e98c1480bb08842a5805d1a6634940ee8c4080bb07dc0e6854b007e01747408dc900f233aa02ec03f044241f42f686c70fda17cc3758dd716d61d2c11f8e831d76000a01cc01f0496152c0068385039a07f4534878b0db231841fc810517b6141c05e834d1cc50036533801f001a429411080650a96157c1bc83db00ba018c6208d2f0db200e443e81fd047e000c3da85fb01a2173c2f6406380ba08842a5803f00c608fc00187b5019202842db80d11d2e02140828d7081a304142e985950245032667385fb0bda10240828c5280c707340fe8a6918c20224297840902910176110854b039a331c68d8e55014216dc001823f1366364c62d812b020a357a006c01f044201942a5855f06f2073412281f7001a36dc66380c91a3500360068d2f1bb6339c05081be801b00346828c410db2142401c8b6107f600ec695400d807e0174644807b014203442f687ef0a1a26242fb86e7001a018c6ef870907ca0a446ec40d187f600ec6ec405d807e14240df8193020a0172032c01f1a6601942af837907b61e2c675887d014207f411f80030f6a05b4082814680cb34cc0e6854b048a37740fb806519d6372400480a1049e1a1c361828281931fc46e740c7814233aa05eccc718d233b40f08c5280eb21f400d407189e2006a037c53d0fc6082c7d18eef048e130c03a83db010100ae07a800b00560b14068402b80de12d4022860706c208d42d78201031e3f4c07d802b151d01be00582c509d1011607a82c50192002e005801984ee03d2005d051003216442c785d300de01140d78eb70016130c2c9818e80df011403481028033164402281af001601c42c785cd013603f400c85d3202601ba022c5cd008a026c07a81a5201d012e7ad8442808b01c402586630c2e00542c881d100160e1c1c285d70726011407a81bd031d01c6015858f0b2202f4038813f084a138c0a140bd8c060b3205cc17f03061d7a05bc78d01c1027e319809e814711bc051401d803a328a002c2c5000902ae08e8596813f18fc06e409d8cd2125a042c23d028901ae00e81d280c30714008c06101560be40358183035a021423a85970a960074093855f07860df42648427013a1e2c3ca81d50db20b8430680cb002202dc03d8313047e318204ec0610abe0f0c0c183ab01560b9c15b84f1000202740fe823f0e8e046204ec55f07561efa030c061010b0b14042406180d611d42cb80610abe0df40e780ee81270df4011406180c201ac0c18427082e1e140bf801d1ef601ac23a8597003a060c088812f013e13fc117406180d611d42cb801d0a9605fc09382bf14d2007c1108dc50abe40c48028f7b0496091c1be83c30a4a0a4c10f803b0a06024c03089a9137a02dc05c80c6812705d43d0809304ad0186264860d01a61a3c768874b0dda147c1e6806103f23b6410340938bf2024a035c06b003a051a035c01d02fe02f417f814105be044c08a80e5058a157c0358f69048a07dc0d281d70b2e414404e4119999e26ac13680e0813b00740bf8141022a02741c283930eea105c30a811783b204e2035c0bd01ca0b1417f8597030602f4072823f058a027417f82e703fa157c1d582b714d20fbc3ae806b0203362c07740e5803a02f404e82df05fe0b9c15b8183014e157c7b483ab047e1efc1f781e4817b040400e817f0d25007e0728105035a03940a582c5017a403c413811705e202ac00f807f01422dac0bd8d14822f05fc05580e5029602f48078827058a150c15b81ad1ef6))) (q (ReplayFast.packedGroup 6 0x36c0138f0d0176010a013c59f056e0a141508fd10219009600c800f0162001c056811b003600e400a800b048e082c08f82ed1b9a0adc02c4007800e009400a401b8072115c0038015003600961408076803700540348120800f001c00cc24d0011001e00a800b024e06b400d8025001e01fc0068007060a00641028246800f001c0888b53021a06b403f8fcf011e108c01c8177002a002c22c848f0e6a1c542d380e2804b001c01581108037005414080b0800f003400382b7003600e400a800b001e0434004830f03723f541568205008e0a14167811e801f0a0400a4007802a06b467e803902ee00540058459091e1cf4371800721320a040074007802a002c01c800701dd006e01c85bf02ee00540058459091e1cf437187350ec60dfc32d8281003e0404007c00f05d6047a00ac03b035a012c0028009001a006c00a801300d206b4025800f0062333c01c400f85f6003a00ac1ad00960054173800f009d00560068009000a06b40258039002a373400dc2b70332012200ac457006d00160d680f5000a0022007c047048d002e01f8659077a00ec000811b0016038c00184f911f6010c01485a30b7e362c22883d5043640a2005c42100750006237800b0002408c0458241048e0d141c2400b8002011481186670c32185c7aa8fcb1036074426d81970782351c12f80910bad0006000800b0cce17cc2128421020a3f4c051808b035a00340e682bf03ee003c63080890f161e5401780a503aa142410b803500f5000621286670016000430884b70146022c1c284f7087a01b41454001a0460f04333800b0842061c08290230116181412c8583056e0eac00080150136085c2cf86010222014432c85c90ed21c64383801b0a52054c06a401b80a20a0404c40159036013407f8643007a04ec0fe80eb01b213741c280ab0af204cc0d280268017408c333800b084a1084045801b0782005430282590402070200ad02300160f040458667084218443a284b7070a13dc21e8345002a0094036835f04c6010408b401b855a1dec0268f60801700cc005808b00ae06f4004400b8116002c2108fd30035002e005805500920a04096403380aa199c0c1805b0c0a05c41908e371d9600ca02dc0550cce18442f284b71d5e022c0e090230cce060c7bb849902490156076805480af199c0c1819f09c21f9202ac055056201343338611013e00ca02ac00d1ec2015426e820280ab3d842d885b50b310106308852b0c2900be2fb80410302129405240278c16183c13385730f020e5401785410261000e001802680a7000c4f440518006258a027c00303d9012e00189868093000c02d400580060012023c003012d00fe00185dc807b000c74c403b8006037a01cc003016d00de0018172806b000c288403180062e0a017c0031e2100b6001891e8047000c4e440218006277200ec003010d005e00189ee8027000c5024011800627da006c003038900260c78003801a0044009801d00060b1c1538009014e0f6c48183070102057a006c003014e3dfc004800d002618cc31b8665060e0c14010820b1f4601bc02a8091006200ba006c01d001a04f405c40138abe005c016837d00063cb401a800d0025006608d80e100ee0a3c08f40178006002400b8035047e3bbc05340178006052c00880030027072405340098072000c01e803f008e000c79680130f2a1b64011878b0012068401d8019014d00260ac8008802700fc00b8013006e157c1e18003011a13c41a180f901e612a42598299035601244fc80a6809300fc009855f078603da01fc03b006e157c1e180031f5600fc024808d09e213b407c809d000200240604049807e000c0d4803b1e5a029c00c806100b100fe001803d9efe029a01dc05f0cca157c1e180031e5a00747d584dd206a004c00a80170bae1ed41ad846b0346033201bc01d00060b1c01a839b0abe0f0c1258f2d00e200b201ac003029500ce0c381088043000c053401d800603d200cc9f90105000e001810500421c5c60b803500062d742af801f021e240c0fb81a50a7a02cc777823f0a4a058c0ad801d123602540b38fe100320f6c019803708ee0fac0aa8092806f00d4010800314c62d742af83ab003e043c481801903ee3bbc2928163047e00742cb891b056e00dc3ae4033819e02bc01983848007008429e801f02ba00d4074806b04020064481824d0abe000c2a583c309e21e2c36c84c7021601ec105823f010500d600f82030042240c00887e2804300ec01e80210ee619a439d8203034e05442b98035205a030c29d820109e200647d583db0abe0de409a8089038e012c0a7403d80421dcc334873b0406069c0a88567006a1ae48168537018614ec10084f1003206b47d580030a960e1418d878b0db2032c263803d032204dc0338ee90a0e1d243a7873f0de61a2c2728df5197a10a47d0812702dd00f63fd8359050d00ee162802080670a2c1bc8397043a4292010c021056e25d44138fab0abe0eac0198ccf00224104136816c8067152c0b04021804200641008a6912ea209c2af800306f202243c580750066165c0ea40338b8a17dc4e0804e80430064100820314d225d40018385020e006c83781d48033008482880188043157c1e18057003e3054008802120a207f2010c1f71d3e0914182819505b60a2a006c0110269002600880e68007) (q (ReplayFast.packedGroup 3 0x14088800b00a2001c0008013030600b417a800d029a108400b800f0006008419f83350002165c0298d8b08ba1eea007c007030600b4000801311f600441198052801b001c0008013030600b40888023067a014a005c27b0013002421280068013007c08880070002046c00480770272003400582bf067a0432005c111000e000403b801d023609f419e826f00e6043405880a90fc500260c18007800e003c09c4007802a06b467e8009000e072c00380690016044401c800f03b6046a005c0f5000e02b4007811b003202c400d8039002a002c0be848f0e661d5439886d30cbe009417382f91b9a047c25785db0a9a) (ReplayFast.packedGroup 0 0x90502))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23024 : (runProg 6 (evenMask 217) (s23024,get4 s23024 0) p23024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h36 h68 h70 h76 h88 h90 h96 h100 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s23024 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4356,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z5583 u26 26) u90 90),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2144,(R Z6644 u116 116),Z2144,Z2144⟩,⟨Z3201,Z7654,Z3201,Z3201⟩⟩,⟨⟨Z300,Z4684,Z300,Z300⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5988 u68 68),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6777 u68 68) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,(R (R Z7815 u116 116) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z603 76),Z4898,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6140,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2669,(R (R Z6915 u70 70) u118 118),Z2669,Z2669⟩,Z3680⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5333 u26 26) u90 90) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R Z6482 u116 116),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨Z2961,Z7193,Z2961,Z2961⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4411 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5823,Z1076,Z1076⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6696 u118 118),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3234 63),(R Z7702 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4767,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1345,(R Z6016 u68 68),Z1345,Z1345⟩,⟨(R u49 Z2513 49),(R Z6823 u68 68),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3465⟩,⟨⟨(R u79 Z659 79),(R (R Z5113 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6195,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2777 u38 38),(R Z7002 u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3739⟩,⟨⟨(R Z888 u26 26),(R (R Z5418 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2024,Z6544,Z2024,Z2024⟩,⟨(R u63 Z3023 63),(R Z7280 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4460,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1123 u70 70) u88 88),(R Z5850 u106 106),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2343,(R (R (R Z6728 u68 68) u70 70) u116 116),Z2343,Z2343⟩,⟨(R u127 Z3255 127),Z7740,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4798,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1429,(R Z6055 u70 70),Z1429,Z1429⟩,⟨(R u113 Z2538 113),(R Z6841 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3538⟩,⟨⟨(R Z719 u70 70),Z5205,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1813 u100 100),Z6231,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2847 127),(R Z7065 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3769⟩,⟨⟨Z952,Z5508,Z952,Z952⟩,⟨(R u102 Z2058 102),Z6571,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3073,(R Z7380 u116 116),Z3073,Z3073⟩,Z4172⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4632,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1180 u88 88),Z5903,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2370 u38 38),(R Z6754 u68 68),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7769,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4836,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1496,(R (R Z6091 u70 70) u116 116),Z1496,Z1496⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6870 u68 68),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3618⟩,⟨⟨(R u79 Z747 79),(R (R Z5231 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,Z6322,Z1885,Z1885⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7135 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3858⟩,⟨⟨Z980,(R (R Z5565 u26 26) u90 90),Z980,Z980⟩,⟨Z2105,Z6607,Z2105,Z2105⟩,⟨(R u127 Z3152 127),Z7588,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4258 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4368,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1048,(R Z5635 u106 106),Z1048,Z1048⟩,⟨Z2154,Z6651,Z2154,Z2154⟩,⟨Z3215,Z7677,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z328 79),Z4700,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R Z5994 u68 68),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6790 u68 68) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,(R Z7831 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z5057,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6148,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6971 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨(R u79 Z793 79),(R (R Z5338 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,Z6503,Z1977,Z1977⟩,⟨Z2986,Z7228,Z2986,Z2986⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4415 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1083,Z5827,Z1083,Z1083⟩,⟨Z2295,(R (R Z6704 u116 116) u118 118),Z2295,Z2295⟩,⟨(R u63 Z3239 63),(R Z7720 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z4771,(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨Z1371,(R (R Z6022 u68 68) u118 118),Z1371,Z1371⟩,⟨(R u113 Z2525 113),(R Z6828 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3491⟩,⟨⟨Z688,(R Z5173 u106 106),Z688,Z688⟩,⟨Z1712,Z6200,Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R Z7023 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3746⟩,⟨⟨(R Z911 u90 90),(R (R Z5425 u26 26) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2029,Z6555,Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R Z7292 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4488 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1127 u70 70) u118 118),Z5855,(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2348,(R Z6737 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3261 127),(R Z7752 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4810,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z6063 u70 70),Z1447,Z1447⟩,⟨(R u49 Z2543 49),(R (R Z6846 u68 68) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3561⟩,⟨⟨(R Z723 u70 70),Z5214,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u36 Z1819 36),Z6256,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2855,Z7117,Z2855,Z2855⟩,Z3810⟩,⟨⟨Z967,(R (R Z5518 u26 26) u90 90),Z967,Z967⟩,⟨Z2066,Z6587,Z2066,Z2066⟩,⟨(R Z3094 u44 44),(R (R Z7395 u116 116) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4640,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1188 24),Z5939,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2378,(R (R Z6761 u68 68) u116 116),Z2378,Z2378⟩,⟨(R u127 Z3295 127),Z7781,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4880,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u32 Z1502 32),(R Z6099 u70 70),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2632 113),(R Z6880 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3633⟩,⟨⟨(R u79 Z752 79),Z5288,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1896 u38 38),(R Z6340 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),Z7157,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩,⟨⟨Z984,(R (R (R Z5569 u26 26) u90 90) u106 106),Z984,Z984⟩,⟨Z2121,(R Z6618 u116 116),Z2121,Z2121⟩,⟨(R u127 Z3163 127),(R Z7602 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4288 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4396 u26 26) u90 90) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1057,Z5698,Z1057,Z1057⟩,⟨(R Z2210 u44 44),(R Z6664 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3224 u118 118),Z7688,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4716,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,(R Z5999 u68 68),Z1280,Z1280⟩,⟨(R Z2479 u44 44),(R Z6809 u68 68),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3417,(R Z7841 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z634 15),(R Z5066 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R u24 Z1620 24) 32),(R Z6160 u116 116),(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨(R u113 Z2739 113),(R (R Z6989 u70 70) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5349,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,(R Z6527 u118 118),Z2002,Z2002⟩,⟨Z3002,Z7248,Z3002,Z3002⟩,Z3998⟩⟩,⟨⟨⟨Z35,Z4422,Z35,Z35⟩,⟨(R u24 Z1089 24),(R Z5838 u106 106),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2319,(R (R Z6713 u68 68) u70 70),Z2319,Z2319⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7730 u116 116) u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4780,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1390,(R Z6028 u68 68),Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R Z6832 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3498⟩,⟨⟨Z694,Z5183,Z694,Z694⟩,⟨(R (R Z1762 u100 100) u106 106),Z6211,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u63 Z2824 63),(R Z7033 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3758⟩,⟨⟨(R Z915 u90 90),(R (R Z5430 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z2037 36),(R Z6560 u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3051 127),(R Z7350 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4502,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1155 u31 31),Z5863,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2354,(R Z6744 u68 68),Z2354,Z2354⟩,⟨(R u63 Z3265 63),(R Z7757 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z459,(R (R (R Z4819 u26 26) u90 90) u106 106),Z459,Z459⟩,⟨(R Z1470 u31 31),(R Z6071 u70 70),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2547 49),(R Z6852 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3579⟩,⟨⟨(R u15 Z734 15),Z5219,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1825 36),(R Z6282 u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2871,Z7124,Z2871,Z2871⟩,Z3817⟩,⟨⟨Z972,(R (R Z5528 u26 26) u90 90),Z972,Z972⟩,⟨(R Z2081 u100 100),(R Z6592 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u108 Z3109 108),(R Z7451 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4658 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1192 24),(R Z5959 u68 68),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u102 Z2389 102),(R Z6767 u68 68),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3317,Z7793,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),(R Z4886 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1514 32),Z6108,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2636 113),(R Z6891 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩,⟨⟨(R u79 Z757 79),(R Z5297 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1906 102),Z6412,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2943 113),(R Z7167 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3873⟩,⟨⟨(R u24 Z988 24),(R (R Z5575 u26 26) u90 90),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2130 u106 106),(R Z6623 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3175,(R Z7641 u118 118),Z3175,Z3175⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4406 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1071,(R Z5819 u106 106),Z1071,Z1071⟩,⟨(R u108 Z2218 108),(R Z6690 u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3228 u118 118),Z7693,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4728,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),(R Z6007 u68 68),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2498 108),(R Z6819 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3452,(R Z7851 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5088 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6172,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2755,(R Z6995 u70 70),Z2755,Z2755⟩,Z3722⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5401 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2009,Z6538,Z2009,Z2009⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7262 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4444 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1094,(R Z5844 u106 106),Z1094,Z1094⟩,⟨Z2338,(R (R Z6721 u68 68) u70 70),Z2338,Z2338⟩,⟨(R u127 Z3251 127),Z7735,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4784,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1399 32),(R Z6038 u70 70),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2534 113),(R (R Z6837 u68 68) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3517⟩,⟨⟨Z709,Z5193,Z709,Z709⟩,⟨Z1783,(R Z6222 u116 116),Z1783,Z1783⟩,⟨(R u127 Z2837 127),Z7043,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3762⟩,⟨⟨Z948,Z5497,Z948,Z948⟩,⟨(R u36 Z2047 36),Z6566,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z3062 127),(R Z7360 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4622 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,Z5867,Z1174,Z1174⟩,⟨Z2361,(R Z6748 u68 68),Z2361,Z2361⟩,⟨(R u63 Z3269 63),Z7765,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4823 u26 26) u90 90),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1480,(R Z6080 u70 70),Z1480,Z1480⟩,⟨(R u49 Z2551 49),(R Z6856 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3596⟩,⟨⟨(R u79 Z743 79),(R (R Z5223 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1834 36),Z6311,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2880,Z7128,Z2880,Z2880⟩,Z3830⟩,⟨⟨(R u24 Z976 24),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2090,Z6600,Z2090,Z2090⟩,⟨(R u63 Z3127 63),(R Z7476 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4240⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4676,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1198 24),(R Z5964 u68 68),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2401,(R Z6772 u68 68),Z2401,Z2401⟩,⟨Z3321,(R Z7800 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z557 79),Z4890,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1534,Z6132,Z1534,Z1534⟩,⟨(R u36 Z2664 36),(R Z6900 u70 70),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3665⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5313 u26 26) u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u102 Z1952 102),Z6436,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2953 113),(R Z7172 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3879⟩,⟨⟨(R (R Z1017 u68 68) u88 88),(R (R Z5579 u26 26) u90 90),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2135,Z6639,Z2135,Z2135⟩,⟨Z3195,Z7648,Z3195,Z3195⟩,(R (R Z4316 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4358,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R Z5584 u26 26) u90 90),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2145,(R Z6646 u118 118),Z2145,Z2145⟩,⟨Z3209,(R Z7657 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z308 15),Z4692,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1205 24),(R Z5990 u68 68),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6778 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3352,(R Z7816 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4899,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6143,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2700,(R (R Z6929 u70 70) u116 116),Z2700,Z2700⟩,Z3683⟩,⟨⟨(R u79 Z788 79),(R (R Z5335 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R Z6484 u116 116),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨Z2965,(R Z7199 u116 116),Z2965,Z2965⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4412 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1077 24),Z5824,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6700,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3235 63),(R Z7709 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z366,Z4768,Z366,Z366⟩,⟨(R Z1364 u31 31),(R (R Z6018 u68 68) u116 116),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2514 49),(R Z6825 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3467⟩,⟨⟨(R u79 Z660 79),(R (R Z5114 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6196,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2778 u38 38),(R (R Z7006 u70 70) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3741⟩,⟨⟨(R Z889 u26 26),(R (R Z5419 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2025,Z6546,Z2025,Z2025⟩,⟨(R u63 Z3024 63),(R Z7287 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4482,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5851 u106 106),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2344,(R (R (R Z6729 u68 68) u70 70) u118 118),Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R Z7745 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4799 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1430 76),(R Z6056 u70 70),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2540 113),(R Z6842 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3546⟩,⟨⟨Z720,Z5206,Z720,Z720⟩,⟨(R Z1814 u100 100),Z6232,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2849 127),Z7067,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩,⟨⟨Z960,(R (R (R Z5514 u26 26) u90 90) u106 106),Z960,Z960⟩,⟨(R u102 Z2059 102),Z6575,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3082,(R Z7385 u116 116),Z3082,Z3082⟩,Z4173⟩⟩,⟨⟨⟨Z194,Z4634,Z194,Z194⟩,⟨Z1181,Z5907,Z1181,Z1181⟩,⟨(R Z2374 u38 38),(R Z6755 u68 68),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3291 127),(R Z7773 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4876 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1497,(R (R Z6092 u70 70) u116 116),Z1497,Z1497⟩,⟨Z2594,(R (R Z6871 u68 68) u116 116),Z2594,Z2594⟩,Z3619⟩,⟨⟨(R u79 Z748 79),(R (R Z5232 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1892 u38 38),Z6323,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7136,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3860⟩,⟨⟨(R u24 Z981 24),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2107,Z6608,Z2107,Z2107⟩,⟨(R u127 Z3153 127),Z7591,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4372 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1051,Z5640,Z1051,Z1051⟩,⟨Z2155,Z6659,Z2155,Z2155⟩,⟨Z3216,(R Z7682 u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z331 79),Z4708,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R Z5995 u68 68),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2475 u44 44),(R (R Z6791 u68 68) u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3378,(R Z7832 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z618,Z5058,Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6155,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2712 49),(R Z6972 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3701⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5339 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1980,Z6507,Z1980,Z1980⟩,⟨(R Z2989 u26 26),(R Z7235 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4416 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,Z5828,Z1086,Z1086⟩,⟨Z2300,(R Z6707 u116 116),Z2300,Z2300⟩,⟨(R u63 Z3241 63),Z7722,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u70 70),Z4776,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨Z1382,(R (R Z6023 u68 68) u118 118),Z1382,Z1382⟩,⟨(R u113 Z2526 113),(R Z6829 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3493⟩,⟨⟨Z689,(R Z5174 u106 106),Z689,Z689⟩,⟨(R u36 Z1726 36),Z6203,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 Z2815 63),(R (R Z7024 u70 70) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3747⟩,⟨⟨(R Z912 u90 90),(R (R Z5427 u26 26) u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2030,Z6556,Z2030,Z2030⟩,⟨(R u127 Z3045 127),(R Z7304 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4492,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z5856,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2349,(R Z6738 u68 68),Z2349,Z2349⟩,⟨(R u127 Z3262 127),Z7753,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4813 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R Z6064 u70 70),Z1452,Z1452⟩,⟨(R u49 Z2544 49),(R Z6847 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3572⟩,⟨⟨(R u15 Z727 15),(R Z5215 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1821 36),Z6260,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2859,Z7118,Z2859,Z2859⟩,Z3813⟩,⟨⟨Z969,(R (R Z5519 u26 26) u90 90),Z969,Z969⟩,⟨(R u102 Z2070 102),Z6588,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z3096 u44 44),(R Z7396 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4648,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1189 24),(R (R Z5954 u68 68) u70 70),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u102 Z2382 102),(R (R Z6762 u68 68) u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3296 127),Z7783,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4881,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u32 Z1503 32),(R Z6100 u70 70),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2633 113),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3635⟩,⟨⟨(R u79 Z753 79),(R Z5293 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1899 102),(R Z6342 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2921 49),Z7159,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3864⟩,⟨⟨Z985,(R (R (R Z5571 u26 26) u90 90) u106 106),Z985,Z985⟩,⟨Z2122,(R Z6619 u116 116),Z2122,Z2122⟩,⟨(R u127 Z3164 127),(R Z7620 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4398 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1058,Z5704,Z1058,Z1058⟩,⟨(R Z2212 u44 44),(R Z6667 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3225 u118 118),Z7689,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4718,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),(R Z6000 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2491 108),(R Z6812 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3418,(R Z7842 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z645 79),Z5069,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z6163 u118 118),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u113 Z2743 113),(R (R Z6990 u70 70) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5350,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2004,Z6534,Z2004,Z2004⟩,⟨(R Z3012 u106 106),(R Z7254 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4438,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1090 24),(R Z5839 u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2326,(R (R Z6715 u68 68) u70 70),Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z7731 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),Z4781,(R (R (R Z405 u68 68) u70 70) u88 88),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,⟨Z1392,(R Z6031 u70 70),Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R Z6833 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3500⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨Z1765,Z6212,Z1765,Z1765⟩,⟨(R u63 Z2826 63),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3759⟩,⟨⟨Z917,Z5486,Z917,Z917⟩,⟨Z2038,(R Z6562 u118 118),Z2038,Z2038⟩,⟨(R u127 Z3056 127),Z7353,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4504,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z5864,Z1167,Z1167⟩,⟨Z2355,(R (R Z6745 u68 68) u116 116),Z2355,Z2355⟩,⟨(R u63 Z3266 63),Z7758,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4820 u26 26) u90 90),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1471 u31 31),(R Z6075 u70 70),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2548 49),(R (R Z6853 u68 68) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3589⟩,⟨⟨(R u15 Z735 15),Z5220,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1828 36),(R Z6286 u118 118),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u24 Z2872 24),(R Z7125 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3821⟩,⟨⟨Z973,(R (R Z5529 u26 26) u90 90),Z973,Z973⟩,⟨Z2083,(R Z6594 u118 118),Z2083,Z2083⟩,⟨(R u108 Z3113 108),(R Z7458 u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4228 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4660 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5960 u68 68),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2390,(R Z6768 u68 68),Z2390,Z2390⟩,⟨Z3318,(R (R Z7794 u116 116) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z551 79),(R Z4887 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1515 32),Z6112,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2645 u116 116),(R Z6895 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3642⟩,⟨⟨(R u15 Z760 15),Z5303,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1907 102),Z6416,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2946 113),Z7169,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3874⟩,⟨⟨(R u24 Z989 24),(R (R Z5576 u26 26) u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2131 u106 106),Z6627,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3177,Z7643,Z3177,Z3177⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4408 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,(R Z5820 u106 106),Z1072,Z1072⟩,⟨(R u108 Z2223 108),(R Z6691 u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3229 u118 118),(R Z7694 u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z349,Z4751,Z349,Z349⟩,⟨Z1287,(R Z6008 u68 68),Z1287,Z1287⟩,⟨Z2504,(R Z6820 u68 68),Z2504,Z2504⟩,⟨Z3456,(R (R Z7852 u116 116) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5103 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6176,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2768,(R (R Z6998 u70 70) u116 116),Z2768,Z2768⟩,Z3724⟩,⟨⟨Z864,Z5409,Z864,Z864⟩,⟨Z2010,Z6539,Z2010,Z2010⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7263 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4450,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R Z5846 u106 106),Z1095,Z1095⟩,⟨Z2339,(R (R Z6722 u68 68) u70 70),Z2339,Z2339⟩,⟨(R u127 Z3252 127),Z7737,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4785 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1401 32),(R Z6040 u70 70),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2535 113),(R Z6838 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3519⟩,⟨⟨Z710,(R (R Z5194 u26 26) u90 90),Z710,Z710⟩,⟨Z1791,(R Z6223 u116 116),Z1791,Z1791⟩,⟨(R u127 Z2840 127),(R Z7050 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3763⟩,⟨⟨Z949,Z5502,Z949,Z949⟩,⟨(R u36 Z2048 36),Z6567,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3063 127),Z7361,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4624 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),Z5869,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2364,(R Z6749 u68 68),Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R (R Z7766 u116 116) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4824 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1481,(R Z6087 u70 70),Z1481,Z1481⟩,⟨(R u113 Z2575 113),(R (R Z6860 u68 68) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3613⟩,⟨⟨(R u79 Z744 79),(R (R Z5227 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1837 36),Z6312,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2906 u116 116) u118 118),Z7131,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,Z3847⟩,⟨⟨(R u24 Z977 24),(R (R Z5562 u26 26) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2095,Z6602,Z2095,Z2095⟩,⟨(R u63 Z3128 63),(R Z7483 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4242⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4680,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5966 u68 68),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6773 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,Z7802,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z594 76),Z4891,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1535,Z6135,Z1535,Z1535⟩,⟨Z2665,(R Z6902 u70 70),Z2665,Z2665⟩,Z3666⟩,⟨⟨(R u15 Z767 15),Z5324,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1955 102),(R Z6439 u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2955 113),Z7176,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3880⟩,⟨⟨(R (R Z1018 u88 88) u116 116),(R (R Z5580 u26 26) u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2141,Z6640,Z2141,Z2141⟩,⟨Z3197,(R Z7649 u116 116),Z3197,Z3197⟩,Z4324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4360,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z5585 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2146,(R Z6647 u118 118),Z2146,Z2146⟩,⟨Z3210,Z7659,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z309 15),Z4694,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,(R Z5991 u68 68),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6783 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,(R Z7817 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4900,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6144,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2701 49),(R (R Z6943 u70 70) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3684⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5336 u26 26) u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6494,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨Z2971,(R Z7200 u118 118),Z2971,Z2971⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4413 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1079 24),Z5825,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z6702 u116 116) u118 118),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 Z3237 63),(R Z7715 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u24 Z367 24),Z4769,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R Z1366 u31 31),(R (R Z6019 u68 68) u116 116),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2518 49),(R (R Z6826 u68 68) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3488⟩,⟨⟨Z669,Z5166,Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6198,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2779 u38 38),(R (R Z7013 u70 70) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3742⟩,⟨⟨Z902,(R (R Z5423 u26 26) u90 90),Z902,Z902⟩,⟨Z2027,Z6547,Z2027,Z2027⟩,⟨(R u63 Z3025 63),(R (R Z7290 u116 116) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4484,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z5853,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2345,(R Z6731 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R Z7746 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4806 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1440 76),(R Z6059 u70 70),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2541,(R Z6844 u68 68),Z2541,Z2541⟩,Z3547⟩,⟨⟨(R Z721 u70 70),Z5207,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1815 u100 100),Z6244,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2850 127),Z7108,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3774⟩,⟨⟨Z965,(R (R Z5515 u26 26) u90 90),Z965,Z965⟩,⟨(R u102 Z2060 102),Z6576,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3086,Z7387,Z3086,Z3086⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4636,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5915,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u102 Z2376 102),(R Z6757 u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3292 127),(R Z7779 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z512,Z4877,Z512,Z512⟩,⟨Z1499,(R (R Z6094 u70 70) u118 118),Z1499,Z1499⟩,⟨(R u49 Z2597 49),(R Z6873 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3620⟩,⟨⟨(R u79 Z750 79),(R (R Z5233 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1893 u38 38),Z6336,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7142 u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,Z3861⟩,⟨⟨(R u24 Z982 24),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2108,Z6615,Z2108,Z2108⟩,⟨(R u127 Z3154 127),(R Z7594 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4376 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1052,Z5643,Z1052,Z1052⟩,⟨Z2156,Z6660,Z2156,Z2156⟩,⟨Z3219,(R (R Z7685 u116 116) u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z334 79),Z4710,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,(R Z5996 u68 68),Z1273,Z1273⟩,⟨(R Z2477 u44 44),(R Z6807 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3380,(R Z7837 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5059 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6156,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z6979 u70 70) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5345 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,(R Z6523 u116 116),Z1989,Z1989⟩,⟨(R Z2990 u26 26),(R Z7245 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R Z3994 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4418 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1087 24),Z5832,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2303,(R Z6708 u116 116),Z2303,Z2303⟩,⟨(R u63 Z3242 63),(R Z7727 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R Z4777 u106 106),(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,⟨Z1388,(R (R Z6024 u68 68) u118 118),Z1388,Z1388⟩,⟨(R u113 Z2527 113),(R Z6830 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3495⟩,⟨⟨Z690,(R Z5175 u106 106),Z690,Z690⟩,⟨(R Z1737 u38 38),Z6207,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2820 63),(R Z7026 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3749⟩,⟨⟨Z913,(R (R Z5428 u26 26) u90 90),Z913,Z913⟩,⟨(R u36 Z2035 36),(R Z6558 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z3049 127),(R Z7329 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4136 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4494,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1129,Z5857,Z1129,Z1129⟩,⟨Z2351,(R Z6739 u68 68),Z2351,Z2351⟩,⟨(R u127 Z3263 127),Z7755,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4814 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1453,(R Z6068 u70 70),Z1453,Z1453⟩,⟨(R u49 Z2545 49),(R Z6848 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3574⟩,⟨⟨(R u15 Z730 15),Z5216,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1822 36),Z6272,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u24 Z2863 24),Z7120,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3814⟩,⟨⟨Z970,(R (R Z5520 u26 26) u90 90),Z970,Z970⟩,⟨(R u102 Z2071 102),(R Z6590 u116 116),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u108 Z3100 108),Z7444,(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4652 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R Z5955 u68 68) u70 70),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u102 Z2383 102),(R Z6764 u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3298 127),(R Z7784 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4884 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u32 Z1504 32),Z6103,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2634 113),(R (R Z6882 u68 68) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3637⟩,⟨⟨(R u79 Z754 79),(R Z5294 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1900 102),(R Z6344 u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2932 49),(R Z7160 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩,⟨⟨Z986,(R (R Z5573 u26 26) u90 90),Z986,Z986⟩,⟨Z2125,(R Z6620 u116 116),Z2125,Z2125⟩,⟨(R u127 Z3165 127),Z7633,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4400 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1063,(R Z5817 u106 106),Z1063,Z1063⟩,⟨(R Z2214 u44 44),(R Z6668 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3226,Z7690,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z343 79),Z4720,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),(R Z6003 u68 68),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2492 108),(R (R Z6815 u68 68) u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3420,(R (R Z7849 u116 116) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5074 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z6164 u118 118),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u113 Z2745 113),(R Z6991 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5360,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2006,Z6535,Z2006,Z2006⟩,⟨(R Z3013 u90 90),(R Z7255 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4440,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1091 24),(R Z5840 u106 106),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2327,(R (R Z6719 u68 68) u70 70),Z2327,Z2327⟩,⟨(R u127 Z3249 127),Z7733,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z406,Z4782,Z406,Z406⟩,⟨Z1393,(R Z6032 u70 70),Z1393,Z1393⟩,⟨(R u113 Z2532 113),(R Z6835 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3501⟩,⟨⟨Z703,Z5187,Z703,Z703⟩,⟨(R u36 Z1770 36),Z6219,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2829,(R (R Z7035 u70 70) u116 116),Z2829,Z2829⟩,Z3760⟩,⟨⟨Z940,(R Z5490 u106 106),Z940,Z940⟩,⟨Z2039,(R Z6563 u118 118),Z2039,Z2039⟩,⟨(R u127 Z3057 127),Z7356,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4510,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,Z5865,Z1168,Z1168⟩,⟨Z2358,(R (R Z6746 u68 68) u118 118),Z2358,Z2358⟩,⟨(R u63 Z3267 63),(R Z7763 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4821 u26 26) u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1478,(R Z6076 u70 70),Z1478,Z1478⟩,⟨(R u49 Z2549 49),(R (R Z6854 u68 68) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3591⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5221,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u36 Z1830 36),Z6292,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u24 Z2875 24),(R Z7126 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3823⟩,⟨⟨Z974,(R (R Z5530 u26 26) u90 90),Z974,Z974⟩,⟨Z2084,(R Z6595 u118 118),Z2084,Z2084⟩,⟨(R u108 Z3116 108),(R Z7459 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4232⟩⟩,⟨⟨⟨Z261,(R Z4661 u106 106),Z261,Z261⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5962 u68 68),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u102 Z2394 102),(R Z6769 u68 68),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3319,(R Z7795 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z555 79),(R Z4888 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1516 32),Z6120,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u36 Z2653 36),(R Z6897 u70 70),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3656⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5304,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1923,Z6419,Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R (R Z7170 u116 116) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3875⟩,⟨⟨Z990,(R (R Z5577 u26 26) u90 90),Z990,Z990⟩,⟨(R Z2133 u106 106),Z6631,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3185,Z7645,Z3185,Z3185⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4409 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1074,(R Z5821 u106 106),Z1074,Z1074⟩,⟨Z2241,(R Z6692 u116 116),Z2241,Z2241⟩,⟨(R u63 Z3232 63),(R Z7695 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z353,(R (R Z4754 u26 26) u90 90),Z353,Z353⟩,⟨Z1341,(R Z6014 u68 68),Z1341,Z1341⟩,⟨(R u49 Z2509 49),(R Z6821 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3458⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6184,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2774 u38 38),(R (R Z6999 u70 70) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3733⟩,⟨⟨(R Z885 u26 26),Z5412,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2015,Z6540,Z2015,Z2015⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7269 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,(R Z5847 u106 106),Z1096,Z1096⟩,⟨Z2341,(R (R Z6724 u68 68) u70 70),Z2341,Z2341⟩,⟨(R u127 Z3253 127),(R Z7738 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4795,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1412 32),(R Z6042 u70 70),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2536 113),(R Z6839 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3521⟩,⟨⟨Z716,Z5195,Z716,Z716⟩,⟨Z1808,(R Z6224 u116 116),Z1808,Z1808⟩,⟨(R u127 Z2841 127),Z7058,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3764⟩,⟨⟨Z950,Z5503,Z950,Z950⟩,⟨(R u36 Z2049 36),Z6568,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3068,(R Z7367 u116 116),Z3068,Z3068⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4628,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),Z5870,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2367,(R Z6752 u68 68),Z2367,Z2367⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7767 u116 116),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z4825 u26 26) u90 90),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1494,(R Z6088 u70 70),Z1494,Z1494⟩,⟨(R u113 Z2576 113),(R (R Z6866 u68 68) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3614⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5228 u26 26) u90 90) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6314,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7133,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3848⟩,⟨⟨Z978,(R (R Z5563 u26 26) u90 90),Z978,Z978⟩,⟨Z2096,Z6603,Z2096,Z2096⟩,⟨(R u63 Z3140 63),(R (R Z7486 u116 116) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4244⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4681,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5968 u68 68),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6775 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,(R Z7812 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4894,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1536,Z6136,Z1536,Z1536⟩,⟨(R u36 Z2666 36),(R Z6906 u70 70),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3668⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5327 u26 26) u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u102 Z1961 102),(R Z6440 u116 116),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2956 113),Z7181,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3881⟩,⟨⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R Z5581 u26 26) u90 90),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2142,(R Z6642 u116 116),Z2142,Z2142⟩,⟨Z3198,(R Z7650 u118 118),Z3198,Z3198⟩,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4364,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,(R (R Z5586 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2153,(R Z6648 u118 118),Z2153,Z2153⟩,⟨Z3213,(R Z7670 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z320 15),Z4696,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1248,(R Z5992 u68 68),Z1248,Z1248⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6784 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3373,(R (R Z7830 u116 116) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4903,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6147,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2706 49),(R (R Z6944 u70 70) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5337 u26 26) u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z6495,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨Z2977,Z7227,Z2977,Z2977⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4414 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1080 24),Z5826,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R (R Z6703 u116 116) u118 118),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u63 Z3238 63),(R Z7716 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4770 u26 26) u90 90),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1369,(R (R Z6020 u68 68) u116 116),Z1369,Z1369⟩,⟨(R u49 Z2524 49),(R (R Z6827 u68 68) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3489⟩,⟨⟨Z671,Z5168,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6199,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,(R (R Z7019 u70 70) u116 116),Z2806,Z2806⟩,Z3745⟩,⟨⟨Z903,(R (R (R Z5424 u26 26) u90 90) u106 106),Z903,Z903⟩,⟨Z2028,Z6548,Z2028,Z2028⟩,⟨(R u63 Z3036 63),(R Z7291 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4486 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5854,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2347,(R Z6732 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R Z7751 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4809,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6062 u70 70),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2542 49),(R (R Z6845 u68 68) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3553⟩,⟨⟨(R Z722 u70 70),(R (R Z5208 u26 26) u90 90),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1817,Z6255,Z1817,Z1817⟩,⟨(R u127 Z2852 127),Z7112,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3794⟩,⟨⟨Z966,(R (R Z5516 u26 26) u90 90),Z966,Z966⟩,⟨Z2065,Z6580,Z2065,Z2065⟩,⟨(R Z3092 u44 44),(R Z7392 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4638,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5931,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2377,(R Z6760 u68 68),Z2377,Z2377⟩,⟨(R u127 Z3293 127),(R Z7780 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4879,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R (R Z6095 u70 70) u118 118),Z1500,Z1500⟩,⟨(R u49 Z2598 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3632⟩,⟨⟨(R u79 Z751 79),(R (R Z5234 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),(R Z6338 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,Z7151,Z2912,Z2912⟩,Z3862⟩,⟨⟨(R u24 Z983 24),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2109,Z6616,Z2109,Z2109⟩,⟨(R u127 Z3162 127),(R Z7595 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4286 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4392 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1053,Z5681,Z1053,Z1053⟩,⟨Z2189,(R Z6663 u116 116),Z2189,Z2189⟩,⟨Z3222,(R Z7686 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z335 79),Z4712,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,(R Z5998 u68 68),Z1274,Z1274⟩,⟨Z2478,(R Z6808 u68 68),Z2478,Z2478⟩,⟨Z3415,Z7839,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z622 15),Z5065,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z6159 u116 116),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2738 113),(R Z6982 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3704⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5348,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,(R Z6524 u116 116),Z1990,Z1990⟩,⟨Z2992,(R Z7246 u118 118),Z2992,Z2992⟩,(R (R Z3996 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4420 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1088 24),Z5834,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2318,(R Z6711 u118 118),Z2318,Z2318⟩,⟨(R u63 Z3244 63),Z7729,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4778,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1389,(R Z6027 u68 68),Z1389,Z1389⟩,⟨(R u113 Z2528 113),(R Z6831 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3496⟩,⟨⟨Z691,(R Z5177 u106 106),Z691,Z691⟩,⟨(R u102 Z1757 102),Z6208,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2823 63),(R (R Z7031 u70 70) u116 116),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3756⟩,⟨⟨(R Z914 u90 90),(R (R Z5429 u26 26) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u36 Z2036 36),(R Z6559 u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3050 127),(R Z7340 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4138⟩⟩,⟨⟨⟨Z88,Z4500,Z88,Z88⟩,⟨(R u24 Z1130 24),Z5859,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2352,(R Z6742 u68 68),Z2352,Z2352⟩,⟨Z3264,(R Z7756 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z455,(R (R Z4818 u26 26) u90 90),Z455,Z455⟩,⟨(R Z1468 u31 31),(R Z6070 u70 70),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2546 49),(R Z6849 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3575⟩,⟨⟨(R u15 Z731 15),Z5218,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1824 36),Z6280,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u24 Z2866 24),Z7121,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3816⟩,⟨⟨(R u24 Z971 24),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z2072 102),(R Z6591 u116 116),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u108 Z3107 108),(R Z7450 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4656 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z5956 u68 68) u70 70),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u102 Z2388 102),(R Z6766 u68 68),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3316 u96 96),(R Z7791 u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4885 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1510,Z6104,Z1510,Z1510⟩,⟨(R u113 Z2635 113),(R Z6890 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩,⟨⟨(R u79 Z755 79),(R Z5295 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1901 102),Z6410,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2940 113),Z7162,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3868⟩,⟨⟨(R u24 Z987 24),(R (R Z5574 u26 26) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2128,(R Z6622 u118 118),Z2128,Z2128⟩,⟨(R u127 Z3166 127),(R Z7640 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4404 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R Z5818 u106 106),Z1070,Z1070⟩,⟨(R u108 Z2217 108),Z6672,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3227 u118 118),Z7691,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4724,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),(R Z6004 u68 68),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2497 108),(R Z6818 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3451,(R Z7850 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z647 79),Z5087,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6168,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2750 u118 118),(R Z6992 u70 70),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3721⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5399 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2007,Z6536,Z2007,Z2007⟩,⟨(R (R Z3014 u90 90) u106 106),Z7258,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4442 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1092 24),(R Z5843 u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2328,(R (R Z6720 u68 68) u70 70),Z2328,Z2328⟩,⟨(R u127 Z3250 127),Z7734,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4783,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R Z6035 u70 70),Z1394,Z1394⟩,⟨(R u113 Z2533 113),(R (R Z6836 u68 68) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3505⟩,⟨⟨Z704,Z5189,Z704,Z704⟩,⟨(R u36 Z1773 36),Z6220,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u127 Z2834 127),Z7042,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3761⟩,⟨⟨Z941,(R Z5493 u106 106),Z941,Z941⟩,⟨Z2040,(R Z6564 u118 118),Z2040,Z2040⟩,⟨(R u127 Z3061 127),(R Z7359 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,Z5866,Z1171,Z1171⟩,⟨Z2360,(R Z6747 u68 68),Z2360,Z2360⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7764 u118 118),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4822 u26 26) u90 90),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1479,(R Z6079 u70 70),Z1479,Z1479⟩,⟨(R u49 Z2550 49),(R Z6855 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3595⟩,⟨⟨(R u79 Z742 79),(R (R Z5222 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1831 36),Z6310,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u24 Z2878 24),Z7127,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3829⟩,⟨⟨(R u24 Z975 24),(R (R Z5531 u26 26) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2089,(R Z6596 u118 118),Z2089,Z2089⟩,⟨(R Z3119 u116 116),(R Z7465 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4236⟩⟩,⟨⟨⟨Z268,(R Z4664 u106 106),Z268,Z268⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5963 u68 68),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2397 u106 106),(R Z6771 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3320,(R Z7796 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z556 79),Z4889,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,Z6130,Z1520,Z1520⟩,⟨(R u36 Z2661 36),(R (R Z6898 u70 70) u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3661⟩,⟨⟨(R u15 Z762 15),Z5307,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1951 102),Z6423,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2952 113),(R Z7171 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3878⟩,⟨⟨Z998,(R (R Z5578 u26 26) u90 90),Z998,Z998⟩,⟨(R Z2134 u106 106),Z6632,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3194,Z7646,Z3194,Z3194⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4410 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,(R Z5822 u106 106),Z1075,Z1075⟩,⟨(R u108 Z2274 108),(R Z6695 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3233 63),Z7696,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4761 u106 106),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1343,(R Z6015 u68 68),Z1343,Z1343⟩,⟨(R u49 Z2510 49),(R Z6822 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3460⟩,⟨⟨(R u79 Z658 79),(R (R Z5112 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6194,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2776 u38 38),(R Z7000 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3735⟩,⟨⟨Z887,Z5414,Z887,Z887⟩,⟨Z2016,Z6543,Z2016,Z2016⟩,⟨Z3018,(R Z7275 u116 116),Z3018,Z3018⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4456,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,(R Z5849 u106 106),Z1107,Z1107⟩,⟨Z2342,(R (R Z6727 u68 68) u70 70),Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R Z7739 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4796,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1428 76),(R Z6052 u70 70),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2537 113),(R Z6840 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3524⟩,⟨⟨(R Z718 u70 70),Z5204,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1812 u100 100),(R Z6227 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2846 127),Z7062,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩,⟨⟨Z951,Z5504,Z951,Z951⟩,⟨Z2050,Z6570,Z2050,Z2050⟩,⟨Z3071,(R Z7374 u116 116),Z3071,Z3071⟩,Z4170⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4630,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1179 u88 88),Z5883,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2369 u38 38),(R Z6753 u68 68),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3272 63),(R Z7768 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4831 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1495,(R (R Z6090 u70 70) u116 116),Z1495,Z1495⟩,⟨(R u113 Z2577 113),(R (R Z6867 u68 68) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3615⟩,⟨⟨(R u79 Z746 79),(R (R Z5229 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z6316,Z1871,Z1871⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7134 u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,Z3854⟩,⟨⟨Z979,(R (R Z5564 u26 26) u90 90),Z979,Z979⟩,⟨Z2104,Z6604,Z2104,Z2104⟩,⟨(R u127 Z3151 127),(R Z7487 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4254⟩⟩,⟨⟨⟨(R Z273 u38 38),Z4682,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1201 24),(R Z5982 u68 68),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6776 u68 68) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3327,Z7814,Z3327,Z3327⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4895,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1546,Z6139,Z1546,Z1546⟩,⟨(R u36 Z2667 36),(R (R Z6914 u70 70) u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3670⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5328 u26 26) u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6448,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u113 Z2958 113),(R Z7185 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3882⟩,⟨⟨(R (R Z1020 u68 68) u116 116),(R (R Z5582 u26 26) u90 90),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2143,(R Z6643 u116 116),Z2143,Z2143⟩,⟨Z3200,Z7651,Z3200,Z3200⟩,Z4348⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23024 ok23024)
