import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s25954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215269134360) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 8265006131814288850990) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998018190) (lf 1004421476508172344) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 972875381952888868) (lf 16309182643) (lf 16309182643))) (node (node (lf 756683911430455428) (lf 1080969474624847936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260750) (lf 9298140915524447191126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 1062972121699680338) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131228) (lf 9002902918560800620594) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161191059) (lf 8264925050528321617936) (lf 14161191059) (lf 14161191059)) (node (lf 3825541145) (lf 972854491702034444) (lf 3825541145) (lf 3825541145)) (node (lf 53332287299617) (lf 882782497342259212) (lf 53332287299617) (lf 53332287299617)) (lf 3490077)) (node (node (lf 10537361557) (lf 1080981565829988376) (lf 10537361557) (lf 10537361557)) (node (lf 14430101703) (lf 120959097602084) (lf 14430101703) (lf 14430101703)) (node (lf 1621353597059760168) (lf 7231952420594004721684) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3244381))) (node (node (node (lf 1597579) (lf 1080971123422527516) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 1080963973643927606) (lf 57728185999399) (lf 57728185999399)) (node (lf 63228026183699) (lf 107759119622212) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880279) (lf 972886377069330468) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624500363) (lf 123151745450019) (lf 13624500363) (lf 13624500363)) (node (lf 925761) (lf 105012487553032) (lf 925761) (lf 925761)) (node (lf 67626206978123) (lf 129757338239080) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023647) (lf 972885277557784644) (lf 2023647) (lf 2023647))) (node (node (lf 85771907383428) (lf 8855364976076177129488) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 1004393986301149204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 8707628891700623392780) (lf 942187) (lf 942187)) (lf 3440955)) (node (node (lf 1319063) (lf 927827290783072284) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 1004403883113906214) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 9002902902068126203924) (lf 1941613) (lf 1941613)) (lf 3342697))) (node (node (node (lf 13221568645) (lf 819750800632234030) (lf 13221568645) (lf 13221568645)) (node (lf 101166412513416) (lf 1080969471202066496) (lf 101166412513416) (lf 101166412513416)) (node (lf 48933972369429) (lf 108858631249990) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 129749620686884) (lf 2056315) (lf 2056315))) (node (node (lf 5301723143) (lf 1080987068958376032) (lf 5301723143) (lf 5301723143)) (node (lf 1089971177395601554) (lf 1004418174752014344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718605909) (lf 9002677715489687502856) (lf 68725718605909) (lf 68725718605909)) (lf 2105585)) (node (node (lf 48929945346069) (lf 927827290380009496) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564855) (lf 81370840555540) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 9003074034455920082956) (lf 1990819) (lf 1990819)) (lf 3211591)) (node (node (lf 6509830173) (lf 783718699776720936) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 882810541734133802) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 8707836061681529323540) (lf 16040943823) (lf 16040943823)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 1135002774548742190) (lf 11208351879) (lf 11208351879)) (node (lf 892971) (lf 8855419053356566134862) (lf 892971) (lf 892971)) (node (lf 64327135043605) (lf 1062972121162809418) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366109) (lf 9002956955159259398182) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 79724190736521) (lf 8264843985735028801552) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 122604942032908) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 828737105206640648) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3227913)) (node (node (lf 14698127515) (lf 105558753935384) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 107764957872164) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 7969741118750436147220) (lf 16443547845) (lf 16443547845)) (lf 3293521)) (node (node (lf 417827) (lf 8855364989270316662824) (lf 417827) (lf 417827)) (node (lf 129757137633420) (lf 1004410480989077554) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175186156) (lf 91266444738596) (lf 16175186156) (lf 16175186156)) (lf 878307490117713936)))) (node (node (node (node (lf 155659) (lf 123158389325848) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 8855364992568851546158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434513) (lf 1062972119954849848) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566549) (lf 101160438923300) (lf 8389566549) (lf 8389566549))) (node (node (lf 5033271307) (lf 113262784577614) (lf 5033271307) (lf 5033271307)) (node (lf 532527) (lf 9298167939321234718810) (lf 532527) (lf 532527)) (node (lf 48934106603545) (lf 118754235899992) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007711) (lf 972875383026942002) (lf 1007711) (lf 1007711))) (node (node (lf 14161240211) (lf 837748701165731856) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 105012756545548) (lf 12416639145) (lf 12416639145)) (node (lf 106390194929471084095471648) (lf 972854491231846412) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3440927)) (node (node (lf 10537312397) (lf 1080987063388209176) (lf 10537312397) (lf 10537312397)) (node (lf 14430036103) (lf 12818645028) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 8707691946493453205524) (lf 7315742795) (lf 7315742795)) (lf 3408225))) (node (node (node (lf 872488965) (lf 819747502097350696) (lf 872488965) (lf 872488965)) (node (lf 7046766629) (lf 9298140897932261146678) (lf 7046766629) (lf 7046766629)) (node (lf 133605361377491) (lf 1062972120760156228) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 6979977252) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321394720907) (lf 131954482479188) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583637521) (lf 1004400582565707784) (lf 7583637521) (lf 7583637521)) (node (lf 104576584825608357357961242) (lf 1099008059235991647) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1827007) (lf 8707809066472044118084) (lf 1827007) (lf 1827007))) (node (node (lf 85771907383428) (lf 1080943082922999824) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980123805) (lf 882810540257738772) (lf 16980123805) (lf 16980123805)) (node (lf 1925349) (lf 7305739392490930634764) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 1269911) (lf 981870486714220572) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 122606687223846) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484331) (lf 945837291111841812) (lf 16980484331) (lf 16980484331)) (lf 3178869))) (node (node (node (lf 1105927) (lf 864786796906020910) (lf 1105927) (lf 1105927)) (node (lf 3154468875) (lf 8265123235300205346880) (lf 3154468875) (lf 3154468875)) (node (lf 64327135158341) (lf 1098987173548294214) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255135803) (lf 7969795171841569341478) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745239183) (lf 783705503086870544) (lf 11745239183) (lf 11745239183)) (node (lf 7852204083) (lf 1004423672310235144) (lf 7852204083) (lf 7852204083)) (node (lf 53332555767837) (lf 828737101985251336) (lf 53332555767837) (lf 53332555767837)) (lf 17248952513)) (node (node (lf 84628054144109948558278664) (lf 783718697226534936) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953526433) (lf 1062972117538930708) (lf 12953526433) (lf 12953526433)) (node (lf 7315726437) (lf 882786895388770324) (lf 7315726437) (lf 7315726437)) (lf 3342663)) (node (node (lf 6509830161) (lf 7084369471799921393704) (lf 6509830161) (lf 6509830161)) (node (lf 15906611403) (lf 1004413778987139114) (lf 15906611403) (lf 15906611403)) (node (lf 16040714415) (lf 1062930883168501780) (lf 16040714415) (lf 16040714415)) (lf 3539327))) (node (node (node (lf 13356032135) (lf 1008913531129298998) (lf 13356032135) (lf 13356032135)) (node (lf 303117) (lf 981902372551442516) (lf 303117) (lf 303117)) (node (lf 65426781003847) (lf 122610042732624) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025499227553884) (lf 1098969576328986662) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 79724123619464) (lf 6715371526736136437776) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 1004396184787566604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 9002956938666584981512) (lf 778327) (lf 778327)) (lf 3244301)) (node (node (lf 14698111115) (lf 113255335444504) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 108858027065380) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 6789167512429386874900) (lf 7047274567) (lf 7047274567)) (lf 3277139)) (node (node (lf 335909) (lf 1080956277062533160) (lf 335909) (lf 335909)) (node (lf 44535523139599) (lf 1004418177570586674) (lf 44535523139599) (lf 44535523139599)) (node (lf 1990771) (lf 882798990016725028) (lf 1990771) (lf 1990771)) (lf 963877532305375248)))) (node (node (node (node (lf 1204357) (lf 878294296783290396) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 8855401021365870575662) (lf 2751782949) (lf 2751782949)) (node (lf 1513271052884099088) (lf 909834883244310596) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980549861) (lf 1062950674377408548) (lf 16980549861) (lf 16980549861))) (node (node (lf 5033385995) (lf 1008919579315667022) (lf 5033385995) (lf 5033385995)) (node (lf 7583686697) (lf 122606687084582) (lf 7583686697) (lf 7583686697)) (node (lf 15101272279) (lf 1099000919121363032) (lf 15101272279) (lf 15101272279)) (node (lf 2105583) (lf 8707746009480191049784) (lf 2105583) (lf 2105583))) (node (node (lf 46730922074131) (lf 8043645186436697161744) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104751532957909034) (lf 1062926485121916940) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9445746397716005191840) (lf 1098955282677268492) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326247)) (node (node (lf 8117288054694580748428) (lf 7084306414808068325404) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13356277897) (lf 129749620613156) (lf 13356277897) (lf 13356277897)) (node (lf 16040960235) (lf 7748515297854340235284) (lf 16040960235) (lf 16040960235)) (lf 3539297))) (node (node (node (lf 1409392645) (lf 107213658685480) (lf 1409392645) (lf 1409392645)) (node (lf 3825541129) (lf 981886979388637242) (lf 3825541129) (lf 3825541129)) (node (lf 1089990970954113218) (lf 909835982755938374) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17248985273) (lf 990907372917112868) (lf 17248985273) (lf 17248985273))) (node (node (lf 9731940485) (lf 1008923977362178134) (lf 9731940485) (lf 9731940485)) (node (lf 3959873587) (lf 891817738707189768) (lf 3959873587) (lf 3959873587)) (node (lf 8191345281055680184474) (lf 6272523563778688778248) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067521) (lf 1062957271447568452) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838675991) (lf 8855401004873196158992) (lf 5838675991) (lf 5838675991)) (node (lf 16912957596) (lf 1004411578487455764) (lf 16912957596) (lf 16912957596)) (node (lf 1925351) (lf 8707745985290935238668) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 1826967) (lf 8043744272225569259548) (lf 1826967) (lf 1826967)) (node (lf 14698537163) (lf 122606687420454) (lf 14698537163) (lf 14698537163)) (node (lf 1135039063399416036) (lf 1098959680724140052) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3449251))) (node (node (node (lf 4764852231) (lf 107214061338670) (lf 4764852231) (lf 4764852231)) (node (lf 129205167055019) (lf 981897974504915022) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672078421) (lf 1004418179181199434) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980598971) (lf 7969876236634862157862) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222791) (lf 981863889643962384) (lf 11745222791) (lf 11745222791)) (node (lf 3825508373) (lf 1062924286098661384) (lf 3825508373) (lf 3825508373)) (node (lf 12839366271999406669852) (lf 1098953083654012936) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3195139)) (node (node (lf 1269787) (lf 963862685005709336) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 122606686879780) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 945837291111481364) (lf 7852630117) (lf 7852630117)) (lf 3260747)) (node (node (lf 15100813469) (lf 7600923341861002149928) (lf 15100813469) (lf 15100813469)) (node (lf 14832672909) (lf 105014769811498) (lf 14832672909) (lf 14832672909)) (node (lf 62129722695761) (lf 801731996492808228) (lf 62129722695761) (lf 62129722695761)) (lf 878294295977984016))) (node (node (node (lf 9740061023700435124228) (lf 878307492936286266) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 1008926169741606996) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 134155384815696) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599021) (lf 1062942977796210730) (lf 16980599021) (lf 16980599021))) (node (node (lf 1204243) (lf 756683907872915472) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1004410478438940684) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 666609716033650700) (lf 1827031) (lf 1827031)) (lf 3326229)) (node (node (lf 15944730714125) (lf 1135020364117164056) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 122609103093796) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7231925398996240449556) (lf 16040911047) (lf 16040911047)) (lf 3178841)) (node (node (lf 30239724216359) (lf 8265123222106065813544) (lf 30239724216359) (lf 30239724216359)) (node (lf 100948774286038799349235726) (lf 122607492726834) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986896947) (lf 990885382684229668) (lf 7986896947) (lf 7986896947)) (lf 1080953530431176720)))) (node (node (node (node (lf 1204359) (lf 878307490923020316) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 864791189650931766) (lf 3825541159) (lf 3825541159)) (node (lf 50033618231379) (lf 1004421477313478724) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023667) (lf 990899676335603748) (lf 2023667) (lf 2023667))) (node (node (lf 11476770955) (lf 117653516222499) (lf 11476770955) (lf 11476770955)) (node (lf 532521) (lf 14966128703) (lf 532521) (lf 532521)) (node (lf 1794139) (lf 1062972122370768988) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 7969939296925250109496) (lf 2056431) (lf 2056431))) (node (node (lf 46730922074117) (lf 927820693713305616) (lf 46730922074117) (lf 46730922074117)) (node (lf 12550824091) (lf 105013292859412) (lf 12550824091) (lf 12550824091)) (node (lf 876647) (lf 7231889365801174908940) (lf 876647) (lf 876647)) (lf 3424567)) (node (node (lf 221199) (lf 819740899725983772) (lf 221199) (lf 221199)) (node (lf 118760544960648) (lf 134155384815652) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040943819) (lf 8707745989688981749780) (lf 16040943819) (lf 16040943819)) (lf 3178857))) (node (node (node (lf 4630683653) (lf 1008913530189774888) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 8855365002464456196160) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929206034056095482002) (lf 972886377539240006) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753999134904) (lf 118754235842596) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1171471) (lf 1008926174237950042) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 909801897895477256) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 6789068426640514777096) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 9002984000946279481426) (lf 2105597) (lf 2105597))) (node (node (lf 12282159239) (lf 9298140877041540218896) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 1004418175557320724) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 972854492306014220) (lf 1990891) (lf 1990891)) (lf 3260741)) (node (node (lf 1318945) (lf 8855446047466539712540) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 1099000915765919782) (lf 14698504331) (lf 14698504331)) (node (lf 16175194347) (lf 8707809040083765051412) (lf 16175194347) (lf 16175194347)) (lf 3391869))) (node (node (node (lf 9597689991) (lf 1008901984982138926) (lf 9597689991) (lf 9597689991)) (node (lf 1053937981793255562) (lf 8043744299713359953998) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327403610133) (lf 1004423676739420234) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846250171) (lf 972868784883367974) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361882121) (lf 6198808649475800924176) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 666609717040283660) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 8707610875103090622472) (lf 139103053766813) (lf 139103053766813)) (lf 3326211)) (node (node (lf 6107389979) (lf 864786790262095896) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 105015306240036) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1062930883167944724) (lf 7852564517) (lf 7852564517)) (lf 3178833)) (node (node (lf 1008911880453062800) (lf 8265006128515753967656) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120959836651660) (lf 1099000916034355242) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584161873) (lf 91264834125860) (lf 7584161873) (lf 7584161873)) (lf 878301992559493136))) (node (node (node (lf 11342520455) (lf 963877535526600768) (lf 11342520455) (lf 11342520455)) (node (lf 131403384971407) (lf 1135030259721961556) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211661586583) (lf 1004423677276291154) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527069) (lf 7969822200036403380274) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5570453523) (lf 9297915697060171284496) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 1004413776973873164) (lf 35737953558553) (lf 35737953558553)) (node (lf 70925010313305) (lf 9002677717688710758412) (lf 70925010313305) (lf 70925010313305)) (lf 3490073)) (node (node (lf 10478164982626875818004) (lf 131948912214040) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12027736550504854511682) (lf 115455096930340) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 7969795161945964691476) (lf 15503777959) (lf 15503777959)) (lf 3359067)) (node (node (lf 96218610196615) (lf 8855256906177794457646) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813078204559) (lf 1004410481391730744) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 828760191729549348) (lf 16577896691) (lf 16577896691)) (lf 92369915805720))))) (node (node (node (node (node (lf 90117) (lf 113262784528408) (lf 90117) (lf 90117)) (node (lf 127005338427527) (lf 8855301942174068244526) (lf 127005338427527) (lf 127005338427527)) (node (lf 8781650092016033906830) (lf 1004423675531460664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 97863514603556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1138699) (lf 1080971125838446656) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 8855446079352376918102) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 1099000918718709842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056891) (lf 1062947375842721842) (lf 1056891) (lf 1056891))) (node (node (lf 12013723795) (lf 8855220860888101011472) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 1004421473555382284) (lf 35737953443865) (lf 35737953443865)) (node (lf 106390194929471084095537232) (lf 909804095509135372) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3522845)) (node (node (lf 10537361549) (lf 1008926169741606936) (lf 10537361549) (lf 10537361549)) (node (lf 15503843527) (lf 120952655151140) (lf 15503843527) (lf 15503843527)) (node (lf 1621357445551800360) (lf 7305739396888977145876) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3277149))) (node (node (node (lf 1335443) (lf 1135014318951071772) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 8265105215404137693238) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222141603906) (lf 122608700686404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 1098987168514752548) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155085) (lf 123156241842260) (lf 1155085) (lf 1155085)) (node (lf 925713) (lf 122604673597448) (lf 925713) (lf 925713)) (node (lf 51133398212635) (lf 134153237332072) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023615) (lf 107759119499332) (lf 2023615) (lf 2023615))) (node (node (lf 85771907383428) (lf 963849490866536464) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953542813) (lf 1004400583371014164) (lf 12953542813) (lf 12953542813)) (node (lf 876579) (lf 9002776796880513089548) (lf 876579) (lf 876579)) (lf 3506491)) (node (node (lf 1319055) (lf 8043708243428550230044) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 1004410480183771174) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389533805) (lf 7748542319452104507412) (lf 8389533805) (lf 8389533805)) (lf 3244397))) (node (node (node (lf 10000375941) (lf 878301994572759086) (lf 10000375941) (lf 10000375941)) (node (lf 12349415560) (lf 8043744292016778559552) (lf 12349415560) (lf 12349415560)) (node (lf 51132995625029) (lf 122608834904134) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 134148204068900) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 1135030264486920288) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376418857106) (lf 972852292678778888) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398294557) (lf 747672307484622856) (lf 51133398294557) (lf 51133398294557)) (lf 2105569)) (node (node (lf 31337759285257) (lf 85767544340504) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 122605479460884) (lf 1564847) (lf 1564847)) (node (lf 1597603) (lf 747678904554389524) (lf 1597603) (lf 1597603)) (lf 3227975)) (node (node (lf 2214797329) (lf 8264925063722461151272) (lf 2214797329) (lf 2214797329)) (node (lf 14832722117) (lf 882798991828877354) (lf 14832722117) (lf 14832722117)) (node (lf 16040943791) (lf 9002983966861419020308) (lf 16040943791) (lf 16040943791)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 1135014320159031342) (lf 13355835527) (lf 13355835527)) (node (lf 2885984269) (lf 9298140911126400680014) (lf 2885984269) (lf 2885984269)) (node (lf 1761367) (lf 1098989367538212938) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 972868785957175334) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88520417976457) (lf 8855139796094808195088) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107859607) (lf 860278797688422412) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 9002839845076273135624) (lf 1826911) (lf 1826911)) (lf 3260681)) (node (node (lf 12550627475) (lf 981890277923356696) (lf 12550627475) (lf 12550627475)) (node (lf 1459221260487139394) (lf 107758515421220) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 134156258156740) (lf 8707610881700160389140) (lf 134156258156740) (lf 134156258156740)) (lf 3162451)) (node (node (lf 1368227) (lf 963862685006069800) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1004411580500721714) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 1062940778772611108) (lf 140753663541484) (lf 140753663541484)) (lf 927831143100301328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131952334995480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 981880382318870574) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192721) (lf 1099000916973879352) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852564565) (lf 972878680487821348) (lf 7852564565) (lf 7852564565))) (node (node (lf 2885804043) (lf 963883583041880142) (lf 2885804043) (lf 2885804043)) (node (lf 385041) (lf 9298240000213807661152) (lf 385041) (lf 385041)) (node (lf 53332287348761) (lf 122610042863704) (lf 53332287348761) (lf 53332287348761)) (node (lf 115457138689183988937637950) (lf 1098976173398753330) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161436819) (lf 7600923328666862616592) (lf 14161436819) (lf 14161436819)) (node (lf 12953526441) (lf 76972794044428) (lf 12953526441) (lf 12953526441)) (node (lf 106390194929471083827036192) (lf 990868890009763852) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3490079)) (node (node (lf 121506572181645) (lf 1135030259721961496) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023109831) (lf 6980100132) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 9002839851673342902292) (lf 7315742763) (lf 7315742763)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 878301994170105896) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 8855446061760190873654) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410953375891) (lf 1098986074036666436) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896633) (lf 129749620490276) (lf 16577896633) (lf 16577896633))) (node (node (lf 9731940491) (lf 138551552344148) (lf 9731940491) (lf 9731940491)) (node (lf 7583834129) (lf 860288693024784392) (lf 7583834129) (lf 7583834129)) (node (lf 104576584825608357357895706) (lf 1099008066416705644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 9002956971651933814852) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10470203524) (lf 1134986279256752144) (lf 10470203524) (lf 10470203524)) (node (lf 12886425756) (lf 882786897200971796) (lf 12886425756) (lf 12886425756)) (node (lf 1990885) (lf 828739302619283468) (lf 1990885) (lf 1990885)) (lf 3440961)) (node (node (lf 1269903) (lf 1008892084881096732) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 1004418176765280294) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 972858889278717972) (lf 16175177957) (lf 16175177957)) (lf 3277173))) (node (node (node (lf 1543577607) (lf 878307492130979886) (lf 1543577607) (lf 1543577607)) (node (lf 7181033515) (lf 8855446067257749012544) (lf 7181033515) (lf 7181033515)) (node (lf 46734814781461) (lf 1099000917913403462) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599027) (lf 828753597881057318) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 864770297587499024) (lf 13892722831) (lf 13892722831)) (node (lf 3422855189) (lf 74773770788872) (lf 3422855189) (lf 3422855189)) (node (lf 68725987057693) (lf 74772159692808) (lf 68725987057693) (lf 68725987057693)) (lf 17248821441)) (node (node (lf 84628054252200188107210772) (lf 864783491727163416) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17248559289) (lf 1099000914557960212) (lf 17248559289) (lf 17248559289)) (node (lf 7852597349) (lf 891794094777729044) (lf 7852597349) (lf 7852597349)) (lf 3162443)) (node (node (lf 6510092321) (lf 7896026211044618059816) (lf 6510092321) (lf 6510092321)) (node (lf 14832722061) (lf 972870984376451114) (lf 14832722061) (lf 14832722061)) (node (lf 8855513644349823500462) (lf 1098959680724336660) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107212047581200))) (node (node (node (lf 1122313) (lf 1080963977066709046) (lf 1122313) (lf 1122313)) (node (lf 892965) (lf 1008923970718318676) (lf 892965) (lf 892965)) (node (lf 47834326425623) (lf 122610311200848) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020088513050675347548) (lf 8707664936990316838954) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 87970662170764) (lf 6862945479326081286160) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651925142) (lf 1004400582834143244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 666609713080860684) (lf 778319) (lf 778319)) (lf 3326221)) (node (node (lf 14698373275) (lf 963883575726948376) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 122608834625572) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 7748398204264028389396) (lf 7047274535) (lf 7047274535)) (lf 3359063)) (node (node (lf 303109) (lf 1134999473396285480) (lf 303109) (lf 303109)) (node (lf 61028331806791) (lf 1004421476105519154) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679251) (lf 93463857414180) (lf 7852679251) (lf 7852679251)) (lf 981891930814890000)))) (node (node (node (node (lf 1335429) (lf 783715955829489692) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 8265123225404600696878) (lf 31338833174565) (lf 31338833174565)) (node (lf 12396716473473078771728) (lf 945863680263340100) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 138554908754148) (lf 107757508788260) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5033517067) (lf 1080977171206242382) (lf 5033517067) (lf 5033517067)) (node (lf 4362461201) (lf 122608834625599) (lf 4362461201) (lf 4362461201)) (node (lf 15101272279) (lf 120953259155548) (lf 15101272279) (lf 15101272279)) (node (lf 2105567) (lf 9002893914660080746552) (lf 2105567) (lf 2105567))) (node (node (lf 1946361877) (lf 8265006115321614434320) (lf 1946361877) (lf 1946361877)) (node (lf 11585104751532957909018) (lf 1062972117002059788) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214564941984) (lf 747674510937079820) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326257)) (node (node (lf 270363) (lf 756690504942682140) (lf 270363) (lf 270363)) (node (lf 14564253833) (lf 129757338239012) (lf 14564253833) (lf 14564253833)) (node (lf 16846266603) (lf 7969876226739257507860) (lf 16846266603) (lf 16846266603)) (lf 3162467))) (node (node (node (lf 2483134469) (lf 963877533915988008) (lf 2483134469) (lf 2483134469)) (node (lf 7046897705) (lf 1008908577555513402) (lf 7046897705) (lf 7046897705)) (node (lf 981902380672499858) (lf 1004413780866187334) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443449529) (lf 115455700910116) (lf 16443449529) (lf 16443449529))) (node (node (lf 10537279629) (lf 1080981569252753494) (lf 10537279629) (lf 10537279629)) (node (lf 92487031319406406267060242) (lf 891787499385962504) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9224371956933029675162) (lf 8707493781512778776584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969249) (lf 118754235842640) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838921751) (lf 9298122862643030704144) (lf 5838921751) (lf 5838921751)) (node (lf 16913006748) (lf 909808494965243924) (lf 16913006748) (lf 16913006748)) (node (lf 1990887) (lf 8707754992490189996044) (lf 1990887) (lf 1990887)) (lf 3178821)) (node (node (lf 1564815) (lf 8265105201110486532124) (lf 1564815) (lf 1564815)) (node (lf 15772278987) (lf 1062954526560845862) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 7969939277134040809492) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 2617434119) (lf 963877534318641198) (lf 2617434119) (lf 2617434119)) (node (lf 129204361715851) (lf 1008919572671791182) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133264076821) (lf 972888576562495562) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315739) (lf 882796793409601574) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 1008885487810838544) (lf 13892968591) (lf 13892968591)) (node (lf 7852204069) (lf 1062972116733624328) (lf 7852204069) (lf 7852204069)) (node (lf 15101305051) (lf 6567788562548890320904) (lf 15101305051) (lf 15101305051)) (lf 3219847)) (node (node (lf 3959660571) (lf 981877083783626776) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 105014769303588) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 972858889278357524) (lf 7315693637) (lf 7315693637)) (lf 3342667)) (node (node (lf 12953329809) (lf 864783493069537320) (lf 12953329809) (lf 12953329809)) (node (lf 15906414733) (lf 122606955855914) (lf 15906414733) (lf 15906414733)) (node (lf 7584194665) (lf 828753594659684388) (lf 7584194665) (lf 7584194665)) (lf 783715955024183312))) (node (node (node (lf 9740061028098481635332) (lf 1080966176089964602) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154468903) (lf 1080983764853276756) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748119) (lf 972892974609006674) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719085) (lf 8707836073776157229098) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422724115) (lf 7895963147455695224848) (lf 3422724115) (lf 3422724115)) (node (lf 4362543159) (lf 891789698409218060) (lf 4362543159) (lf 4362543159)) (node (lf 1827023) (lf 7969660049559096819724) (lf 1827023) (lf 1827023)) (lf 3375385)) (node (node (lf 51129237020685) (lf 117653516222488) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687948871) (lf 12818448420) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 7305712375291212873748) (lf 16040911015) (lf 16040911015)) (lf 3211609)) (node (node (lf 30239321546759) (lf 8855419032465845207080) (lf 30239321546759) (lf 30239321546759)) (node (lf 100949364644900102929465358) (lf 1062972119552196658) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332435) (lf 93465468026916) (lf 8255332435) (lf 8255332435)) (lf 1080971122617221136)))) (node (node (node (node (lf 1597575) (lf 927848736091652124) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 8855301946572114755638) (lf 2751782921) (lf 2751782921)) (node (lf 63227757764691) (lf 990899676537126980) (lf 63227757764691) (lf 63227757764691)) (node (lf 2023655) (lf 107759119400996) (lf 2023655) (lf 2023655))) (node (node (lf 13624254603) (lf 117660831105108) (lf 13624254603) (lf 13624254603)) (node (lf 335889) (lf 630578720997998600) (lf 335889) (lf 335889)) (node (lf 51133398278219) (lf 1099000919389798492) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 9002956965054864048184) (lf 2056415) (lf 2056415))) (node (node (lf 5704458261) (lf 7896134284241535614992) (lf 5704458261) (lf 5704458261)) (node (lf 16845856947) (lf 81370236092436) (lf 16845856947) (lf 16845856947)) (node (lf 942183) (lf 765688907835981836) (lf 942183) (lf 942183)) (lf 3506487)) (node (node (lf 778267) (lf 864776895999770652) (lf 778267) (lf 778267)) (node (lf 13289160840) (lf 1004396186532397094) (lf 13289160840) (lf 13289160840)) (node (lf 16040943787) (lf 9002893894868871446548) (lf 16040943787) (lf 16040943787)) (lf 3211625))) (node (node (node (lf 4630814725) (lf 1080956280485314600) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513416) (lf 963875879145603136) (lf 101166412513416) (lf 101166412513416)) (node (lf 51133264076883) (lf 1004421477447696454) (lf 51133264076883) (lf 51133264076883)) (node (lf 135256306548920) (lf 1062968266563715108) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 3154255887) (lf 1080983768276009050) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 1004413776705437704) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555817045) (lf 7231790284410349322248) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050865) (lf 1098993765584797778) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429642887) (lf 8855446040869469945872) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 972858889748545556) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 8707836057283482812428) (lf 1925315) (lf 1925315)) (lf 3293509)) (node (node (lf 2214830105) (lf 9298167905236374257692) (lf 2214830105) (lf 2214830105)) (node (lf 15772246155) (lf 860285396771553322) (lf 15772246155) (lf 15772246155)) (node (lf 16175194343) (lf 9002956945263654748180) (lf 16175194343) (lf 16175194343)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 1008913530592428078) (lf 10134560903) (lf 10134560903)) (node (lf 1053944578863022218) (lf 8265105228598277226574) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045637) (lf 111057654505546) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846119099) (lf 91266445082662) (lf 16846119099) (lf 16846119099))) (node (node (lf 5435957261) (lf 6420169578360718196752) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796967) (lf 1004384090159480844) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980386013) (lf 8707628889501600137224) (lf 16980386013) (lf 16980386013)) (lf 3350935)) (node (node (lf 10537361555) (lf 95663149137944) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 122607492284452) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1098959680723779604) (lf 6778560549) (lf 6778560549)) (lf 3211601)) (node (node (lf 303139) (lf 8855301938875533361192) (lf 303139) (lf 303139)) (node (lf 129755929673868) (lf 1004403883919212594) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225898279995991999184976) (lf 945847186716147748) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 837759150552727568))) (node (node (node (lf 9731907717) (lf 981891934036115520) (lf 9731907717) (lf 9731907717)) (node (lf 131403384938639) (lf 1135039055815114836) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 115455701016658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549869) (lf 7969876243231931924530) (lf 16980549869) (lf 16980549869))) (node (node (lf 10134659219) (lf 7084333429808762830864) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 122604942393356) (lf 31339772715033) (lf 31339772715033)) (node (lf 70925010313297) (lf 747674506507878412) (lf 70925010313297) (lf 70925010313297)) (lf 3375389)) (node (node (lf 10478164982626875817996) (lf 138546787287064) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027664488512300269574) (lf 122609640030244) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108016365720617126) (lf 801722104512135188) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391835)) (node (node (lf 127005338443943) (lf 8855274920576303972398) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770998051014) (lf 1004411580903374904) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 882803388063301668) (lf 16846332147) (lf 16846332147)) (lf 107213658325016))))) (node (node (node (node (node (lf 286725) (lf 10939432984) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 9298023799943902789678) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192783) (lf 105015709335608) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 882806686598234148) (lf 2007157) (lf 2007157))) (node (node (lf 1812045835) (lf 1135014321366990912) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 9298167937122211463254) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777753) (lf 990910671653404760) (lf 1777753) (lf 1777753)) (node (lf 1056887) (lf 1098976173398556722) (lf 1056887) (lf 1056887))) (node (node (lf 14161207443) (lf 7084369458605781860368) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719529) (lf 990868890211549196) (lf 106115288719529) (lf 106115288719529)) (node (lf 106389051217826615441096736) (lf 76971182948364) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3359007)) (node (node (lf 10805813397) (lf 1080983764853276696) (lf 10805813397) (lf 10805813397)) (node (lf 13893165191) (lf 122610311200804) (lf 13893165191) (lf 13893165191)) (node (lf 1621357445551783976) (lf 7453313349478921994260) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3318163))) (node (node (node (lf 1597587) (lf 783718705078321192) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 8855401025763917086774) (lf 3825541157) (lf 3825541157)) (node (lf 102158438002440724053245970) (lf 1062957277017636932) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 972888576092618788) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946296333) (lf 123158389325908) (lf 1946296333) (lf 1946296333)) (node (lf 4362412049) (lf 1004393985495842824) (lf 4362412049) (lf 4362412049)) (node (lf 67626072694859) (lf 134148204068959) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958111) (lf 1062957271447371844) (lf 1958111) (lf 1958111))) (node (node (lf 10470203538) (lf 981863889644453904) (lf 10470203538) (lf 10470203538)) (node (lf 16980123835) (lf 828743701672427540) (lf 16980123835) (lf 16980123835)) (node (lf 106994141370981130044981282) (lf 8707664920497642422284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 1564833) (lf 8265069172313467502620) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 1004411579695415334) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408036) (lf 7969903248337021779988) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 837765199141748782) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8265105220901695832128) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 1062958370959122502) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 1099008059235991588) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 702640708586242064) (lf 9731956875) (lf 9731956875)) (node (lf 3825623077) (lf 1004421473286946824) (lf 3825623077) (lf 3825623077)) (node (lf 68725718605853) (lf 765686706262540296) (lf 68725718605853) (lf 68725718605853)) (lf 2105537)) (node (node (lf 48929945329673) (lf 1008892084880637976) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 1062954525352886292) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 765693303332306964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260743)) (node (node (lf 4362346521) (lf 8855220874082240544808) (lf 4362346521) (lf 4362346521)) (node (lf 15906463941) (lf 891817740988891178) (lf 15906463941) (lf 15906463941)) (node (lf 16040911055) (lf 990873288862040084) (lf 16040911055) (lf 16040911055)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 878307492667850806) (lf 11208417415) (lf 11208417415)) (node (lf 7315218469) (lf 8855446074954330406990) (lf 7315218469) (lf 7315218469)) (node (lf 48934106587207) (lf 1099000918181838922) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227619436) (lf 990883184466690086) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 720655664502898824) (lf 9297861653864642740240) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 1004393985764278284) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 7748515291257270468616) (lf 794719) (lf 794719)) (lf 3293449)) (node (node (lf 14698111123) (lf 1008911876090232856) (lf 14698111123) (lf 14698111123)) (node (lf 1459212463387459588) (lf 122608700391460) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1892455) (lf 9002758786880050085908) (lf 1892455) (lf 1892455)) (lf 3195219)) (node (node (lf 1400995) (lf 981877083783987240) (lf 1400995) (lf 1400995)) (node (lf 44535523139655) (lf 1004413779524010034) (lf 44535523139655) (lf 44535523139655)) (node (lf 17181843694) (lf 1098969576328445988) (lf 17181843694) (lf 17181843694)) (lf 927848735286345744)))) (node (node (node (node (lf 1106053) (lf 131954482479128) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1008901980485746734) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271053890756686) (lf 891820484734795844) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13724936101522781798484) (lf 990893079265738788) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5033287691) (lf 981897981551394894) (lf 5033287691) (lf 5033287691)) (node (lf 925743) (lf 105013293342740) (lf 925743) (lf 925743)) (node (lf 53332287332377) (lf 1062968266563772504) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105595) (lf 9003074055346641010738) (lf 2105595) (lf 2105595))) (node (node (lf 7748434236364146507923) (lf 864770298930003984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897448) (lf 122604942589964) (lf 105565532897448) (lf 105565532897448)) (node (lf 1153045214564942040) (lf 76972793561100) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522847)) (node (node (lf 14832345237) (lf 1135039055815114776) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 14966128676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 7305793440084505690132) (lf 7449960491) (lf 7449960491)) (lf 3490145))) (node (node (node (lf 2483101701) (lf 878307491728326696) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 8855301948771138011194) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605092909203) (lf 1098986069003329604) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577667257) (lf 134148203872292) (lf 16577667257) (lf 16577667257))) (node (node (lf 10537246859) (lf 981902379597906006) (lf 10537246859) (lf 10537246859)) (node (lf 11216124835161132302352) (lf 1004403881100640264) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 121510733439179) (lf 5460866824533992112136) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067569) (lf 8707836088069808390212) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237015) (lf 8043744265628499492880) (lf 1237015) (lf 1237015)) (node (lf 16913006778) (lf 1004410478975811604) (lf 16913006778) (lf 16913006778)) (node (lf 1876163) (lf 828739304229896204) (lf 1876163) (lf 1876163)) (lf 3506497)) (node (node (lf 1826971) (lf 1080949679992766492) (lf 1826971) (lf 1826971)) (node (lf 12175328519691862294538) (lf 1004421475300212774) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980517101) (lf 81370840432660) (lf 16980517101) (lf 16980517101)) (lf 3309941))) (node (node (node (lf 2617319431) (lf 927848737299611694) (lf 2617319431) (lf 2617319431)) (node (lf 58827026554891) (lf 9298239982621621616704) (lf 58827026554891) (lf 58827026554891)) (node (lf 64327135158293) (lf 122609103142986) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599019) (lf 8707691956389057855526) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222795) (lf 79170474541072) (lf 11745222795) (lf 11745222795)) (node (lf 7852154917) (lf 122604674154504) (lf 7852154917) (lf 7852154917)) (node (lf 68725718556701) (lf 74773770305544) (lf 68725718556701) (lf 68725718556701)) (lf 3162371)) (node (node (lf 84628054252200188107210760) (lf 927833887449874456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1153027620231119008) (lf 91263693275172) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 909808493555646484) (lf 7047258181) (lf 7047258181)) (lf 3195211)) (node (node (lf 10805813393) (lf 8855256902879259574312) (lf 10805813393) (lf 10805813393)) (node (lf 15906463885) (lf 990885382885965866) (lf 15906463885) (lf 15906463885)) (node (lf 1974385) (lf 9003074038853966594068) (lf 1974385) (lf 1974385)) (lf 878287698908119056))) (node (node (node (lf 22541666230281) (lf 1080971125167358006) (lf 22541666230281) (lf 22541666230281)) (node (lf 892941) (lf 1080981565829988436) (lf 892941) (lf 892941)) (node (lf 103367511432038939215151126) (lf 14966128720) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025498824900700) (lf 8707691958588081111082) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 87970662170760) (lf 7084306408210998558736) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651826838) (lf 1004403881369075724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 6272559594774731063308) (lf 1843423) (lf 1843423)) (lf 3375377)) (node (node (lf 8043618171440365453450) (lf 981897974504865816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1876165) (lf 111063492804644) (lf 1876165) (lf 1876165)) (node (lf 7449927751) (lf 8707628896098669903892) (lf 7449927751) (lf 7449927751)) (lf 3408215)) (node (node (lf 827429) (lf 8265105207707556298792) (lf 827429) (lf 827429)) (node (lf 44535523106831) (lf 1004423675128807474) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852679219) (lf 945849385739436068) (lf 7852679219) (lf 7852679219)) (lf 1008895936393117712)))) (node (node (node (node (lf 1597573) (lf 878297595318222876) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 8855446057362144362542) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513271053890756624) (lf 1004418178778546244) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2023543) (lf 945863679390810148) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 1080977173353726030) (lf 9597722763) (lf 9597722763)) (node (lf 7583834159) (lf 122609103093823) (lf 7583834159) (lf 7583834159)) (node (lf 1777879) (lf 122610311299164) (lf 1777879) (lf 1777879)) (node (lf 2105535) (lf 101162049732664) (lf 2105535) (lf 2105535))) (node (node (lf 46731190542357) (lf 8855301925681393827856) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957843482) (lf 1098955282677751820) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214564909216) (lf 8707610877302113878028) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3162419)) (node (node (lf 778273) (lf 8855193845887406506012) (lf 778273) (lf 778273)) (node (lf 14564237449) (lf 134153237332004) (lf 14564237449) (lf 14564237449)) (node (lf 15906726091) (lf 8117450179329202356244) (lf 15906726091) (lf 15906726091)) (lf 3195235))) (node (node (node (lf 4630618117) (lf 981891932425502760) (lf 4630618117) (lf 4630618117)) (node (lf 7046766601) (lf 8265123232001670463546) (lf 7046766601) (lf 7046766601)) (node (lf 1089988771729391762) (lf 122608834707526) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248755897) (lf 1062964968028782628) (lf 17248755897) (lf 17248755897))) (node (node (lf 10537246853) (lf 1080981571400237142) (lf 10537246853) (lf 10537246853)) (node (lf 102816619585683) (lf 1004411577682149384) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 666607514057605128) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 1062968266563715152) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159251) (lf 8265123208911926280208) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 1004413777510744084) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 972854491232206860) (lf 1892547) (lf 1892547)) (lf 3195205)) (node (node (lf 1826959) (lf 8265123215508996046876) (lf 1826959) (lf 1826959)) (node (lf 13893197963) (lf 1062972118746890278) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 8117513229723985657876) (lf 7584211023) (lf 7584211023)) (lf 3219847))) (node (node (node (lf 4764917767) (lf 981880387217866798) (lf 4764917767) (lf 4764917767)) (node (lf 837765199679471754) (lf 1080977167783460942) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327403610181) (lf 1004421477716131914) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315707) (lf 9002893904764476096550) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187857) (lf 1080943082922508304) (lf 1187857) (lf 1187857)) (node (lf 7852204053) (lf 1098983321566609416) (lf 7852204053) (lf 7852204053)) (node (lf 16980353243) (lf 6789149491433807593480) (lf 16980353243) (lf 16980353243)) (lf 3227907)) (node (node (lf 6107144219) (lf 1008898681950502936) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 93464864047140) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 990873288056274964) (lf 7315693605) (lf 7315693605)) (lf 3359055)) (node (node (lf 15100813457) (lf 7896071247040891846696) (lf 15100813457) (lf 15100813457)) (node (lf 15906611341) (lf 1062954526829281322) (lf 15906611341) (lf 15906611341)) (node (lf 70926084186193) (lf 882796790993436708) (lf 70926084186193) (lf 70926084186193)) (lf 878297594512916496))) (node (node (node (lf 9740061028098951421956) (lf 927848738507571264) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 96218744414351) (lf 1135026961187029076) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415303) (lf 1004421478253002834) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719069) (lf 1062942977796407338) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570207763) (lf 8264898028930557345808) (lf 5570207763) (lf 5570207763)) (node (lf 3825655849) (lf 1004411577950584844) (lf 3825655849) (lf 3825655849)) (node (lf 1843297) (lf 666609717644263436) (lf 1843297) (lf 1843297)) (lf 3408153)) (node (node (lf 10477894764999764770828) (lf 119852807913496) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 47834057990151) (lf 14965932068) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 801722102901522452) (lf 16577781959) (lf 16577781959)) (lf 3227993)) (node (node (lf 88859811084653856798556166) (lf 8855446054063609479208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929432590) (lf 1099000916571226162) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255332403) (lf 1062942977795899428) (lf 8255332403) (lf 8255332403)) (lf 1135014318145765392)))) (node (node (node (node (lf 1204363) (lf 107212853379100) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 927841584434233398) (lf 7046766631) (lf 7046766631)) (node (lf 63228026216531) (lf 1004423676336767044) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023639) (lf 1062957271447273508) (lf 2023639) (lf 2023639))) (node (node (lf 11476787339) (lf 119852807913507) (lf 11476787339) (lf 11476787339)) (node (lf 925737) (lf 1004379691844468744) (lf 925737) (lf 925737)) (node (lf 67626206978131) (lf 129755190755432) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056383) (lf 8707836081472738623544) (lf 2056383) (lf 2056383))) (node (node (lf 5704491029) (lf 8043708236831480463376) (lf 5704491029) (lf 5704491029)) (node (lf 12550758555) (lf 122605478903828) (lf 12550758555) (lf 12550758555)) (node (lf 843843) (lf 7969759128750899150860) (lf 843843) (lf 843843)) (lf 3522871)) (node (node (lf 86441664369572614215221262) (lf 8265006121918684200988) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14497136776) (lf 860285396503117862) (lf 14497136776) (lf 14497136776)) (node (lf 16846250155) (lf 7748524305053594992660) (lf 16846250155) (lf 16846250155)) (lf 3228009))) (node (node (node (lf 9463472261) (lf 1080971124227833896) (lf 9463472261) (lf 9463472261)) (node (lf 12349415590) (lf 981890277923520576) (lf 12349415590) (lf 12349415590)) (node (lf 48933972369477) (lf 990900776048754758) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753998905528) (lf 1098997064119549988) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 5301739535) (lf 1080983770423492698) (lf 5301739535) (lf 5301739535)) (node (lf 837769598262853778) (lf 105012487913480) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725987057755) (lf 7748299118475156291592) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050849) (lf 1062968266563846232) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429905047) (lf 9298239956233342550032) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 990873288258060308) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 8707854071681992327180) (lf 1925283) (lf 1925283)) (lf 3342661)) (node (node (lf 2214830097) (lf 7084333443002902364200) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 860288695306485802) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 8117540251321749930004) (lf 16175194319) (lf 16175194319)) (lf 3506557))) (node (node (node (lf 11208302727) (lf 1080959579020197934) (lf 11208302727) (lf 11208302727)) (node (lf 352293) (lf 8855401038958056620110) (lf 352293) (lf 352293)) (node (lf 51132995510293) (lf 122609103339594) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 1062940778772955174) (lf 2072701) (lf 2072701))) (node (node (lf 5435957257) (lf 702640712344371216) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407855638) (lf 105012755988492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 801715505831755784) (lf 15101304989) (lf 15101304989)) (lf 3178761)) (node (node (lf 10537361547) (lf 1080959575597105176) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 105015708942372) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 7231871355800711905300) (lf 16443613413) (lf 16443613413)) (lf 3244369)) (node (node (lf 319523) (lf 9298023796645367906344) (lf 319523) (lf 319523)) (node (lf 129757137682572) (lf 882810542271004722) (lf 129757137682572) (lf 129757137682572)) (node (lf 140753663541484) (lf 972868784883023908) (lf 140753663541484) (lf 140753663541484)) (lf 878304191582781456))) (node (node (node (lf 11342520453) (lf 1008911880586788928) (lf 11342520453) (lf 11342520453)) (node (lf 855780147877691534) (lf 8265123247394833252438) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 122609640210514) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549853) (lf 9002893911361545863218) (lf 16980549853) (lf 16980549853))) (node (node (lf 10403094675) (lf 783705505637187600) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 945832893937762316) (lf 4362543145) (lf 4362543145)) (node (lf 53332555735073) (lf 765688905285795852) (lf 53332555735073) (lf 53332555735073)) (lf 3391773)) (node (node (lf 10478164980977407000588) (lf 981902372551442456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027736546106338197510) (lf 118753631862820) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445551800420) (lf 8707664924895688933396) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3490139)) (node (node (lf 100616656707719) (lf 864786791604420654) (lf 100616656707719) (lf 100616656707719)) (node (lf 999912930287337614) (lf 122607895183416) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 891810587452260388) (lf 16443662547) (lf 16443662547)) (lf 95668450738200))))) (node (node (node (node (node (lf 548869) (lf 13086916632) (lf 548869) (lf 548869)) (node (lf 8486322024707362447522) (lf 8265069182209072152622) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750412305) (lf 122607895380024) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329415253) (lf 891813885987192868) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2885787659) (lf 113255335444515) (lf 2885787659) (lf 2885787659)) (node (lf 385065) (lf 8855446081551400173658) (lf 385065) (lf 385065)) (node (lf 53332287348821) (lf 1004423677678944344) (lf 53332287348821) (lf 53332287348821)) (node (lf 1056863) (lf 9002956961756329164850) (lf 1056863) (lf 1056863))) (node (node (lf 12013756563) (lf 8855256889685120040976) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 1004423672578670604) (lf 12953526455) (lf 12953526455)) (node (lf 106390194929471084095537184) (lf 945832893064970252) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3408159)) (node (node (lf 10805813389) (lf 1135026961187029016) (lf 10805813389) (lf 10805813389)) (node (lf 15503909063) (lf 6979837988) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 7748461254658811691028) (lf 1925227) (lf 1925227)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 878297596123529256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 8265123229802647207990) (lf 2751766537) (lf 2751766537)) (node (lf 102158438020455122562727954) (lf 1062957271447494724) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 111057654333476) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887580933094851559428) (lf 131952334995540) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583834153) (lf 860280996443275272) (lf 7583834153) (lf 7583834153)) (node (lf 50033349713947) (lf 134155384815720) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958079) (lf 7969939303522319876164) (lf 1958079) (lf 1958079))) (node (node (lf 10000416900) (lf 1008885487811330064) (lf 10000416900) (lf 10000416900)) (node (lf 16980074653) (lf 1004403881905946644) (lf 16980074653) (lf 16980074653)) (node (lf 1892581) (lf 7231952416195958210572) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 1826977) (lf 963856087936303132) (lf 1826977) (lf 1826977)) (node (lf 12175328519692063694914) (lf 1004413778718703654) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177963) (lf 9002920916466635718676) (lf 16175177963) (lf 16175177963)) (lf 3506545))) (node (node (node (lf 13221666949) (lf 878304193596047406) (lf 13221666949) (lf 13221666949)) (node (lf 3959808043) (lf 8855401031261475225664) (lf 3959808043) (lf 3959808043)) (node (lf 51132995624981) (lf 1062972120894373958) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255266907) (lf 8707628905994274553894) (lf 8255266907) (lf 8255266907))) (node (node (lf 9731956871) (lf 756683904919994384) (lf 9731956871) (lf 9731956871)) (node (lf 3825623061) (lf 990866691188293640) (lf 3825623061) (lf 3825623061)) (node (lf 68725987057749) (lf 801715503818375176) (lf 68725987057749) (lf 68725987057749)) (lf 17248952545)) (node (node (lf 48932092846101) (lf 1080949679992307736) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806492703664705568800) (lf 1062930883168428052) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 828743699055018004) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 6509830169) (lf 9297942731852075089960) (lf 6509830169) (lf 6509830169)) (node (lf 13624713357) (lf 1004411579963850794) (lf 13624713357) (lf 13624713357)) (node (lf 16040911023) (lf 9003001981259928535060) (lf 16040911023) (lf 16040911023)) (lf 3506559))) (node (node (node (lf 13355901063) (lf 107214598209590) (lf 13355901063) (lf 13355901063)) (node (lf 7315218445) (lf 9298167932724164952142) (lf 7315218445) (lf 7315218445)) (node (lf 65426915254355) (lf 122609640030288) (lf 65426915254355) (lf 65426915254355)) (node (lf 14020102025499227619420) (lf 1062940778773151782) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 720655664502898824) (lf 6420223621556246741008) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7010591510958326464662) (lf 860280996711710732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 9002893888271801679880) (lf 778331) (lf 778331)) (lf 3326217)) (node (node (lf 12550627467) (lf 1080969471201902616) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 108864469516324) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986815079) (lf 6567806583544469602324) (lf 7986815079) (lf 7986815079)) (lf 3227987)) (node (node (lf 1466531) (lf 1008898681950863400) (lf 1466531) (lf 1466531)) (node (lf 61028331806795) (lf 122607492530226) (lf 61028331806795) (lf 61028331806795)) (node (lf 17181843692) (lf 828755793682972708) (lf 17181843692) (lf 17181843692)) (lf 107212048072720)))) (node (node (node (node (lf 1138821) (lf 756694358065217564) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 1080959575597416494) (lf 1384489) (lf 1384489)) (node (lf 1513262256791076880) (lf 1004411581708681284) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980549875) (lf 101162049536036) (lf 16980549875) (lf 16980549875))) (node (node (lf 2885902347) (lf 1008919577168183374) (lf 2885902347) (lf 2885902347)) (node (lf 4362461225) (lf 14965792804) (lf 4362461225) (lf 4362461225)) (node (lf 1549291054346977364) (lf 1062972122102333528) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2105591) (lf 7748515317645549535288) (lf 2105591) (lf 2105591))) (node (node (lf 1220629) (lf 7896071233846752313360) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1062954524816015372) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764448) (lf 1062926485121433612) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162407)) (node (node (lf 14832345229) (lf 6420223628153316507676) (lf 14832345229) (lf 14832345229)) (node (lf 14564253893) (lf 129755190755364) (lf 14564253893) (lf 14564253893)) (node (lf 7181262891) (lf 7453367392674450538516) (lf 7181262891) (lf 7181262891)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 927848736896958504) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 8265069188806141919290) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361344659) (lf 1099000917779185732) (lf 133605361344659) (lf 133605361344659)) (node (lf 17248985305) (lf 972892974139195428) (lf 17248985305) (lf 17248985305))) (node (node (lf 86321394720901) (lf 1008923975214694486) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 882780300131205128) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 630578717038575624) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067553) (lf 9002983993249698086980) (lf 8658067553) (lf 8658067553))) (node (node (lf 3691192343) (lf 8265105194513416765456) (lf 3691192343) (lf 3691192343)) (node (lf 138551351525532) (lf 891794096455729172) (lf 138551351525532) (lf 138551351525532)) (node (lf 1876131) (lf 8707691942095406694412) (lf 1876131) (lf 1876131)) (lf 3522881)) (node (node (lf 1237135) (lf 1134992876326518812) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 1004423674323501094) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 1062930883168305172) (lf 16980484325) (lf 16980484325)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 95668451049518) (lf 4764803079) (lf 4764803079)) (node (lf 102816082649227) (lf 963883575726997582) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076869) (lf 945866978798223434) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980599003) (lf 7748515307749944885286) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706443) (lf 963849490866044944) (lf 13892706443) (lf 13892706443)) (node (lf 7852154901) (lf 1062954524547579912) (lf 7852154901) (lf 7852154901)) (node (lf 12839492374438441861204) (lf 1062924286098178056) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3187075)) (node (node (lf 84628054252200188107194376) (lf 92364614205464) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1597507) (lf 105014500835364) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 81369229459476) (lf 7047258149) (lf 7047258149)) (lf 3244363)) (node (node (lf 12953329821) (lf 8855274917277769089064) (lf 12953329821) (lf 12953329821)) (node (lf 15906611397) (lf 1004423674591936554) (lf 15906611397) (lf 15906611397)) (node (lf 62129856913489) (lf 765703198936973348) (lf 62129856913489) (lf 62129856913489)) (lf 756694357259911184))) (node (node (node (lf 9739988966106397196292) (lf 1135014320695902262) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315169293) (lf 1135024762163740756) (lf 7315169293) (lf 7315169293)) (node (lf 103367511432038939215052822) (lf 129757338239056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599029) (lf 8707746001783609655338) (lf 16980599029) (lf 16980599029))) (node (node (lf 87970662154376) (lf 7600815242275805528080) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653868811560468630) (lf 882782499154460684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 7231790286609372577804) (lf 1827035) (lf 1827035)) (lf 3277077)) (node (node (lf 1286173) (lf 1008919572671741976) (lf 1286173) (lf 1286173)) (node (lf 1613957) (lf 111057050353700) (lf 1613957) (lf 1613957)) (node (lf 6912794663) (lf 9002776801278559600660) (lf 6912794663) (lf 6912794663)) (lf 3424599)) (node (node (lf 1368103) (lf 8855401018067335692328) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 105015306682418) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896979) (lf 972870983906312228) (lf 7986896979) (lf 7986896979)) (lf 1008913528579162128)))) (node (node (node (node (lf 1138823) (lf 878301993364799516) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 9298239972726016966702) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 972885278027612228) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 972885277557686308) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 1135020368882270286) (lf 10403029131) (lf 10403029131)) (node (lf 7583686673) (lf 14965932095) (lf 7583686673) (lf 7583686673)) (node (lf 1843417) (lf 1062970465587028060) (lf 1843417) (lf 1843417)) (node (lf 2056439) (lf 1062950674377605176) (lf 2056439) (lf 2056439))) (node (node (lf 1677893637) (lf 9298023783451228373008) (lf 1677893637) (lf 1677893637)) (node (lf 12550824107) (lf 1099000914021089292) (lf 12550824107) (lf 12550824107)) (node (lf 843877) (lf 6789167508031340363788) (lf 843877) (lf 843877)) (lf 3359031)) (node (node (lf 221207) (lf 8855220867485170778140) (lf 221207) (lf 221207)) (node (lf 14497136836) (lf 134148203995172) (lf 14497136836) (lf 14497136836)) (node (lf 15906726059) (lf 882786897804951572) (lf 15906726059) (lf 15906726059)) (lf 3309923))) (node (node (node (lf 2483200005) (lf 1008898686447255592) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 927847081992372288) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970752647314) (lf 1004418178912763974) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 140753999134936) (lf 990910671452045348) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 702640716170477700) (lf 1135024766928781398) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213631667) (lf 909832137216704520) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 6567707497755597504520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657838145) (lf 8707836095766389784658) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429642899) (lf 8855419019271705673744) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 122605479264276) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 1062926485121794060) (lf 1892515) (lf 1892515)) (lf 3227973)) (node (node (lf 8191210140627507527822) (lf 9298140883638609985564) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772377291) (lf 1098983323579875366) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 945837292588253204) (lf 7449731119) (lf 7449731119)) (lf 3375485))) (node (node (node (lf 4765048839) (lf 981891932828155950) (lf 4765048839) (lf 4765048839)) (node (lf 1053944579064422562) (lf 1135020364117213262) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933972254741) (lf 990902975072010314) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846250203) (lf 909818391173873702) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140957193) (lf 1134986279256260624) (lf 1140957193) (lf 1140957193)) (node (lf 7852040213) (lf 1099000913752653832) (lf 7852040213) (lf 7852040213)) (node (lf 14832853149) (lf 747672311913824264) (lf 14832853149) (lf 14832853149)) (lf 3285391)) (node (node (lf 6107127819) (lf 1080956277062172696) (lf 6107127819) (lf 6107127819)) (node (lf 680003) (lf 122606955348004) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 81370840072212) (lf 7852564549) (lf 7852564549)) (lf 3490127)) (node (node (lf 15101075617) (lf 8043645199630836695080) (lf 15101075617) (lf 15101075617)) (node (lf 129757137682628) (lf 1062972119015325738) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584194641) (lf 909818389160312868) (lf 7584194641) (lf 7584194641)) (lf 819744752043212816))) (node (node (node (lf 9731907719) (lf 107215269298240) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 1080987063388209236) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 990907373118521426) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050861) (lf 9003074050948594499626) (lf 17249050861) (lf 17249050861))) (node (node (lf 5570256915) (lf 8855193839290336739344) (lf 5570256915) (lf 5570256915)) (node (lf 3825655833) (lf 909804096918732812) (lf 3825655833) (lf 3825655833)) (node (lf 53332555800657) (lf 8707529812508821061644) (lf 53332555800657) (lf 53332555800657)) (lf 3424537)) (node (node (lf 85837127537679366701088780) (lf 123151745450008) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687883271) (lf 115461539381284) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 7748434233061047418900) (lf 16577781927) (lf 16577781927)) (lf 3277145)) (node (node (lf 100617059377319) (lf 9298239969427482083368) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 882810542673657912) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 1098971775351734308) (lf 7718199347) (lf 7718199347)) (lf 107212852920344)))) (node (node (node (node (lf 1335435) (lf 1008913529384468508) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 1008906378532257846) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618214931) (lf 107764958167108) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023607) (lf 1098986069003108388) (lf 2023607) (lf 2023607))) (node (node (lf 11476885643) (lf 119859854393428) (lf 11476885643) (lf 11476885643)) (node (lf 532497) (lf 1004384089891045384) (lf 532497) (lf 532497)) (node (lf 51133398278171) (lf 129749620686943) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023663) (lf 1062950674377801784) (lf 2023663) (lf 2023663))) (node (node (lf 83418980732527781374738436) (lf 8265069165716397735952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16845856939) (lf 860278798225293332) (lf 16845856939) (lf 16845856939)) (node (lf 843811) (lf 765688909446594572) (lf 843811) (lf 843811)) (lf 3359035)) (node (node (lf 1319067) (lf 8855301932278463594524) (lf 1319067) (lf 1319067)) (node (lf 14497120392) (lf 1004400584578973734) (lf 14497120392) (lf 14497120392)) (node (lf 15772246187) (lf 7969885233938512265236) (lf 15772246187) (lf 15772246187)) (lf 3309929))) (node (node (node (lf 10000343173) (lf 1135014319756378152) (lf 10000343173) (lf 10000343173)) (node (lf 11342758024) (lf 1008911876090396736) (lf 11342758024) (lf 11342758024)) (node (lf 64327403610195) (lf 1004423676470984774) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753864687800) (lf 120953259130916) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 5301723147) (lf 1080987066810892384) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376620322978) (lf 122604673957896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555816989) (lf 8707529810309797806088) (lf 53332555816989) (lf 53332555816989)) (lf 17249050817)) (node (node (lf 963870385950048390) (lf 864776894657298456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564859) (lf 1004423673115541524) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 1062926485121990668) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 4362346525) (lf 7600842277067709333544) (lf 4362346525) (lf 4362346525)) (node (lf 129207314768011) (lf 1004403883382341674) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194287) (lf 972858890352525332) (lf 16175194287) (lf 16175194287)) (lf 3539325))) (node (node (node (lf 13355786375) (lf 1080971124630487086) (lf 13355786375) (lf 13355786375)) (node (lf 352269) (lf 8265123242996786741326) (lf 352269) (lf 352269)) (node (lf 64327672045589) (lf 1062960569982378058) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926889558109) (lf 945847188192903206) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 82209907356971112272592904) (lf 8043483056850111528976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 76972189581324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 9002812823478508863496) (lf 16980353181) (lf 16980353181)) (lf 3211529)) (node (node (lf 12550643867) (lf 1080963973643681816) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 122607894986788) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 7748380189865518874644) (lf 15906676933) (lf 15906676933)) (lf 3260753)) (node (node (lf 352291) (lf 927833887852838952) (lf 352291) (lf 352291)) (node (lf 1062970471896088716) (lf 882803389875388466) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140753663541484) (lf 990883183660941348) (lf 140753663541484) (lf 140753663541484)) (lf 864780748316999696))) (node (node (node (lf 11342585993) (lf 1008913531800387648) (lf 11342585993) (lf 11342585993)) (node (lf 1071961176664260774) (lf 8855419057754612645974) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 1062964968028889170) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980484317) (lf 7969885250431186681906) (lf 16980484317) (lf 16980484317))) (node (node (lf 12013707411) (lf 7895990169053459496976) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 1004418175020449804) (lf 4362543129) (lf 4362543129)) (node (lf 70925010280529) (lf 828739301008506892) (lf 70925010280529) (lf 70925010280529)) (lf 3440925)) (node (node (lf 10478164982626875768844) (lf 1008923970718318616) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12027736550504384708614) (lf 122610042732580) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 9002812830075578630164) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3539291)) (node (node (lf 127005875314855) (lf 7896071250339426730030) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998050958) (lf 1004418177973239864) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 97861903990820) (lf 16443662515) (lf 16443662515)) (lf 107214061027352))))))
set_option maxRecDepth 524288 in
private def p25954 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8a345c7c90d151e5e3e2868a8f2b1f1c34547938f821a2a292c7950a491c363c985248e171e5c292419d8e160672384c70d03391c16384819c8db31c140ce400b8db2002a36ac6d500151b46368800a8d9b1b340054315866e0c52254c4e7095111b6274846c88df13a423743f189d60fc21fac4eb07e90ea61aa83a8875b0d541d643a786aa0e9a213c357084d141e27285068a071394281450589ca1412753c1cb1d4d14562768514869b075c1a64f5583c63d527b2c1e51ec93d7e1af8f5e9e5f15e47974f7583a63ce2101c0d1040510e630084389dfb0d4477e4313866e0c4a789c3531e2504ae1a1812a9dab136476a427f868609fa142c3430509100e279840284ab079412a425983ca096212bc1e504ad12be27784ae87830d741e04ecd83ce3b321fec4f307f90fee27983fa880313cc20042e986820ba2176c34105d90bbe1a082ee88630d7c2184321867e0c82105c1e30415081e0f18206841b078c106425b83ca096a15ec1e705790b060f382c088670d7c219420583c60812241c4f109051206278848088ff13c423f42e786820b9a175c34105d50afe0f382be8587079c161438d86b60e3221bc35f086d11ee278847a88fb13c423e451189da144225bc4ef096d12ce27784b2896313bc25844b589de12d2287c4ed0a1d1436276850c8a2713b42894f6386b63dd27a9c35f1ea53d160f28f448a87150c7b14efb89e23bea78bc1e71e2d3bfe1a08efe9f0b16fc2f24f8382963e063c586f78f621bda140c205041615cc1404f7f84fa034406480808e0f1c1c0ce4f7d80720da27bdc04702411c663d887189c9f1cec3d64d659c9e35927bcc0611ee608227bbc6ab04f606da7bac0690af20e327b9c0d1019a009a1b4c35106d13dc629a801b04113a9e27286b70a0d394614d829d122935866b0843f08b211546c84d619ac211342248d929ac336cc2308ea6886b0d7c21a4d5d9aba39442308d609abb116422a8d5c9c9f3dc46af84611c9d3dc622684491ab93dbe1a180c902553db60e08f4d8f2205e4381c7310e0516ee7a68e151a92111c70c450b89ca142a2dcc5bb0b7215127b5c4e5038213242834f6980ba00fc0404eab9b363abc2208eaa9cc31a3c34b8680886b180421a4e5589e218941c384809acb3594730844b1ca93d9e5a58c83089630ba21ac10b08693d961ae859f0a893d8e29a801b04153d8602e80809ebf040421b4f5d802a006c0404f5b9ea23d527acc44108962dfc1ca8b649eaf3d5c221843b1c2d3d5e717844f1c293d5602e820a9ea713bc27884309ea315dc2b986aa9e9f0d7c08084349e9b3d346a884431aa93d3622e844b1c613c6e35d8f1a9e970d7c21a4f498ad2013c2c080731e8f1e7c372c7850dc93d162cf80a104b50a0e1a182829e8715342c046cb8b8e170c2a2436586a20d9228ac6c70a290d36365834c9e8315341b44f3f8d2e1a3431e4f3d8d5a199a769c33f0bf617fc190436b8aa60daa39dc7850e751bc639286f08d3b15e476942038d3a1a6410182849e771b2c2894f39819203aa79bc3510aa60d9a325c64b0d721aaa79ac35b09e613c41c64f2783aa3c9a38ac6cb1e6903be3d9871481d303bc0d180e89e6b13b40eb85148873042c21c42dd86720b7236fc6df0e693cce01783669e630d6c03180d307193c7e1ad84f31e3e2ea2797c2e11da50ae60138ed705720baa796c4f11db2009c0ad81b69e571e2437ec7bb0df9192e326864b0a893ca60e98f27819203b2104c1e304113b4e0f18ed29e4b0cf4362830706993c8e19e834c9e430d6c0e980ed00c6032c1c64eed89e6034c77643ff86b60a0c1ff8f1f80d20e3278ec72d0f1b1e3c3c643138c9205641894f1b8b721aaa78cc4ef067e196c3554f178c02042c1604f158192074c0724f138ade015c1bf46df8f6a1b7a2f1c5bf0bc53c4607f8f0f808618fe0c481208c7718fc347863a9e1b1dac3e186f29e171b3c3994f099e06062407e80e1016d3c1e02d8059001a3c0c782c31d036d1e8e3d787a29e07061c07180b69e03060c0db4eff8c5204f4175474b8e961ecc3994efd8aae00e4230836a9df718a409e847e9df307040ce85070e0a1f0c3c346ef8f4a1bba77bc4ab033a1dec3dd87069deb16f42f14ef383460684141869f05d904ae2df8282824b04ac00881249de33bc4135826919653bc6657826d199d3bbe04c80b69dc713b428a45e781fa04822f0c5e10d22179a07ec0fd01f606da387cee30e1d3bb62e483fe9dd70d0c1404ee989e617242014ec983ce3b22388c4f307fd1b6e36d87108e8f1e143a3473f8f661d2a367c6cf0e7d3b9e00280010ad607d2771c7b30f311ea63a0874c8ed31e643d48ee28daf1b5c3b44ee5800e00043cdc56906f91b4e369879a9dc7160428d860c8e831b4c3a0427d868609f2770c7b30e1d3b7e35786b30b493b762b585809db704040944ed9826e04ec0134ed7827204d40134ed58c9e05842594ed380d2082a768c4ef07620ffa767c71f0f861eda766c0ff05813486135826904ba3482765ce3b04da3422722ce4504da344274fc5d90bae3a7a764c0ff0bfe0b02763cec511061f8414b884a9d8b3b1442f82930fe53b1614a82ab0fa93b0e0218128995b3b0c6568029005a33aa656cec3196a00cc6564ec3805600c401b8cae9d83150429f807900fa009a75fc1cb068d) (q (ReplayFast.packedGroup 6 0x40ec107857f0bb22dca5acc4ad08612d3e5a28b4f16c22f7483082cb18562ca42ae867b20cd2d3e5a28b4f16b231245ae8ca3154200bc8318b950bda41a432e867f1702116c7275069867e0cf419650418bfa3d3a624c33f067a0b248208b94969f0cfc19e8b4f20823122833c3410686184c299820d001a00640934ca3847240ea624d067007641646248ca30ad21c8a833c3410686083c103903b0a4e14cc8328ca3045e2b52832c67b0c25418e19f833d20812d3e5a282cd04ba2d3c5dd506196c2417e1668bdca0bb013c0a18072968b0cfc1a08343057e0af4299801904192c7e2b48fde961f0cfc19e826305962c3c58f8b44a0b71b5c3a2505986820d0c82bc57900d208327e2c531176f005c1064bb38ad20de25cec33f0686413a5a7c33f06863f12571cae3169d2c7e0c4832a95c72ecc5ce82cd176e0b2c58f833f067a0cac19681890cf62b8a82ac73b06cd414e0c58ec2a0a317f433c8612a09f026412a504d8ad2013c1bf504b8ad23d0a824c4711e9d411e2fb80f90849411601f8101024d410e1ca863c97670cfc1a082bf200217fc58f82d7176d2b8e5d9826f15c5410633d832ca07f17f47af503d861a18e281dc34106860174102503983ca078c13f50378c8a19a281ac16b0cb612ca819c0c5018e009a817c6c3205d3e8635e8fa08f63075c3d850318d5e12f4284502f83a21442816c1d51dc50b7e30b813305bd40ae0e9902986164092813c3231f6d1c86265817a8e331c6439050258d8a3c8a811d023046a089c707502399c208a46644f8b8382055425f8f8b0a0d0c560e08314a04309b41358d0ca03f09b41358cfe9a5f34bc1348e109a7f39041348d3ea03b168c7994ecb9d9609ac1348d3aa03704f42414fbb838e3eea80cc1c7029904260848105036d405e0e286b105fe0d1a1dbc161076e12d280ac643097a19a2809c5c901a61002727c3671c9e18327fbc1331fed03f60c280fca023026438d47239fbe0d9a38dc59704b10c560a98649097e0c54391817a85bb04cc30b819d0e360b72807c03d016d3c26272848b02623c242854ff98b923fe2806c27d035e0bba2cec59d04b5402e08981bb02f1402632186688dff1bfc0bf500784fa093c76b5005856a3dca801c2b106253ff626381c71ff9400607f82bc9fff04f42404ffd891a141c78f86668e3b1c743454f338d5e3cca7fdc35f06ba12c27fcc0d305053fde30b82dc9feb3bb47a28f4082d30ee40b484b49fdf0ec47f74ff38c1204746e34f799ef205d27f8c165036d3fbe3468691096a06ac3884fe1860a3c8c34786911fc13fb67d6817a8e471c043914feb8e0e05e27f4cfad0ccd3f9e02180b69fcb06ac25a4fe38da614927f0c1f7050606bc1764f4181a63d027efc5811fbb1b4c39a4fdb870210027ecc05b01013f5e78f85069fab06ac076414f8382123408a814f1ed53f4e1c0839682ef04540bb4fd18ef61e22100c7010e59057610082b5004d056e0ad815d004d3f3e0b181b69f9b142c0a7cf81029d3f2e396878d0a153f2626586af0a113f1e0a9864506293f162cb82569a3709a468d4fc38d8e3c6a7e0c6c90bc93efe0fb82ed035e04aa7dec0b31f553e6e0b08f9a9f77142c7c0814c9f731af426d8f869f6f09f414185c304b53ed603580ec9f670d1c37c814c9f63196c25b465580fe3ca2237c13308dd0aee32a816305760c827d7cf1706411bfe37f86f702951c1e37e87069f5b1c0c3df4fab80fe03a27d4c0cb01d93e9e02e82089f4b095c12a8f450b4e02b41ee4fa381d60f343884f339e6614227d0c4db0a253e7e0b084b49f3b06ac0734f9b876212d27ccc3b11dd93e5e05980ea9e37074478d4f9582d6196c25a4f93822a05e27c8c0cb01d53e3e1a184f31dda1aac1d985f90a893e360648eea9f173cac0bd4f899e3a14227c3c1d50a253de637e86f48df31be43964f7782aa190c20c84a88ddb1d543764f5b8b7e3baa7a0c5c91dd53cee36b87388f2f1eac3cb4f338cd23c7e3d58788869b0cf41a64f1b89ba144a784c6d90f0d016e02c805b036d3c1e0ce87949e0716f42004ef9802e0202779c38109013afe2df827e9d57042c728c60105850ffe1a183fe8f930d0c7bb42b986820ae23e3c4e51df11f1600b8f068f87010c784428183c60a023e0c1e31eb51da62a587688f77078c7bc47b99ac23aaa3dac2991ca11ece0178f408c9b193478d47b189da3cea1b5c35106d51ebe2788f1e8f370d44799478f834a3bca3c2c3530f351df601e8f02875f0d541d7450989ca14221bcc35306f10dfe1a9837e85bf0ce416f41f583ba07d21d5c35507550c4619b8310856707841594731866a3afa1a3c335068d0d9e1a8836686c70d441b1442586ae10921bdc35306f50df61a9837c88470d5c21144ab89ce12aa1f9c4eb07e51c2639887088e5f1cc4397471d8e621c720cec78f03391c063c787008eaf1e3c3ab47258f1e1df237cc78f0df1002e392800a8e271c9438946eb8e4a1baa373c7250dcd1d863c287608edf1ec43b747ab8f761ee23bdc7bb0ef51e4e3e187928db31f0c36c47798f861de23b5c7c30ed51d563e187548e3f1f0c38f47178f861c5a3d2c7a50f551e0e3d287828eef1e943bb47818f5e1e023aec7af0eb91d3e3d7874e8dd31ebc37447738f6a1dca3adc7b50eb51c363d9870c8d9b1ecc36647638f66) (ReplayFast.packedGroup 6 0x36446884191199156665a8cc718fa39442ac86a50d2613b427783c918da17744b884191282260a83cccb5198e31f4728907787ca31b2728c4ef09e625b420c89688183331c63e84ed09de1564060865d09c20f440c58e511846112c5a14cc79ea613c46028b430bfa329c21a82cf17e1119e4c28cc7018232d44c68643130a1814276855909722a6435281b509e2138c279846508ce310c7b1841912ee25a435786670f6e1e4c2db828312b539462ac86a50d260f5463685dd12e1263627684ef1306121c4ba4985890a41424bdcc0518f925062028984818339442ac86a50d2613cc4bd8b430182137c63685dd12e23b7461183d1078631744c6811d128126360da84ed034e0f94621898d13121024469906d8722039a4c6ccb5090e0e3c645497189da13cc4bb8969080a25e2060ce5118da13b44c584f312e21a9434984050bba263205fc0bf01821b324bdccb509de301463e906d130e10644bd506d8ab2137c09250518d261a8431b4e518ab219fc2ac8c6d07aa06d427681a709e625c44c5840701d6235a2acc559192a13bc72884bd098e25d2728cc9509da13bc4c184c112ed156664a84ed09de15644c3898b097625ea2accb8d192a15645a1907705962fc43d68c7d088e394419385ff057e4144184906ca0ef15645a182d7194d39462ac8b43192a0b2c5f887ad18fa111c4a1c4ed09de250a3d6c4f109de2fda2acc125171a15645f882cd194e0624586867b04de32822acc189161a0c9c32e8c9501fe0b0c72885e90bfe31f46538445171a1564019860d0f5a1cec1b48c2320eb011c093506d83d2253a828d06d194e4144603494392ea25dc25f8942a0db301c8368b8d05a20b145a18bf1031217fc07f8b0d058641ce18b826317a541be2ff8612a0db2e3460382d1024a2d0a833c465188541565a182d1171941461698b8c996b32d480d8c6ca087156c5c6501b89da13c4279896b12fe10144c04fc58ee61cd27cec4f109e6293c20389229e9f08545c64ee58d4a1a4c2ef4edd88c2112c6538cc7983e31f265bc4ed09e213bc2798a7d14fe101452c4cb58d4a1a4c2f24ca38b9a16c25eacbd51619327682a879e980b13c42778c04983f17f47a94c05820210ca5fbc35f08712f565ea822915c12fbe33f8bdd831a138255bc57f156e01c25eacbdd0a9a0d9c39a86d317a92bd657a8f6315c92f7601d8ae097ab153427884f320962bd47b18edd15c919b6357866c97a312f44d44bc583c608f25dec6c10c792eee7ee857e971f08842c04b81833e3e725bbc05703e92dce1318cda96db2db416682cf19692db665b82d7198d2d9e1f2891896a70c5c12d4515892e14525a7c64f095d2d161ab80f7010a1b3258fc089163d2ca62b4804f06f92c7e2c483aa96330b841054b0f85c20b02584c62920352b9e1c6805f073d2b8e2568f5e95bb1b643934ad581f217dc2134acf8aba184a55ec14500e52ade14b81f49563156c01d8366955715748284aa783120492504c1011d85001e16b8b2880032b8c60f8007141209740004aa18ad2013c2bf807108120df2504cb4517751ea62b486a38ba215fa34ac5690349001e00383610d2a0002003c00115c6001c60f86a304ba2b9a351c269000106962ec857e800f0004571800719460b145de4007834a1a8c5718c1f0002001c2a7905906ce1ccc39f87a915622a9c1328acf079a2adc55e80930b1e0f941d547a995c6307c00080070a9e41641178b1f178a2d3c1328b0e8d472b8c7e280008d2b09ac5ea41a5800200b401d8ae320b20b1416681a515562b54319839c834b2b8c34a86a31946410c5fb400795c6001c6518c0500020b145f7400795c641640d28007193a14961e9839a800f00045718265000d0696584800115c6098c003cc1f17a100060008add04da0692000c00714120004571905917122d9c8338b610f52307c5a94007834a28240018ae320b20d041a1903b00ba083c1068b8916ce15940038b61078e2dcc5b6858907ca41bc1d5874f0f39001e571903b034a2e242e9854906820d0c02e820d0aca14cc82c8b67041e28240038001000a00e458c857f0f321e7c36986cf0e760dfc1b184631e9e2ddc20d84430a4a2e042c483cb16d906965048ae320b22e245b38b8f0ad2069483983cd20ce15345b68b7320760f941078ee50bb21b3c3cc857e834b28245c78ae320b22d9c5c486a703661a540d28add006a2f745b04a09954241b4504907396c20f4c5c74a098d4e1a542d085df20da2a84571905903660d0c19e8b8916ce2d842e983c708022dcc5b683e514120a2451c507185160a7c501506f8a92174c2bf506da0da2b745c7906f04ce2d4a837cc1f15c541b65508ae320b21a9c0d98695034a2e245b38b6115ba2f761e2840116e62db41f28b5d8bca03ac2ec80db12411ea61e383d316e62db45c7858907ca024c3c287a907552a861b08ae315422f745c483670e6a1b4c5ae506b852e0aac4ac4aa186c22b8c82c8bdd17122d9c550804f046a1e6c39e86e700e203745b94bd595c6307c134825d1f8a2b9c1e98bd4a0d317f47a55067807600bc55050618bfa15127e2c25d183e2f02727c02f06d21b7c0384bbd84ba307c5de4c498e8e1c2a5f7cb4517dd307e19f83410686095c7e2825497bb2f742a7854d16c12f7660f855b17112e56155829713f92d7682c8b670ad2))) (q (ReplayFast.packedGroup 6 0x1c436e86cd0112021c1d54091811a325407c8acd00aa2d0c0608009024a06245868c1f18fa06d427681a7087602442458c6d01ce044606c89268123002460f8c7d087613b4278809081f301446118009183e31f427684f1072a0e446458c4318da10ec047c465011d015600480511846307c63e80c109da13c4223805519160514566839118861194048cc6d011f13dc535408d80a2308c0048c1f18fa030427684f109de13cc33e84e1031a0f0c5a18c6d18ba01546458441028a2b341c88c43011711941f28a4e80ab0144611800901820e5456686330286301a028c009183e31f427684ef00a23b742218b43192a19f45ee4051a086119c0048c1f18fa014407880f501f22d0c5f885ff0586049c0218b0d20e62e32028c11106d21ccc0a0824b188600242788633090a1d8c60f8c7d06ae13bc279805114a222745348427017e0dd42f986cd00aa022c04780910755022e0048c1f18fa13bc2788a6908d2030409884f314a2071c54c84e30e1231b4042c3eb09f61a2a02ac0c109de13c45348131038e2a6434981a709c6325402a87090f223a9c7918a3c80ab02140488b0d07963172028c11106d21ccc0a0824b1886002460f8c7d00a2129c0a080090c66301c83b80c1038e1d8c3678009183e31f41ab8a9909c631747288bd303be02fc04584250a3617a42fb837f17e202342f980551ded023627884bd097e29bc4d38327058603fc82a408b86ae107408c405182220da439981410496310c06081c7001213c424287370f461cfc367873d183e31f41ab8a990d4a1a4c27184ef09e6293c443813108d231b402886cd06fa020c0ab85190ada023462e8e5107822f4c2ca8087011632842ee8b0d033a29541e585d5192a12743ca408d82ae03040e38009183e31f41ab8a9909c6129424d8089011a3254586870907aa1a2c76f8ca080a3002460f8c7d09e613c45278469083a03040988887038e0d5c54c84e300a20ddc38684a70e1206743c8877f0956126c2c48c950a0e3284357867914ad12ae3238a9909c631742558e5109f62f4c2c68794894f127c2538c948757148c62e437380ae15bc1be424b801213c40608633180e06c435084f31ec60e4c5d882ed159a31b410f8143009a393c5a184071d9241f450e4141801213b427880c10c66301c60f8c7d06ae06c435084ef09e629c45358a531142107c20e811918863d8c17682f7143d046627784f306ea0dcc366870d01060e942c383c118b904461b4873306c2002460f8c7d06ae1a940da84ed09e213bc2798c8b022229c45358a53114210742328c431ec6419c2b2870d074631747288bd3050a092c506411199161ccc3b18009183e31f40608a990d2613c427186a109de13cc2458a4f113229a431e84f914de12f464a84a7075631740a08b43022204645f885f70849050632186af0916071c3b1835701ea050421280bf0bde1c243c8868b07ce40c227cc2f10182122c27884ef14d222642798a4f038e1d8c0048c1f18fa0d5c54c84e30232109405f85f717e204445a181410226269c33e8329192a28ec24f84f915ba0d1a088c00909e23b2407f81108233002460f8c7d09e203c407a80f916862fc47648111824e0b84184803f1762278c7a78acc80130024611811907a232540888ca70d4a1a6c34984ed09e631b41e98ca10d0217743308a7914ae101453d41198012308c34986a102321b561ca863682332c340048c230222329c34d81b50d26069c566811918ba31b407383c3078a036464a8ca10d0219844954119823200246118c6d07ca1b546214b1f89e213bc2198f53003214cc79a46d5871e414208cc009184604445668b0d036a069c2798c6d01ce036448c411186b2329c06084f109de32d45a18119089a116422f811118fa322c64a843920f22fc41e8838f072a32840f083c3161a31b46218acd18ba0d4c027808907ca1b543a78b1e996b329c0da81a7180a31f4222843f192a322c1e8838f072a2c3463680e718862b3406c897b07ca0f0c62e497b89e213bc279891b08322472004cca712f60024233c03b1719002665384670011129e25383ab18b9148e7288bd2875739441e483cb17a632841338b0c811b023402883ab0a46002a004cb43194e420c2f580090aae0da439c87a50c1a32d464a9089831a049265ac49b0cc231746508e51079a2f4c65a8b0ca107329c27884ef2105002665384f109de0024841cc7d06be10e45f88c0521050026653855706d21ce43d287330ec617ac211842701ea002484690890c19423634986a121170bc431c5089818213b42778a71210f04c40e3848b0d5e03de7c185068013329c2ab83690e661d8c2f5842701ea2d0c07b80f10012030421181310e721e9439e86eb15321a4c27684e30d4213bc2798a7114a2071c24586390c1a0bc4265814b024a049c37980b50db22c3405e80a6a10b017c79a5083859e2d0a4bdc461089225ec5a1508184562e3283fc40514e541f616d8bf0a0f703641f2891c9353028c0d381ad09de043c0b981910936111c4d4507988c20f3c611506789e213cc6458ae720cd26be27684ef135e29d425f8a789ca313bc27980a10b3e0f02663c0ff0bfe0b0a65ac2631719250606c88dc8ab319f4270446785ae2e32060c467191632d40da81a709de331c63e80c1161a156462e907918860e4c63680e7159a) (q (ReplayFast.packedGroup 6 0x2932291cc6109363202014c0291ca209a412f8b5689fb13142658a7089f7099c5ab44f99fba3d0a255c6610c19098e137826317ad129e2d68332805309a40144033872a2a8a014c26d172600cc01484a589da13bc5f7437387ca0dca250cfdd06d111ae05181b509e2069c2778c4d01d6036c235449f87222daa24ec56b009a088c0fa446b925224dc20c893088cf311c7b18bb48843063427684ef0ab10fb62cb825a86ab15ac2b4806f96a23d8c5b54029966a00a459b83e5166e028c00486a5036a1a4c0d384f316b900a659a803300122cc403783ed165a00a41e78b48805313cc2788f6316420e4454f804d044600a458f8b3903ba02241aa80f90a92162421087990d462cda210c6cd08421c321f6cb31001200d42a683670e6a1b4c27984f11ec62c8407c808b843a1602037cb3101162cb400483ed153e0e4c02f806f1e6a2d2c2938533083f19f430943ed806a153427984f116623d8c59080f904461c8a045c391153e028c00486a5036a1a4c0d384ef079e2cdc0738b490bba03642e8893680df1a4c35086050c6d00ce00484f109e600cc0378b3f166a2d2c2a5808b165a00d422d83690e6a1b4c82880f907da2cc47b1839316422a7c1118f4287db2d2c59f83ed01122d2c59f8b2d08b6152c01a83690e661cfc1d483e5166d0fb627884ef09362ce41af84390123024459140f989e213cc2b5856916423d8c5984091859a2c72045c0090d261a8431b808b1672126c59b80a3036a069c27784f3071e0e545988a9f01ce41ea045c35901120d5427884ef08722c8c7a9843303c214cc0788019072a3cd454f8b31166e00a41f2804f0da21d04594406f8066028c0da84ed034e13bc279808b012230140379051071e0e5407380f918ce30dc56083e501b2246448f84bb123903e6019808b012201bc82880f9088a31c405181b5034e0e3c1ca8c4b01ce2b5c1bac3e501b225ea07cc03301160244037849b20a212140518009036a1a4c27684f1034e138c35084ef09e629c45348a51113a18e41788975072a0e3c0e3813101ce052c49286f7080e02f43c58c71186a2a5c55f87050a160dd4014806d168a197c3b4408587ca2942037c06f18ca30146288445152a028c0da869309da13c40d384e30d4213bc2798637189a0e3c1ca8c331576039c06c8919119a249c492892307da04c4323849f08d20212037cc0501f230146288c650bd600242a5844506ae0fac20f870b0e8e1b946268a95014606d427684f1034e138c2778395071e2aec0738c3300520364491804f165211ac23483ed00de249c492849f093a021220fc1db16e10fae27884f30ad615a45d38f6318650eae1f28b7486ff13c4279856b0ad22e8c7b18c0e86ef128c2508f06849709a45bf41df89e213cc5d68f631875046627884f317723d8c625408b8066326c0048c0518f2316405181b5034e13cc0ef8c1d18d6022c6438395071e039c08c408b887e022a0efc0a306c20f620abc4f109e615ac2b48baf1ec630fa019c033012104462cb85b0818309a45bd409181460f62019cc1f0146002427684f109e60f7406080f90066321c63c8c6b011602440888391187e11941f28a5a822331ac05181b509da13c40d384ef01ce2b2406c8935083224ba048cc6b190e028c0da84f1034e12342438091187e0e440738ac901b2233a048c4f109e60f944b5408b98d602241aa84f109e60244088808b187d044663580a3036a13c40d384ef09e63d8c1c88baf01ce2b240ee804d04463e7401480d900e2249436e841f0d99024663580a3036a13b427881a714d6119461f839101ce04445644033983e028c00481b509da069c279803318ea319c27b809114a60f9461b839101ce0444560409198ce022405181b509e2069c279815707ca30dc7b183911756039c560804d044600a406c807101221b8426186e9014d055e27684ef09e6297c260867b14cd00ce05184ed09de13cc24d8141087631a401980d9158a0e4461d83e514be131c2058a630b5a2982019cc690112028c0da84ed034e13bc279809101ce0e4461d8b7f07ca00cc52f83a909921d4c37580a68283126c0da84ed034e13bc2798a5114e2050427b83e5080e30ec8368924828313b42778a7109e229a4634848b131903e605181b509da13c40d38c5118aa3164626843b09ee29ac2328c330722039c0888aba8183028c1ee8c1f036a13b427881a709c613cc1ca838f01ce03e454a8c5118b2313455d8c330182036424f849d0282249c48c892309f613f41f583ed08d211ac783414189da13c420c84bb125d03e605181b5034e0e54073838f183e13cc07c8c7918d604665648051187d03e605181b5034e0e54073838f183e13b427980c10936319c5608c3701b20f9448c84bb123d030605181b5034e0e5407384ed09de13cc0608a5114e22494203826916e9030605181b5034e0e540738091072a15840d884ed0d4213bc33d86130c6617fc17580c11306289c17b8bfd01b22ab2060c4ef09e6131c53189871452101c17b8bfc812313b42778935098e19ec49c408d89362b52042c1c70e12021202ac46507ca13b427884f314b61234527405181b20f944bd8918801300240288c23183e31f41ab808d192a01545a18047024e049407880ff03122fc458681e101f22b34014809119160e3c636863318860364603804f2102) (ReplayFast.packedGroup 6 0x2dc45bd80e706ea2dd208cc54f045e046c7a4407383be106c3238119088e2dec5608c670a9e08bc016804f02ae01cc0a186a38c662ffa0abc6dd0dce1b3c3d08b290f520f9464083c518a104660ef8647170a2b24635854f045e055c37387a10f5204620abc63302ad191e3238c9b089a31e2323c45f088e320a20dc35909e213bc21c8c1f0836117c233cb99083b0b2c5fa441b970a326c1f5c2cd17d9077e0ef8c1f0746326c22c8c868747117c2298c9083bf077c0ffc453088e31d20efcc790882321a0abcc03159200ac82e414181b20f942e88920823306d40d38ac918f232641e983c5160e316463580e706e9021e043806f89e213cc0374087810e0464135814105ae1be20a0c4f109e6119a043c1df010e1d4c11780f9028200a438581ff011a13c427981570d4a1a4c2ef823f176a174c4f441ff8c6607fc3a341df85a21d1c31980870ea608bc168874708361e441ab854f03b6012c27884ef09e6077c0a282cb110e17fc3238f63047e09a44a9894d12a21c2c20e85810f321c342c383a307d5191e5d282e1057e0c5c12e8bc68837106c60f8118883713c4277835f08720b3444343eb8cf22e9a0ffc043058a233a0a0c0290e1603e42a780870ea6012c27884f3180a1e440a08f6307d607fc607843d011a077c62386330e8e191c61a41ff80521c2c07c8c050f2213cc278854f02823d8c1ab80870ea608bc0ed804b06c20f4c1e381ff188e30cc772849b186a162465b86a308363f8a1f5c119088a112461f83d1181d050607c8c050f222e941f58119087e11240a081de87d703e4602879100521c2c043875300960fac5d1843d011a077c5da86330e8e191c5d443eb974a0f445d7838f0876077a0ffcc0f187e0f441e7870b04de311a0a0c38f1745021e1f58c3507d6176434986a50bca2e940a080870a6213bc5b582290ed200a407c870b180a108433c8791187e30cc24d89f303fe08e47648747058a221a3b4c3eb174a2dac02e80870a661aa40da82cb05a2221c3a382e10472147e15f851d862e0a021f5c4f309e23d8c5a884f309e23d8c1c88ba30726077c1f580f908ae153401c83690e6a1b4c5d4804b03490fae27984f11ec60504087808d16a209ac5da437f83123f9a0a0c6930d4205041c9863682832dac08c82d7174a021c29980f9059a0b4c443874705c23b32043d08516d605044439085174a021c44e4141a10a2dac1658b6b0df209ac623404b8aca15ac2b4804b0ea64214450856b0ad2012c3a98565174a0504043c2cb05a2221c44c874680971f1c2b4856b010e221c48f85650ad615a40258ba51e6a006401480f91e1e1c2a025c04b090a01ac27884f302af3d8c1ce40878096121434986a10c7a012c24286930d4218dc2ff856b0ad21eb43c8891d01ea012c0a2802b0a3a147c2b284f109e60dfc7b18f350ed2055c02480190dba1c2c36682c3010e0c5c5cd437f8d4a06d45d282e105820afc00c83171dd608320abc56b0ad21eb43c880f50096051401581570a3a147c2b284f109e63d8c79a87690092006436e86e70d9a0b0c39e83170f662e6c1bf8093078e0faa48ec5690ad6227601480f91e221c2a025c5690ad6012c08c889d005203e4385814100860b34467c63f110d22762b4856b0096247408c488789e213cc443404b8ad215ac0ef863300951f1e1178140809715a42b581b109e21a8427987471246046402580f902820b144978f6305da02fe7648b9e809715a42b58747028615a42b58923023208dc0ef88cf06fe00bc44e85170a3a147c27684ef09e6307c3c8844b01ea0da44bb896912ea1ccc39e8735017e1bc437386d3023e01cc2c28155097e012c35987c6919f15a42b5838f119e1d1c49782d1028124be2b4856b005203e43858141058a3c445f1492385a60502467c8cf0ad215ac48e86330231247e1658140923b0b5c0a048cf8ad215ac450c02901f22a9c385489d89e213cc5498f631521226611c805d1631055e2b4856b1132046460f81570f2210f41bf48998ad215ac21f845911321e420abc5690ad6307c3c88441087600a40ab83d10e15226660280f8910f2f8c7b18b9e8f2313c42798bab1ec630da3b4cf35009201ca3a9c4f109e62ad47b18aa48e8f13c42798bfb1ec62e8237cc6f9011a04643a3875302311d1e27884f31ec61d1c5b5475396a20b345cf4747859a2f8a385c4f109e62bd2384c2391ea91c1610b822f15491be607c80ff1e2203e40148bd520ea2bc22eac31704ad0d5604c8b52828313c42798354811b03e40148009180a05045bd8ae1079a0f4c1ea8b7116ca2e142a6844306c61ccc3b1808d0baa2d6a374c09904b117562ff855d20c9050607c8009028217541ea86e918060b147888bec8dd30f4c1ea8c1d0076301463c81570a9e18cc643843d06d21cd436981a518d5175601485d5160d1b86602863317fe0b147888be88c7f03fc31f4141828203e40148aa70cbd050607c8c050052011c1e283d315f22bfc0a086330da32bb409382c501fe2baa345ca51098e298a0a0cb030876050232fcbd515e103e6014800915b603e458e854f0cbe2d241e98b2d00760d9c39a86d3166e06962a78229034919e627784f301360f0232fc26b1639191e11b879b1fba1a8a2f9c7990af917be5748e5115f117565ea83cf15e1163617f814b0df20d1a2b6c93d053e)))) (q (q (ReplayFast.packedGroup 6 0x26b2046c6a50d2613cc1e183cf18aa323c2ee808d18d101561d58141183e021c352869309e60dd402a8aff18f200a41e183cf00e6314464085dd18ce02361f285d114a901561ba8087075605042328119021e00a40468b071dca0f0c57c8afb00aa406a08cc0870282119427684f109e603e40398119079e293c5358ee514da10142e98c6e823303e4039814106ea0d8420d81191709106e2788ac9028a25ca1bac08707560dd421d8465097213b427881a7035a106c4d38191021e00a4535841d89ee2bea20dc43b08ca13b4278841b097e29aa1bac4b90756307c27681a7035a2bfc0148173021e01cc0c8837518cd0eae0a08c1f010e0f441d583c70d4a1a4c27884f307a6177420e8c6b18f2316464c85d107ca119452e441d8d4a1a4c2ee84ed09e610e4291846b18a21074633446b89e2119421d849b14da1744626443988361a9434985dd09da13bc6408c670ba213dc543441b89e213bc232843b14d10eae0a083d1078e307c018808709de13cc62a8c8718ea126c1e98ee5191e31a42e883e514c10506018808706e20e5a042cbeb05962dfa019cc1f182900c60188033010a30a4046803300622d941688140810b00c4019826b16c900ce01980870d4a1a4c27684f30756013c21c8073005602142d085490bba14743d485d10f3e295453b86e5080e01c2042c43907560e540198c1f010a2dd4168863317f90216039810f010e06d40d381ad010a039c28f83e508d60f0c0c883c51626106c64c446b8d4a1a4c2768af918a2036449384050bca11aa28fc04b09da13cc5948a5312321b3c06c840b0f322b842a7857e810b13bc27983d1078e0f4c64c8c610a46021221cc0870756013c0198c1f09da13bc2798029011a3b9421c8b9318de2c4c01683d1078e3264630852307ca2ca452f8a610e92102c3738070887300a41d58033087214761358b748873152404387a90f321b3c59483e508722b8457c8e5104ca2ba221cc3c704d62dc21d5c395183e021c27784f315820eac0148a9d07a60f441e38ee515a62b2455d8abf0ba20f9424d8a608757307c1ca8ac1010e01cc55f843915a63b942e883aa88730f4c1e783c5153a2b244d48aba87572afc0da84ed034e13cc52a8a7707ca101c55d8929078e039a060c9df13ce10144f44033806200cc319851c806708b411b803316c900c61d580c10062147a060c36101f2023421083e0806310e411680c1075615345708029006201cc07a83690e7a1bc42ac8301023d156627684ef02de15645708173170918fe18b82ea88730eac21c863304d22bb221cc63316bd03061d58c1f01822bfa1d5c3ab087200e42a6807306d21cd43698c1f00962dec0d28c66887303e460286e116f50eae21c83ab01f202343198b9318120b147888bf2875710e428f83ab04522e4a1d5c039010e153403983690e661d8c39f80f50c7e0eac1ea8b8487570f345b8849b084e14841d583a68c7f08a428fc0390a9a01cc1b487350da6012c2c044398c6610e4119851d84522d7a21cc0870872153428e83630e6a1b4c3d48b748a3b1534025803b1fbe0da221cc073088603e402184390842300c162863f17d910e62108b8483bf062c09240bf83be2eb421c802901f22b945a88043017e2ee4166863f173d02fe0d886a10c662e8417682c5017d10e60ef8bad08722ee45a882d10c662e8221cc2d716a1106e0b9894083bf077c0438371090a0e5a0efc1df15ca106c1e88bae8837077c572841b174e021c27684f307a62ed47728ba9083b13dc2e883e514c9077e20d8ba7010e00a4039841d03be2eba20ec41d079e2ed220ec02900e6021c27885a1130a307c5d58ee508ca2ea42e88a6c8837021c242837108360f0c1cb441b810e0dc4242841d15ca106c014441d878e0e5a20dc087090a0dc40398397021e2ebc27681a7035a0f1c572819102e62ea41bac4f71355077e27684f317520f9427b8a5282af017411c82e1163214cc15f82e10d5206d428e41198d5206d416b82d1059604645dc8c0b17ea017411c82e1163214cc28f411985a204641ca81418c662fe208cc2cb05a2055c0a08ba317f22f8411c85ff0231050634986a10c7a01cc04386a50d2613b427884f3183e077c1e883cf028217742328a6d149e29ac20283751751077e2b08c1f010e0b2c03986a50d2613b40ef85ff0c26106c2328c7918ce19ec27b85dd1902174453b441b89da13c45358375175e13dc5d4437589e208e40f489e282331a940da805d0231077e08784ed09e2069c0d68bed17d211940ef8be5078e06445758173136613dc5f341df89e213bc279849b14b20f945f3415785960b4435281b518022eb45f5823900ba17fc08cc2e1040a0afc18b8eea80e701cc08c8157183e0b440ef8c1517f211043198c1883bf307c22b844b0d4631d20abc11900e6055c16b8c2e82af0464039810f09e213bc2308f6706be10e420e411980e604645b284611731046608c8143983e2dea08cc07308962d92039c073072a077c1e783d10232050c22c84410282307c58b826f1955050e581826f191d050657f826f190104667ac8b7f16f6116460f8b9880e7043c04381b5034e13cc03983d1078632b40a18c1f079e3b94073815702322b845b88b9302822dd20abcaa305ae2b5a0a1c14315462a741e7826f15a5050e0878cad078606d40d3811915c2) (q (ReplayFast.packedGroup 6 0x2a9e29485271eea2a9c0754bb9838a3eca5d8ce231a960b3c6fe4bad97623872574c09715d11b5628e830b0da92ca68078ae7831e0f5a537c41b06463bba36acb230a3a2b6c11c85470d221a7c5a4827115ce254c53785610da92b9e591851d15b62d2403e8239159a08e456a85c900fa01e429685270d4e1a64348869f06122ca45d686370ac218441cb832d15ce2ee40d782791f5e11fa5dcc27d01323cb2548ce1d04da3402530c9530ba629824b5c95713d212344fa490392060a8c146829d11cd1ed654887b5054225aa28ecb230a52149c5dc8bc706922f4c2e580cb01d61ba41a480cb0a5a14ac29386910d3e2ca418386370e2a0c642b08611072e0fdc5ea818316ba138428e4bd58d320c84059833097a73dd401e80c90b920d2429685270d4e1a6435286910d3e2ca418386370f82158456a8a87072e06dc04c8ed915cd2f1e5dc8b23138a03245e380eb039a2eb6348869f16522eb431b4bc781921724071807700f614b429386a70d221a7c59486370ac218441cb833315ce02a47964bb996462b6c5488bb91205016601e8f6100b12ee61388adb0a8e1a6435286910d3e2ca418386370f8201642b0895314df2ee41368d0114de33ea5dcce1d14de378a5dace2b04da34125d8c2611bd12e8e2658aa4938b2714150828d053a26f2072c61101c92c8606586330ac60e3c5904b9b974608d4501cb9b1c81271650189db05122712034c06904112ebe661821d19992b760328adc975b18441994b2396462eae1b6839e91430374450827717452ea64ab811b13d12e9e71d82611bdd2e966fa825f1a1d2e6e1308df295a70334569470f93d20a6c494449d8a52151c6658e291736376411a856b093a1c3c2bf48a1914203743748ba3999e09846624ba184da098467e4b9f96da33425cdce2b170209b413b86e91a092c8e1b68b22971b0a7c51c840714952e0671582611bd52896098812f14492b560d58ad504f92d760b581610661240e5ae88f7050e240a5aec28b053627125a9c8d505162572545ca8b035e401a545c6a70d4a1a7c0db900505dd26e64dc8a7712822a2a5a8ca4b051228525a4d071122a0a244814a0385320a1c5014a9195221ed447b4ae58b921a9c352838d1e62005c5724b438ba63a923e2cb430f892d1675985d31d691b866cb86e11b952d0e2ec85d71b911f166d785d31b591bc637887c480b31a9c352803d010201647bf4b3f9c7208746ee4b29872a2c8e319856281af228468280d719952c8607483c707f92c361b6856295eb0b3c6ff4ae9830602da54ac04315292b960338fb71e0a09f256ec2e304150396295833302be039254ec1cb15392b6e53085d715b529865308e4095b7174c7144a9783aa14a42938f27152d2b5618e809f1f6d0c6635386a505820afc18c8103036d2b4e04c827c959b068c0c38eef04f903960e680e495773e0c2854ab78236052a55ac50b02363e0a556c6a70d4a06242f34a938a4e1a644bd8b190641039654981af01c92a9e06585ca954b3a9c78e8730953b1adc7e5873080e33d1c0384a5583a63c8a0afc2770d321a94348869f065a0ccc0af818714aa1f2254cc5290a4e3ca454bcfa90b952a560c48121003a02da37fc1bb0dfd295652a8320952714a429386a71702039432380c90b951b7e01786de95230a7c14d89da8dbf01c436f879a950f032413e4a6f843a2872530c5d91c55297606481cd01d9295608182c0945304c47dd4a1d8ad615fc3cc879f1dc21cec7738366941b2eec1b3498d8ad626324efc56b0afd25ee294852712f526a60e680e4931b00bc3e38985809a1ccc39e87351dc21b9c3698ab692f709dc104801704b125de13b825692e708746ec496b854623b21ffcf3107fd1c8e2a6872285bb13a416e4969838e3f323e1c1c71e1105760f3815c857314fc15c4551803a1f0a255c5510955258601a836692a7408469f472183821c824a6c6af1ff925062668ff28f8340ec3e0489d85162272046c4bf011924de2a68f7c926b130c7bb492f8d923c8a0fec13903f90ede26b83b6924707047e4492189ae3e6a3d9c3510f651cc635b8730923f032c781491d89de3b5248cc0bf1761233e0cf81ab01d5228606d80dd195d227614387ce91330ccc0af8320910f37946a184611ba91f1e2a6879a8f8b408c11282331999016604c805900ba1f147db82548f53063409443b5876a033c1fe47918c523ffa3b4c099012a3baa3b3c16109651d4e34f86990c0616e23a3c3c107ad1c2e32981610852135c25945998b320f0237cc063036d07f60fe82ec8de301ac118902287e302f420383f08dcb073406381b68dc3116c2308dc483eb15ac0fa46dd8dba0b2c16b8e848dbb36c41668d748d531aa416682cb1b411aa66b982d71d011a8e3518e8b05ae35ea351c2cd0596372a323c4f3019606da2e0c7810ecd156624684c91b79147e28f811d0226258228fc93f0236266a28ec3d70e221584235c5c10a8910e626983b11fde144c0cf81a3096a1a64388441b8132096a1d5c6b90c6d0dd62778ff08283075407540338882116422b8033185d02360aa808c823307040bc408d838205ea039cc651ca22f6202ac2d7059e2d6a018c087034e06b40188141183e0eac02a8b0318ea00a40878073011a06440148c8702e61a9434984ed09e626a44d589a118aa0f1463485dd080a) (ReplayFast.packedGroup 6 0xdd62948527047e090c13b8b4904b20c145db415f80b2083c06b852902be27244c6826b04ba12cc3748e750a8e0dd24e4c05901ae057c294898d007a09ac12e89c914de39c24e4c5d914de39d24c6c52b0a4e090c11f8305131a083413b827b04d609741a48a95063215be2b78d6c931b1a9c352800d002e018403280b7039e3c024bdccdb04ee33622b7c2cb1cd5057e0af80590ade2d2406b825d04d612ce107836d12f609c42a384b31c8e39d450e8e6e92f7083c2a382771cea0dd61ba89778e6a1b4c2c2415f969201640af823e8adf2d2406b80590ade0a8c15088cb04ba09ac1b685c912161a444bb8ad3201e3c6c48984051ce212ce13c84b292ef08e40fb8bc70edf0bdc482456f969209741358315847e09dc18a437586da2ac4737417d8ade2dda02cc05902fa0dd40e98aa686eb05f406b897701ae2714135817d00b2035c2a382711a4209a44bd8d1506ea0db46988a1d12a50dd613480c90b9203ac69b81d516d905fe0e680ea82fb05f402c80d704ba09ac1ba817e862302a40c1831082ff0354294852702fe172c37483e31ce20db42088e6f0eb61cd4558437580b205f406b825d04d614a40bf86e9062b39c42ec8e7482ff2ca44c6417d81ae07a402c817f01ae09ac348817d13b6075405180b31f0e3e844ca84b909a627dc0df89f30d620b6e0aa8fed201105f602c80d704d605fc34882a103aa028c0598f871f42264425c84d313ba275c4e986ad20121ef4380817d022a252a0bfc0d703d2035c02c89c502fe0b6c12e89950ede276c4fa86b7019214b435386a5015602c418a8ad51f6e2a2c0db812d1db227bc4ab8b2309163ed45dc4315816202ac051852d0d4e1a64352869101da1f0402e8ed7004e06dc1ba816313e60c544e7476f92ae038c0d0819f13ea27144ed80c904ba09ac06a85470d3e02ac3b78a871f6e0c5c17789cd164604bc398872b0dee27241b68a93203212141cf4a93809a1b7c1868e9093932c8c1868e4c8edf276c2a3897b19b60db473786df00920bfc1958a931cd90b6e2e4825d04d60a8414e8b6d13b2264435982db03820324051852d0d4e1a6435280ab01622e6c0f78ad51f6e2a2c0db89c9025a3b644a589d50916185c7c5850b13ae1e2c3b7846d082e12dc1e59034973739c44bd8e5c85b714a434f81a11ce225ec20d83171cba0bbc74189c905b60c3474b4b6d85422eaa5aecb6d19820b2c66f4b298d222f4c52a498d83a62a621efcb5d09690c460e9869114aa0324188902682ff02cc02c417d82fa064c0bf405981ae01641ef8977842209ac690826912f634521efc3df11d609ac134899512ae044c0928cf691d709ac13487c992a6176469b4665832e05e21efc6650ac21ed42958529064609ac690826904b63d1400e82c31a4a0b2c67b818d07bd19961358d2104d2199418b8d41059a3492332c52b0a5209ac690826904b6350400e82cd0586349202cc05901ad0c4634c86a50d221a7c56e87c880b307a43da8a9516521584188826b04ba19944ca89030a8e01644ab81131b92366465f8d6d131a25ec6b146658a520c8c20d8ba91ad90c4659486050f6a2a54294826b04ba0a8c1888563054625dc463431186520c8c47c841b11d61ab46b6864505961994767831096532a54294826b04ba2ca416b82cb1cee0d547464b299b9a35b4166841b062e35f2530c4cb12463cac0bf497782261f122b1c29d0546236228ec9f7132a25044f4423b9ec63cc413e40d78d22147406b823b14c23c8c0d085630daa08f431fc5290a4e1a7c02e827712ee18fc10645638d223c8c0e7836d0ac61df404d801d033e0d341eb867d0a561a64348869f0c7a12547a584b709c1298611d80d700fe298428e823b0daa2d2413b823c95cb02841ed4a618476035c03f851d14c208ea566c2a105462432530cb49047a057e0fb852b06da158c308815e89671a9c3528ad5007a2b3402d85c90a5a14a434c827d01323bbc5948027031e0f0408484b284771474348823b15ca0d3452a8903174a17244a98a610466278447b89f5080e2ed2572c9c50f6a1b544a98ba512f608cc0648adb01d61e3c591449d81420f0211dc0d70a3a1a4411d803d1e46295477c877c8477147406b803d0a5a14a43da89c501c2038c56d823b093a2a1c56a841b15162c8c501c2330432378224ecadb12f6280c11989db05fe255a11dc271007a14b42a385270d4e1a947088e0f04c2379c4bd809915aa374c0db821d0ad63b645728e070afe015c3cc82319dc207d206bc51d0a52149c348869f093a2e6c79181a101ae08ec36a827712ee096418b801705d6083206bcb9b0d2229541a689030b923bc45d2823117aa035c47b4bd584620a8c47a88ef080a2ed25d2d01f1c212e6e07487b5169208ec13b86d4893b14745d282430939236e46d811311912286151829d11e1127629386911e46295448185c904e22b6c1b6839b073e12744508acd001a12541c648a18a5225ec4508b9b11ed2e9628e824317492d265a482a105460a3447d4bc79d3e3a5c2e98e949757274420289d8974b14743da89c5019214b434f80ed175606840e68485174a0bac3c780ab016205741954ba5819203b40e68a9706da2b6c2b186f10c222c8c5d04ba380ca082a5d0c9db13ea26545d189f69647255c4ed82f913991b565d08ba48a3b2c8c28e807f0da9))) (q (q (ReplayFast.packedGroup 6 0xc662d585e086230c4418c8299050e23ea18cc31111ce0a24476431185360a7c14589bc827b04f4177402d805a17842d5802c8333271c14588f880b33f5c336402d80b206640e986a9005a1574348805903320c443518957050e257454b852b03a6032418c855f0a5e14b435386990d4a25e454c8aa700ee01ec3e0896915a612cc013821d021235920ccc3110d460164016855d11aa0a6c0cc895696530a74146894893c304cc23646a3805a157402c81990d460c443aac29d0546231a188c02d0aba1d5418848e391c626524ebc9f7053624f2477c113023626b23aac6910d3e1d5228ec51d0bb2355c1348cf48a3b33c41348d4e86230c4402c802d0aba14740cc89028a3b14741888059005a15744778a7b033227d2477c51d0b922ca41888059005a1574348869f0c7218dc24a819905e2121451288ef13ae24c4494811b0b5e24f4263908693af0a6c4e5c40713c123be0e388ef053624a408d8abb0d5e275a477c1c713d2046c55d86af0b5e27da28ec02d0aba01642e481990a391bd67b685088a3b2ca41888059005a1574348869f11de3c8c1788637092a121414e851d0dea046c45048ef96520c4402c802d0aba1a4434f81b9039e158c31c8637092a044c1788485053a1bd637a88ef0d661014285878b0dee052c097813113952ca602c802d0aba2c8e348869f16430c1c31c4af59bee097c68848e38536238a53dc29b127523be15188ee8deb0a8c47a451d838e070c47a431180b200b40e983110f620f54553431180b2074c354805903a61a44016855d0a52149c34f8af50c6e0c442e580cb15322a9c1c983cd07f90c46351802d0aba1a7c348805914aa18dc24a8a25090a074c178855f0b4214bc29685270d4e1a6435280c915322a9c03587c100ee01ec4b4831115a6009c2d783cd07aa04244dc851d07be406437a87ab14f6359410885ba94f729ec4d68a730d5e132c8044af580b22a5c01646a980fe2a62351c69100b22954183805903a600b42ae852b0a52149c35485cb01961a8a354c05903a600b42ae852b01921a8e18c81d3154e25a436e85d909671a8c35484b31c851b7636e8e2d15ea353a54bc5af152d2ab65ae8b9e952f074c297852d0d4e1a9454c8aa700ee01ec07080ab01663b5c0138fcf06612a4e5498cff04ba345a549c26904be379a514c8e30516265a38ec25f1a0112ce16782d71c050666348869f061618e20a0c3390c2e1c7416f4059833212cc02c89570532259a02cc4b3138a1ed4064802d0d22050451484b303320164035802d0aba1a4434f86390c6e12541788485053227d44f786b702622ee2545c1cd1f2d29b64f4814f132928a602c84b30f6a27140648199005a1a440a0806b0aba1a4434f8a4b038e18e431b849505e212145238a410262406437b878b0b5e29344f9c6af098e141a259c19900b201fc25989d191aa0a7c4b344b380b201fc5a485c9033201ac016855d0d221a7c31c83090c6e12541788485092e2894259829f02be24ea259c91514962e344e884b293ab134c28649d18d5e16bc526490b9e1a05320ccc2a103321ed44e280c90b920164035802d0aba1a4434f829d129605044ec8b6d0d6618e431b849505e2121451489d48eab125c31b4199833200b434885af1e360cca390c137086d05060a083d51f0d066602c806b005a1574348869f05420a8c0cc8b4912261724359890b080a18e4184863705e2241424280d71195066603f805881af04bc7dd405981ae1ed454b87210332016406b87b5019200b414c855f0aba03b41cf81cd090a1d542d78ba08eab1a4434f908a8e43035c3da8a970332035c3da802d0aba1a4434f8a4b0c7218dc17880e90b5e02cc4b38495149a267c5238a410996045484341998542035c3da8a97053a016406b87b50b9200b45b689d90b922744064855f0b6603a4076839b073e028c0dc81cd06e212144e489910f0e1e243aa86fd07ea06642d7872113b9275e2d7893c939f1adc7c48730862b04bc089831493931acc285497b8d66140a354c6a31aad0dd63548bb0862b06ec7bc814a81cb35bc12e8d5a81af016401685c9047e157c2ae86910d3e18dc1cd80cf892a3d8a02cc9c50a52149c2e5802d0abe090c11f839b070a0c24106402d8a5e0164067807f005901d64e4828d05422562016c0e50a5e035c12e826b019e035402c820f047e07bc1ba897b005a01d437387a104d608fc12e82771cea083c2a383150b090dd629780d700b208fc12180e504ba09ac067852906ea03a43748e751ce217644e4c967051225722b7cad5036d039629780d704ba09ac06780590a5601fc11f89c9019209dc0fb8d2101ca074c18c89690add03962978059019e01fc11f89c903ee039458649c98a5e035c02c80cf00fe08fc1218a9704ba09ac29485270b960dd407486e91cea39c459085d91ce60e745a8848d070226362458a6c92d3010c556463f81623b5a259c9691f7604bc08d8a1886eb074c11c8a98820f041c0db415f8d6e2ee2067c05901ae1a440af8d2106ea033c11e863f04ee06847918b48819f09ac134820f11d6254c690837500fa14a42a385270d4e1a9411c8d150ad615fc3cc879f1dc21cec25982710516172c5a4825704b22d4c1a48323019e179c471811319ed12ce134826b02fa3b9c6998391072634c47658369089e115c69e908919ed) (ReplayFast.packedGroup 6 0x318e07186468b83139c27485eb088a318c2e0842298c7139c2728661088a133a616c099004d2e5e33084ce962b336461684eb09ce32943ac873f19ce2c545cb8ce518c52e5e1e28ca904de2e5a673c3d31952337c1e38c6299bf13ac2738589074d329666f8ca4976713ac2748bb299cb02241d44ce18ba2103266fc4eb09ca336e2ec840c98530d641b68c2899b32e5c27584e5156232cc39a875b0546103a659c4eb09ca32ca66bc589075933563598508939f072c4e74cd18c1e18442354ccf8682187c3554ccd8b7e2e9a665c02d0bc92bd657a826904ba348a661ccc305ae0b346b84cc58c4a12022cec31f0b39330e6a482cf1bf532d62df812b196a09fa660c27f1dd603441054cbf80da2ab265ec45b08c2355265dc6c91f0932de0668eea996b033412d4cb395621034653c75d0e6d17e62fd85f90d5505ee0de80a502f532863288320992b1ae431e4c8f8c3618642a24c8b87023bcc0d78400990f1b1452a4c818c1e0eaa61ac61d09012e565ca8c3498fb16541e04c798aea1aaa636d039004e3dcc02e8282844b08441128e4a850b078c1424c5d86ba0d6429d852d0b620f5a62cc5fd0861315662c829f18a9316648682a1125131565668a40988f149c29885b0988706f405282da9877164c2d84031806200225d7c6c31dc52e9e36085e4852b24bc0d1812a85230a4414a4a098ab6310a0c5c18b141127fe3618ba689b3193c26c40698af201a21dbc657076d27b62e48f8e86ef139c1bb48bd916a22f420c88a893371ee46b08457087a36ea153c2a714ed252e51f899b097e28f22b9c5731295082602e8208931b1e0439b494b9d76112c6e54573889211842b982171b6d15ce22484611aa1053e4a5814f13a5081e2b982069303122c52342a7854e25e42438980854f12344c6429185220a3c1538a14852b0a544ec48ed891627ba244c48913d9086e10d88ed175d08de2ab8e42845b36046c584491b0d08ae34c869104430f44340421f8d4e1a64352869f004e27fc3654213843e084c6668cc304423322109c22b045a084c66b422b9876338210fcc47046e087c1158de0988f311c6e982231c1d311e11782151c95310e2a9854d1c8115562a785550ab63ac2104c573041130ee10b8cd4976b11e425b4b7396e611842258e9a96e73a4c2268e8e9403280465d8cbd08923302500ca0108c2112c6744a0199ce1134672429194960a44500429593ea0a544e1499d99662dcc667410383ce040a15ccbb504d634dc1348bb4837f06fc15c899c945736d42248d948233055425f811893ff0424301498994560be44c44559822a156231fc0ab0c7d25161ad8359073106fe15c81c5037e25120bcc1790cd10a4e14982ab13fd30ce2668f9297e32fc47e34c299caa15125cacb9518522902149c9ff0526285a614c293141d040e081802693ff293414b8a04921f067c28941d183a23b8a47fc9ff121e23fa480cc29120127fe4ff82970526291a614cc29055630ca4ffc9ff05562842480c901127530d647e890d052a24a2487c90f052a24c2614ca4b05262852464cc2920d6232c14a88c898670a5c5004c2992ce2354149895c9203240414a891296a31a6434f8b5082071a9c3528103020d308e0ea8f90981f15c41c64b4581960ff249fcb450bb2175c75e42b9839607040e3893e83fb07f415c4b6d97362db25d5c1a1175526764b281bb1339301e07f8ec297fb1a9c34c86a50d222ff2601c6a70d4a025604b8095036d15be35386a504ee09e42b74bef97de0a2c4784be78d4e1a945f389dd1e09300604f81b697fb3d441064bfb833e3f525f9c02500460aec2dc4ba9841a08f2282c115099a1abc246850492b306845d446a38d460a2c14f895897e33b3c81b466d880e070c052866c97df23f414d89c097db35141308d5897cf166c12b4be194960a7c49d4bdd84d609a467b49998226046c4cc4bd784ee1e3a5ead01f1a5d2f4e135825d1ad920b64168883053220f2416c29d054220b24ebc7d1054620f2471c1e503c6079c80647558eaa255a2b1c56311c522864eb829d054623e2387c8a10e1d065e35b82ff032d04e617582e9027208225dbc6af17492ec63578113099614125d5c1af01d92ea60d780ea8ccf13343334ba7892e40b25d2c1c7091a046c26380f6974316442d846658b361ba2282c1bb0a0e1e2c3c486f70dfa19940a54197838e044c5c084c91ed6065c7a6446b8b8a11aa0a4c4c9022a14147c08148973f36e421e8d9883af075c8144b9b86be0d6c23d4b8d860a3f840fb878e956b071c55a4b81891a071c08a8f831ed52dde13b82ee96bb07940f18a86967f2d7459f4b6d9db212025aec2290422398a553caa7050e0a244e94a97952e2e02376c6ed05162802390c4810e4211ea4eec09d04b1271e4e38289050e27724e3ca050532271a5a8c4b70352120a54bc26b152d23ee47d8ba68ccf199c0bccfad02f12a9e4fe829913812a663048dcc952f39c412e8e2a94c3190c3cbc797201125ce530828712e529865008299138526f64de8299050e25624dec9490512252a4b9c28913b125a6089899291f709741358e7291db08a41088cd68283190c0a048e791ce38a41088e5a91cf08a44b9421b846a086c1138de08dab348436a46ed92261aa614489008d47232414488ca89b313647cf466d8226298206fc6ed01bd)) (q (ReplayFast.packedGroup 6 0xd9c001803507522bda2f9cb150a9611242f9848509d613941b884710e821734206875b0e6a0d9c3cd80351a791d0658a854b089217cc23080490e82358c56c8c41020214e421984d50b611d0658a8461009234fc59985b10202135421945f395fa358c627440f8dae018c021840f08272bbc6088b970e9a1d043ad8a59155e0e4c67a440f962a152c6b68362875f2bcc6b18c3080c7010c36b8b150a9613ac2728063075e2de41b143af962a1b5c021806309d613a45778413181a0e4c5578a590eb21d8c6538c1308e2293c5c5406387920ebc60d84451826117c595810115de13ac27484e501b6103c3ac86cf176630342389049086614cc1d883931236296c0ea80e700c60e321d7c54b08b62c1401a83670e661cd4367875b176635ec1c98c3c80871b5c58a80430be60f241d78751182e116c64247518a9631cc2288c1a8be7152c1ec8a9b18e62bbc6088b970ea21d343bb87410eb6335c5d98a5908b210fc6068aaf1656304c01f8edb09ae137469740438a960f541e6877118e6306c22885f300862b8c5b147718a9613ac2738c1718a6321422d8b8b06c63e54399873f0752024c04183ed179517ce2a584eb09ca31cc66b8c1118361dc43ba873f0eba1e04049840f0be62f0c06a816f1ddd0ebe36b8b150a960ebc60b8b0101b632921d7c6d7162a152c6398cd715de0ebc3ba4a9b982e2c046b18c528daf1b5c56883d3078a2a6c5808c53172e1d343a0875b14b22b0c1c88cda95372c443ac86cf0e7e2ae45cb8a9a95730e542748d7115712c461ca8b110e9a1d0454d8a59071e2ecc5594a9b872a13a454d904d071e2bca588c395162135ee5828a59158d2c465888a59172e2ae2588c4eb09ca2c4454d4d71a09a0e3c6184a5989d613946b8449189d6139c27484e508361ba47ca8eed14b2124452f4ad18dae323427584e5072a2b441c78c4517661d0c3ae8b1181ba103a36bcb1509d613946bd86d708a2325c1e883c31622317c5cb874d0e821d6c5d9840f188a03641c88ad09af70f4c1e783c5162a13ac27286d708a22c1462b8b970e9a1d043ad8bb3081e30f406c8391158d1b5e27584e50dae335a6bac6c30a1935ce59e845919092cee228845f167516562ca85449ae303642074ca9874232a26b6c4eb09ca2de26b1c035172e1d2c1b34d3f88aa1184224858e9a7b2bcc54d8393160134ce57b8c57189e062c599458f8a7216546278c3118a64124599441397661d0c1d7c75d09d613942ec80db0825024e27584e70126163c1d74d2f89d6139c27484e514fa0e0452f417f815205fa692c22f0ba213ac272840d0ec21e7c2c24cdf89d6139466f840d0eb61d32690c4eb09d2139452d85bd0bbb1b042ee4d178d82187431b4cdb976630e22f9c4e709ca17ca66bc4e909ca123a2f9c45109a1108e2b48bb30d9e17ca024c36d0091069639f8cd68093108c0248cdb034a0f2460841a596c606946104cdb8846012427584e5184e336c68b87590bae103268bc73f19be33c61e58c1099b70124613874515dd2b8e16b8b2a8e8b09bc5b14423809230840248b15183613ac27484e50846305c228848f0daf1dd43ae8cda8847306c27584e709d2139436b8c130bd611142118ae30ec91b5e60d86d719ee14ac27584e90e8a2ecc6068471149e10c23a2c52b0a8e309c1e68aef09ce13943a2878309a205cc6788b2a99ef2d8c0d28c1099eb2ecc60641a589d6139c27285d9081a1d643b0873f0f3e0e9c28c81a48daf14ac60d8b6308be2cac8248c0d0ad21b5a678c52b209230342b48b630daf2ecc36787990349151e27584e50ba217042068c130eb21d7c367878317660dec606845f08a22cac8248c1680932c5402486d70a8d339627584e907ae293e1d88a4e99c313ac2728ce08a8f151c27584e515be2de639a8ae38eb6336a56fcab106c6116c5c146d780922c54295854719ca1b5c01a8c7319b20d9c39986cf0e7e2ecc5cb8b7916d22dbc5be84ad08e210c236bcb150a8e2b7c2248ca70dae1ce41b14adf99ca2b7c1ea8ae299cf1d0c367874f0e660ea4001836695c72c540248ce515be12e4295854709d613a42728ce7176631cc57184611dfa1cd43ad840d0ba231fc6468c4508e210c4674c4d314d531ce27484e508aa0d8c7e2848e95c714ac2a384eb09ca2b8c1b187350eb631ca673c54709d6139c27287430d9e1d743a78733081a0d9c2e88003075232a2571c52b09d613945718c73881a174463f8b47191a41246224ae38a56151c27584e70eb21d6c39f873506ce000c1d48c7315c60f2c6279049186133960248cb38bb232ca5cbc4eb09ce3392024cb1500922e5a639c3cb1665310657e8ad915e641245804b978a8e2b2c5cb8c9308b603746524b978a8e00bc66c8c7b0a562c2c7af8b4108c22e2a585c4eb09ce12b462d879b0e661cfc66f83a9193e02241ea8b0a8093012458a4b8b89d6139c27484e514a229a4538838109220e5a571c45508b632146398ae318a50dee27384e5172d01265c58ab10e661b3c27584e905ae2d04673804900be0dec6204ce78a8e00ec66c8c7b007e2ac439c87830e661cfc27384e519ce324c22d84d102de3b6a673c52f0a5a14ac27584e7007e04047af8027095a020c1d48c5a99b311241b48f3b194d32a664b8b110796317a653c4e709d217ac2114ca589d613942078ca706c5) (ReplayFast.packedGroup 6 0x139c27284e914fa00bc1c489b302360e64542891d20822a341c543998cba13a40e884e5027600bc08d83891366139c53e83990c2617ec4904399805e13a427285610aba348454185d7184e2d1c820818d18fe110c64b438989d213941c48a45067a04540b786050d12066c0ca8687024a0e2c0d48a84871713a427288af1162139c53e84e30c9e334466786ab144618ac17b8b24871304540b784e909ca22bc45884e714fa1a24271819b032a1a1c1c48a850c9e334409282ff151a2c9431586aa83a304ec27384e9092e143421c81d109b62a021c4c605035104ee09d81af0c3a125477943858d2e11dc1d743839312292a0d4c4cd1fd230ca09dc495005e04ec7ed81a90bfa0e041da41a98d3e0e04390416986ba15742ca413b9da21a6409d81a907622ed41fe413b8d3e3bca024c6910d1e322a021c5330a6e0e2c200402f80861b0c017804313aa04ea021c02f00862c540b48399071213a4272838500920e2401784e909ca0efa024c389027600bc02484e909ca0d7c209838909d213941c24169871204ec017804909d213940b48383070a0d6427484e5082729ac21488a308010e0e017804302d20e0c58a43bf876a29aa1c2c38114d50e0e27484e5191231ec65387650ee6123a0b4c3bf162a0124017813b07120e0c0218169191211645a0416987620d6427484e5008e0404209847107020e144578027031605a2209c101008e135c09443bf962a010c1df802f008632221c1c38902760e0c2e283b107f50e2627584e5008600bc09d84830712294c58a8c8918b6114464983cf09aa327c53385a319bd0efe21f8c7a871313ac2728a530906104c27584e51122223c2748a5b027600bc0218049162a32241ce843f07120e1c63d842b085212b42a283bf004e011c59d8d72890700bc209839e88fb187423f4413962a010c017813b082613ac2728a5307330e64644441389d613940208c8914a6114422c843f19262d0463d84d71db5100623583fb08020ef40d78cc50a890ebe0d583f9096d04ee01784eb09ce13a4272813b075e29f452f8d2f076b11f423d81af0d3e10021d7c02f09ce13a41d78413076a2a02209c61d005e04ec23f81a1175d0ebe01783b2827700bc27384e902760ebc20983b31501104e017813b075e0ed636181d18e2a13a42738a430d121a1c286902d03a212e449689b1076a1c043de8669055616842f08a7e876b139c274897d033606546198a68875f00bc09d8b1509d6139c1d7838114a20ed43048a62876b00bc09d83b38d7a136c28643af975e068461a439988aa308209dc4e509ce29c40178049162a139427384eb14be34bc8098a1309d229f43c88a2711720d7c1da83af035e041476c813b080210dc1b78bfd07323b0401f89f103e235721d7ccc51de61a7c31083fb07661512017c4e709d2139424b802f092a29f2031c3fb07fa1a7c0d78482805f018c0218b1508260ebc01783fb07fa1a640d584b6875f018c20983af08e2135426743af875e010c58a838f07263084565855708b62c2c64944cf875e125c58a84e909ca12543048a848923193c25b447187f60ff434c8fe4884705ac7d84413892e103e27484e509d6125452d440d89aa12ba1d7c49700c601241d784eb09ce139452988a314e222941c083a716a210a423543af892e13a42728a6a874f0fec3888471071606ac0c584b686f72d441fd418b8ca6195c2a2406389d613a427280630762125424b8a5a8127032c2004063892a139c27284e9092e29f2017c38f07262b2c6108c7b005e155c66c404381260dec58a804300c6062c5778cf10ba2337a0c5c093162a010c03187448127062c1c7809286f7062c049838f162a010c0318c1b162a010c03185c11826151c3008bdf059a2d8a0c5cb150086018c2e884eb09ca0dec0c58c0c86f7010c2e88093162a152c27584e5072a10343ac86cf17662acc6928b6881272c5402180630ba213ac272809319be0dec1d383af03172ecc0c58742875f30341e18c3086f7174427584e5081a1d643af86cf0f062ecc1bd845118710e9e2a584231879062e3ae840c81272c5402180630ba2152c27584e5012610343af877719ae11440c58391074e2b1c6928b82874f2c5402185d1012613ac272840d00c6337c3af877703160f441e18b6f04de2bda0c5ccd708b2114460d90891655024e58a804300c6305c2a58391158634945be40638ba2152c6708cdf18e61d643ad86cf0e6a2ecc77e83631e6e1e6c22d8449006a34f469983cb15bd010e58a854b0dae010c6138c73191a018c22d84610892325c5a38c7f012611c46228bb30d9e0ebc3998c5f06ce00d46544093820210cc256818b07b5018e2a58c2718e6323427484e506c61ccc36787631766329c6228c7f08e2018c6748ce480c7139c2748a6880871b5c031804301260f3467b4093879a0f542428b150a96012427584e709ca103c1b187330e721cd436787630f061d6c5d98ca7081a17340498c57099e19742d8858f05ae2dba049c4eb09ca2c542a5840f06c61cd43ad840d0b9a1ce43c187330e7e012427383a70126161c24885b1179a1974267440f8a96116c230844918ae2cf463b83af176630f48248539072612445638bcd0f361d2c04943af89d6139c673406380861b5c58a854b09d6139c03183d9081e104c2f983af17661d0c367874f0e66))))) (q (q (q (ReplayFast.packedGroup 6 0x10546f984ff0a02165c050809d09b20fa41f3812b00a604846ab40538baa380c0778b8703ba05c407986cd00a607cc0ce824682570a0c09583c9805a2e82123cb870baa095c701830f056617d41234089875a0874290839109f2343401a83650e661cf4077835100be0d6c078801d079208740ee825f1be60fb438d830f062e380c2a381f30112002a2a3c2b3096617a42ae86cb0a310f2600e867f1a1a083c0c6808104be0ccc6f98f750e35022604483c909b10eb61c884f90a420e4c1d68b3e8a6f42246ef45198b2e157433d8ba70b610eb66f0854d06c61cd43ad86d30e721e9439e86eb0e661cfc47385d9169a00bc2d0829b0822105427a84ff09ee377c33f83d5079233ec26c803501120f9c053816f075a37945558331084613821d6c57d0a32146c2b383ad14c21832290c39109f2239c1c98b3f0452084455887350eb60a7414d8269082a344c27b83d51cc911ae2cb846a89f313e46ea821d1c3513e611482111ca5136626c82290422395a26cce27043a375a268c21d1a1910b61ad8387026e10b2267c54d143910b623f842d0a8912c61128dd3043a383a247c6bb0bc90896114822482d317f40b444839d66277c72c44778e2a27d2236c0db1a7111ae1f68257013a0a0a22cc9ff010110e62de8c0e8853032414144138b2e106a207c5ad0d76178a09ec6290279100627c87c686f70dec70f43eb8562400c38c8ff686830d047b143dd9e8e16021dfc5fd095a10da16dc4c505b50ef629485390c250ede2fe8612876b00c42fc43a781922a2a14ac3a7119a0a5414d894e852b0e9c4668807100a0ed44bc82950516256a14ad029034e0c2c362833d0b7e178c14a85ab0b4e07ec64785450bf218e21dac3a7054623321d4cb1d00aa2e621d3c3a912f20a741d343af8a9a393a103c2070bc90ea665d895b050e0e9e815894e873303245438eeb036e171c5d1438b84aa02746004389860e187c31e422d96e608b21c2c3d918fa0f821bdccc31cfa0b2c6cd42378a9a08da1bcc05f02b611e40db436b85062712142c1e505090d0677d869c820f0d0409a8107067f187c17542478be21e52003c007067e091c7a28b9d07b5091e0038c2504c22f02003cb6120c630ac003833f0682400482f420384063704756844b1d6d080e5cf845708823aa20e8c51b0afa14843cf879d0e761e8c1b186070b4906ce5c2820303a2091c0d98ac906d630742ad86a5036a13c427990110506089c7b18c3f009e1b7c06e8c6a836706cc1bc8c3f0062002410b90850aca0dac60e803b0e450de60d980310012085c025836b183a156c55887330e6a3b84369817d051a15fa1b5c1d107a6080a0d9c1b3048f09745e7420384d22c1a0d9cc9b03a2165c1348b070366106a0e8c26b193106ce18b83ea80b31abc02c41a9835235fc2248d76835311842258e868337255c0898994832b1b242ef413b83423c8a031c6850d06106423684a90ef61db2024c3430b8e1aaa021c5b90bc900be0178497009100be0248043005e181434484eb09ce066c0ca868700c604ec0d98a6314a213744d181a912d906ce26d8048827735d4024406380921b0c4ea404989d21394275804314b6125430e8063134a00bc3028689033606543438a530092320453381a912dd012627584e50086294c2748a5b0c3a04ec1c38063134a0124448888f005e181434484e303360654343854512de04540928a8d168206a4533864b0c9a164453285d1168d04ee02180630276103c27284eb09d2296c4b789a5111e139c52f861d186a04dc52981151ef62cbc1ce8b4100822ecc5b6874301060ee43a783a91665062e362863c8277139402184eb09d2296c24a839680c7010c27584e709ca297c26b802f008613ac27384e514be13a452d804900c6223c448818b07320edc2a2862506de0e1c24a8b6d077204ec1ee418b876e0e6402280ad1db21254614406380c600bc02184eb09ce139452f804907c204ee1cc906480c7018c13584e502de139c5c18b6303122c6c22e803909a226341b5406389ca13ac021888f005e139c52f8399009222441db854500c613ac27280b5015a139c52f83b702c2224444784e914b62e441e68f9f09623e542158a2f04b6009c5aa8203048e281a031c02f008613ac27384e514be0e640248891111e0edc2a28063079a136430940638086309c2b284e909ca13ac52d8ab1070e1ccc62286cf06f1012601785610aba012464f8c2719662e42024c5d7008600bc2ae84eb09ca178453240438316010c024813b00c6010c346802f0c0a1a240cd81950d0e13a42728fef124219d44d98a8514d606a44bf418b808618bc017413b8872018e021813b09ce13a427286c314f9010e01783af008617f40c5838100c5062e0e8838909ce13941d88a7080870ebc0e8838909ca0efc0c58043114606cc23583b1074d06ce27281d1071200bc1da83bf0aba3bd453b83b1005e15742b084b90c0a1a240cd819509ca135c26a83db135629e4051838a80870ebc01780430ac23f4a021c3af077e062c0e8838909c61394451804283170d7c1ae835b06f5010e23580430802062c2a283bd0e2206cc1c286aa877f07441c484e709ca29c21dac4e7071213940e88a71075e0ec41c08470875f074427484e5071229aa1ccc5fb0bfa1d9a1c5cfed1e790e260e8813b09d213944bf813b03a2) (q (ReplayFast.packedGroup 6 0xd920b2c35b00be01f45e28027072618ec11e823300fe0e44308816506a10d96270900f07c10d461ad8f630c3a3b6423f842b061f13843a341659e7e0d6c1c0830f07ae3bb4270905702ca3b5c25b8435067d0c3e31d81ef006207641fb83f90762041c270905707c23bbc77542338726017c1ad823300fa2f1411e85791e6a18ec81486c503460e2431e90570d3e187430c83ff1dd63d8c0508f65004e18440e781250342067c1988317021a0ec421842f385e617645a142f39d46175c75842b3952a23aa130ce9d04d6382a123c769201d08ce643805f043e000c0088080843f0e4c34e81df8d8a0e22003c00705ee0bcc4b341a59202232424588fe82e30e0477d83e107b612b424e4141821200be07880ea800f257c17f8a1a800b000c0058391072600bc003800502e22582002c00712ee0d9c01c8141000a38ec6ac843d020238d2002c039000a00740d2843d08aa077c0808d431ab628742fe827104e6351412c8529083d086603f895683bf35440ef8d06834b0d446ee8d091aa615ac08080ff0afe38bc70087990bee1c342c483cb1c4905060a08d531c6e04047ab4141887a113c71881011aa9001e70e8e1704da34040038e1908a63d5c0808d48800f2d94003801d0efa15440c78d49201e110407081091c2900be0058391028200bc0d2826d1c3906961b1817184da1cd46f186d313bd05067098dd906c615ac5dd402f800600742f0800b07220e4c4bb83631c3a385c6ea8d010ad615fc3cf876104c237a40178e1909ee10540a0859f07ad050606a829f201e106c8178323149500be00e89e900fe063c8074003801600bc0a0854d02e2176410f826b04da08cc1b1800b005e05040b8821f04da153413585d90432113c0018d0b1bbe03c450e82731be1000e0a0821908aa115c21e8171043e002c017854d0bb209ac13682331e6e000c1238cfb1a22341c675856b077e40fc2bf8d03093206943cc42478282086422b821f04d603c413090531a8908ce39a86d304c215fc2b58cfb01e2373a10fc02f02e217640a0854d0016087c6f1856b0afe1e7c39d89611a1e03c46fa82731439087e01781710bb205042a6800b15621cd4369826904ba15fc2b58d1501e2391a0b8c02f02821534005821f1c5639742b581710afe09a411987c882e31e7c39d8171046703c454b421f8a9a002c2e9826b1bb215ac2bf879f0e7609846f580f112c2341210cc393127e00bc0a082191c7609a469d80f111f508662a6800b072609ac1368ddd1a12287413980f11bdd07ce04089ff12d507462ba861d071906761c8818b81e22b920b8c54d12c234da0a0c391028205c473780f11a6209a470e41718722050412e8e1c82830e44135826d175a0e4468080f183ca017c1ad803d185900be4a9802f00be0d6c01e8141004e07940784141813203c613580ef84ba39d205fc46d1d65014e46a82f705fe241c48a861f031500be720805f06b609844a98df3007a0502005c3910726083c0298b3f11ce13e4053802f017e0844077800b01e1050604c81e5004d03c62eb85e100be0d6c453870f00f6009c0558952801700740788011072213e40a0803911ce014c0538a0907262cfc01780bf042203bc1b187350eb61cf40ee85d706a21784107805f0102035420a841109ea0f8c153813708fa042c215813d14e628840f881f3141e002c06483a50506166426c4141872213e44738053014e28241c98b3f005e02fc10880ef06c61cd43ad87330ec62e2400485d70bc2083c02f835b1aae00fc04080d5082a13d40a08e3302e203fc701904708c60a9a0b8cd57114e048c013903302fd050601f835b02023b6c45382a7039a40cc1bc40ef887a115c71990451aad02fe0178053014e09ac6f0402f845208741c884f907262cfc0178457089e14dc6a1402f872213e44738053014e28241b187350da6175c017851b0af900be1c884f911ce014c0538a0906c61cdc3d187350eb61ccc3b180ef043a08a41c98b3f02e2379400080bf0466175c017805f06b60a6c1368261082a104467d8dcf09fe13dc01e809903ca377c013877d0cfa063c0788eef07960cc407084d9061e0c5c084858907ce37446ed85a5056610940a0842682e3087400080bf0452175c02f835b08aa07441b187390e6a1e94369875b095618342be8ddf0cba159414d826d04c2104467d8dcf07c600f40c7809903ca0e347778331004e1df409b80e11f9d029e053821d0452378a053ce410422399a04ec61f05dd014e1c8839300a62cfc27c843d089e115404e821d042238cc71f8aab1c85027604e82291cbe39945558e68813b37946ed8aab1bbd0226360804280a7083c1c9805f167e239c29083ad043208742588053007a02246f98273053a3dfc04080e307aa0d6c71f850f09ee21644b98a15069602ac18c85a70bca009c34f842d087102261ad805f007a079404c8027082640445c480090efa0c5c2a8808902560a0c33d802d043d0226209831701124042029c3ad043a14841c884f911ce0e4c59f8d0d006a036c1b287350eb6014c71f84f7053a1052029c3ad043a1484686825f1be6079433f8053001e00fc1f6871b062e04ac044c2790a3212ca029c3ad043a1484473839109f2343401a83650e661cf4375867f0e6a1d6c06d8351005e0e4c59f805f06b602240138083014e0a7412f816f0822) (ReplayFast.packedGroup 6 0xc00e835b0726078c34e82e5013600bc7c683ed02c606dc0e680e303aa0e44029409b8b22165c7c64053803a0e0434e8efb085631f417281e3085a15741d584e107b1004603f869d05ca01a403d805f0af23cd40f1800307260d6c01380df005e3e343b480a107fe3dd4008402f8d2216fc0168ba1012e18da008c39300fe1a7477d806906b6017c03d81e3004e15e4178800301923cd482c806b1f1a0914127814103aa0734017805300220a6415086b714da255a008c011053a1acc0a78990802316841ad899f12ce28b404d8a4d1482004433f855881371abc2658bf080a7014c525829d13b1014e14c82a113e900be7c286bb065d0046013817f024500162ce834b0d55000e02f800500a60ae401e808100a62a5c15c80f1000a00441a1802f07260324071800303de15e456e87af036e04240b18ff50681014e0028011068600bc1a885e10726017c1ad805300f60324001857915ba026c1c085c91fea1c447a080a1004e058c6318f7518463b2c4a985d901f60a644b38981149503ee10c88ed13e9026e00880530192000c2bc802f000a2b7403d83510722017c1ad809b004e062c7c686d501c6300a06fc2530b863e3204dc0050726004402980c900060d047b1805f0af23cd4017870906860e4408480e30daa05c42cf83da800700441a8839300be000c7fc82830d3e303c2e1802d0859014e002805f00a600f404040538726178400287b50e2a00bc4a985d900a615e4183870880a700442f0800b1ff227d44e588f6800b00bc1858393072200bc008807f0472000c0298ff905e217841b880df07260e44017801100fe08e40018053041e09c404d8953000a09a41358d31143a345206fc01d00d6028c807877d031e143c1eb83a101be24ec46a89150d6e03ec5dc8131025e24c4080890681bf0a7c4b38a391496027405e840701be0fc207dc93b11aa12344944053803a2b6c49f82f311d6403c0c487c508ae0c2c5664011805e17841c980530016004407d807f06162d2207dc5e101f60a344e28715138503ee49f828d1652025624689c0802300bc02980030022002c2f0805f020e020404a89ff13e902561c985e1005e014c005810712ae03ec04a89cd05e20dc4035813513de122c0824135805e014c00585e1020e025402f800307260c34278801101020cf40e98137021207cc0708eca820f00bc18585e100fe2d22082c6170262242c237409d838a071c0e1893b0e2a245204ac02f06120e4c01780530006002c2f0805f12ae025404e4101827a042c77d409d826a187c04e82ef0262042c77d89ee81f707140e3847713b5027600882f100d60c1c22c89db02be0a4204ac957026a004404e810b1df627bc245845913e9014e11c8068805f00bc029807f0466178462a405380a603ec1c983910c7600bc03e807f06d607bc018816504660d442f0805f06b62d243b48027201e040435c8095070204dc2158ae7077a0f0204ac5791ec60ffc7cc83cb18b20252080c63b03de00c42bc905902ca18f42fc861d1ec60ffc7cc83cb08620256101826b0b75014e5ea802f072601fc083836b0466178404a86c300a6001c0fb8b94812b18ec0f7803102ca3cfc667800680a708cc1c98165005e01fc03e810700a60d6c02f8351004e02541b585e1169207dc0ae8382812b1784464819d196d014e07d8393072200bc03e807f020e0dac119835100be0d6c04a815b00a6042c082833f020105762468eca820317840038bd480a718ec08381ef006205943028f3f0bc204dc08090571192187c6678135192a1b0c19f8901034a0ad4130805305fe0a4c5168645129a2902080c1370c7607bc018857920b205942f081f71e6204042fc86c302b904060b28eeb026e178408081a1175e05760ae8a21148225e415382f904c105760ae82028567385c717844b1aa50576135826d1d96341c21e8d00812b03ec1c9863b005e0dac0f780310af241640b28f3f012a2ebc361819f0342068c31e85f9199e143430e905707fe3bac5ac8101821a0c5c15f40fb805e01f41c9863b06d607bc0189059024a049c08080ff01f604dc19f8f6320ae034c07e410795b62f1c16882b30f8900be11985e106ca0dac34e8069072618ec0f7803102ca017c04080c91f1a05740e68107005d05761b580690726059402f8081019218ec0f780311e7e1a7466786c302b90dae11e839302ca08cc2f0836b046608f4001801100be02042f080c9138905760ae835183c6008c001415d8726059404a835106f205741c98165012a08cc2f0836a826f04dc23e415d8726059411985e106b601a434e8eeb0b3e1ed412d807b02ba3b5c19f43798726059404a835104660de42f0857906d50de61c981650e2208cc2f0836b00be0e341c9835b0d3a0d0477f810b004e0d9603d87b486a30e441ad800f003a000c2bc80690f761da45728eea82cb1a7c348863c812b0e4c31d823d03de00c42bc9059046601fc0ec8bc51e7e0e441ad8165012a1ae404b863d07761a7c30f861d07fe415a0b2c23d0af22f141c98f3f0c760d6c0b28529077a1ae431e861f0c3a415c4f68f62813715545048e1d0a92386a04bc60f0c22151204ac01d06a2026c04a809707ae138425b847920d10d461f083db077213820b2c23d0af22f1403f807d07260e4402f835b004e05942a28c8f190207f41a890571f32))) (q (ReplayFast.packedGroup 6 0x184c00a820f004a3d741488127197d093e16c801b0a6a0a4c105824f10210a4e1858ccd1042008429d8015069a207c359829310460c9433f825b016e1b52149c34d103e1fdc09782f7174a2072127cf5d043504861198069023214b4010853b0242093c3fb818f0646096c36a8cbb0b610a46151880c849f048419487f68243077c12782911eba048418382928243005401283290242204403683011972332416b867d19c50a4e1948816849f077c1488f5d049e21bc41f81e900da0c041838cc885232e341128816849f077c7ae824f00da20444158307039e24bc4eb424f8a5a008429d829b102220ac0e78307125e063c19185b1107a096c2d1899c846701a4119824e84c3122c7dd42538b620f6a127ccbb02de008400a80b70a5a14ec2d8824586b20d741ed423380d204640b78021002a02dc010853b046505de383817684070d6c1af812f026221a458488b083bf077c3f78cbb040613743e64203804214ec00a816f016e080c3fa8233864a19fc12d86d4840700540b787f30a7e0094296853b0cba168c2d887e70252184c08e8a9883bf077c010853b002a02dc101825b0daa19fc198420383be0d7c1ae842309ea0c9427041df83be073c29d90290a86080c1918cb48407137c29680210a760c8c2d8825b031e1b520efc1cf1e49046603482030231075e7ae85430435046666681610fca1fcc3d887ef080a075c3ec81df090a1f9c3e5821912f61e2437e8f25033e073c7fd87cd0fd6045408c41df83ae077c3ec41d782c21f943f981d70f961f443d887ef025e0bec3e586b3080a071c119815d06520c8c3f587f50fba192425e901c84671f2c3e68b810fcd075e3f981610fca40a40eb81b9033e073c3e587ef1ff61f3435984050fd6055425f81130de9086626484bb0f9a05743f5420380d2080c11982250a760c1c1918543196a0862119c1cf204908960e79028843f101c205889484330a6c4eb41d586ba0d7c5a741cb8396133426588a483972074263881e80d301a42df81d482f71dfc38181ca82d3125430e8b9a80d307543f0816110ea0d641ae821910fe101c0bd83d7039216842d688850d5e05a43c487ab00d220640ae901510f501a6265806882d3248c818816882f7058443a87e103aa086443f8407039212e410f85a10b5a221435785090f121eac034881909ae402443d406983921abc28487890dfa0d741af817b188601a40a8887b0c8212da10fc5dd03a908663f086c70432178c26d888509a621ec3218fc31032055443b84b9004a0d6400a85a107aa02940bd86fb0e021de43de84a90cd6048c226844919dd08667e1820380420d6400a835d016e0f620f9c11d0c12199a0eac1c30fc1072e619880083870a8c44141a5892e0eca0cec497072d062e30e8493173505fe1ae835f0c9e10320b0c5c902c105c64388643084621ea0b4c87b02ba20620b0c35b06ba034c201415f8b7a0fea0aec1611ff5053e3f0828b1095050614f82890fa904061ad835d017602f4080413d9f86317209ac35b06be04bc09888671612226a080c8891dd22142078c3070c3e0bac0d08f248197125468b40bf8aba03c204ec1d31e4902560e381cb12cd01a626581c11e65017e1128a0309610046008821109a10046689822919f5002e661837a8007027436085e50b7e0e4c001871513fe0c42001c06900060e4c04e86c10bca1a7c31b855d0b220d6c008800b00be10e42df8837138604f414580cb11e901a605f80030726027436085e50d3e18dc1ad8011001616b402f84390b7e17341c880690aba184c0808541019611f2034c16505e20204080803d08fa04b409a8069051602544a440bf80060e4c04e86c10bca1a7c31b855d0b220d6c008800b02ca16b402f843905e216f42df80bf027a04b40658141026b04d44634141880e0a2c4df413591f22edc47840cb80f625640558ed8817f1504309409d817e271405f809d00060e4c02f890303a619ec1d5869f0196074205fc09d0022000c1c9805f1ff2074433d83aa813b004405f809d0f6a000c064812a817f271404ec01100060e4c19e86c5013a04d405f413d86b60e1c830847c817f240c623812b017e3cc209bc8f50a0a236209ac13500050276001809d026b311c842409d80be000c0e986c5026a04f419e809d026d04f634f8575071a032e0658fa2826f000c1c986c50c6e15742d8413580060cf41c986c509e202fe30e86370aba16c404ec5910b261aaa034c0bf1a6a3a842a68035193a120a008c01100d20274207821f0f6902760348ccd00be0044040803d1ed2000c1c98135026e1ed438a85a111420a6c4ab809d13e904de3da87150b42235449e893b013b027438780e38c121234071413585460a74463851d020f046c38741018aba0eda07dcdc31aa60b346bc40f18d9615142cb8eea81c7131c02c40df91de04744a3409b9b56036c679402f93ea27a44ab8559132900461ad805f03c641642bc8f3500f601fc34e80690192014c0018393002200bc0e98a551eea1a441e68f8d1dda05041a0405382b607340db80eb01523b5a017c01100fe1a741c983330c3e3252008c00300fe01a404d80c90d3a017c2bc8f3520b2078c1c9835b1e5e2b741728011003a00bc7c683ed02c606dc0e981cd00a60ffc092810d02d20eac199405380be15e479a807f15ba01a406490590022) (q (ReplayFast.packedGroup 6 0xd7c0938a01106104d6031817b029a052c08d883100da1f9a05cc35b06be2c240dc88b5101a04c40c5883d02fe04d403184971152230435b82a517021fcc41081cd1f2e06bc0648f71017106e60c5817f199a3dc402f819d8512209a0c5c17f0316077c30f8fbf0281062e0bf811500fe0a7c3f9417f80421b1430f853f004a18e405d853f0a5a089c309413582f6018c09e8e790a7e0094161813506b60d7c584817b00c63a641ae8423117904d630f8bbc80c7018c0ef813480c7018c3e5817f101a0a2c66687fe82eb0d641ad819c826b04d40a4c35906b63d741cd4135826a018c17e87fa826b0bc46438020822b0d641ad839a80c7018c1788c8705fe008205dc2c301e1018e03182ff00d1018e09a8f5d00c60bc417f80210d8a3c8c1a681b90346073c05d86c5003614d41c48ba8817707ac035835b06ba12541fe817502921f743f487ef0f9a02ec0a984e90262132408a8fea829305ec145885b10a620540a4884c82eb214414587e6829304c42038148826b0bc412181350fa205d414f806882eb0a2c4134135841e0c0c7ae80691ee2086a031c2ff00c5048e36184970c7902ee3ea80c30fc902e630f82ec80c700841918123103a0d7c1ae842306b601a401082f1044e0c8c0918233161206f40dd8113190e04d40aa80b900c6218c3fa833b0176029436c86fb02e904d642b828b0fd502e60dd8155098a402c37d813503161f9c05c86d884670bdc433412385e2089c01086c50a7e14b430981230c3e18e2091c2f70a7e009416082270a5a184c00a812310de205c30481151afe0b146ad4227864a00820c5c3350676062a108c41913c1077e1ac835b03bd08063578ea71e3e40220f9c35906b636842248d8c83db0d6c1ae835f1b4636a41f28d9c83d70cdc19d884683971f2c0c98802838735146b382cd1add06f627484e71159018e1ad835f026204bc031410186b60d7c4218b0910a502e605c810082ff0aac14b80690ffd05ee242817682db402c100901682bf089c1088cd282b309741348d1c827b0d641ad815903d607a40f682cb059a05b40bd815f0cfa364c6cf813d1b7e1284825417b804a00543d48dc282db0564165816d06b20d741af8d931b4a36cc0bf8dbc82db0054012812682b30d7c71785f703c2009400a815902da38f416787a91aa505b60b6835b1c420d7471283591c2e14b429d834f02be19f46a98e390a9a15a449b87330e6a1c3436985890afa328c71d415982da38dc0ac817a831701a4428417f8936110c0bdc35d06be227c0ea8ffb02ba12bc455819f0d1a14440e5413d8a7e14b4309813c82ef0d640b8c35b072d05b60128359002a0d7c7ab82b30252063471b415f804a00543d4415986ba0d7c712849b1c5d04f61ac835f1ac23abc08ccdc308963ae2031c86f161222da010c18b10fe13940af8119110a01a4425833b06b20d740c988750186056409e802110320704119806307b621e4051817110ee05dc400402182fe00841ac84df01660e12031c13d02da1e1c031413d82322214010815f032605fc43d818b10fe0d6425c84bf027a0e12031c18b10fe2004245813102b20464442817f10f6141c031887682db057c0c9815900d2212c43a80c3031621fc272833b02f61b620acc119110a05fc43d815502b205b440c419386b60d745a2418b82be04647dc888482db0c9c438415f8fc2070c08c888506b20d742d683db0232221400a802102be137c05b415f823222142d6818a829f0d741af8490824312144cd411980d2053c08c85a106b20d741ed8121027b02cc40c411990ee04f443f8121103207cc0ae887b097a04640af86af09ca05b4034884b067606f43ca87930f1a1c943db85090a06198c0c9843f095106f609e887f024220640f9815d10f612f408c86af02da18540de85030f121eac12241f3827a21fc357816d097221dc0f982458c12198a0f9c877097204640af813d10fe1abc272816d00d2212c19d87bd0f6e1e343c985030c2a06f62428487173621e208cc1bd110604f443f86af024220640b6835906b60d7408c8875080e1f8405983d9097221dc33487bd0f1a0e5c4008485038e27ca0dec52d0a76173432e835906ba048440c81bd0166094a0dec0690b9a3b1a09ec1211032197426e813c83170d641ae83d682f704c4400417186b60d7c5848865025e20020b6c35d06be19140b8415f80d2212c1ad835d0b6616dc1fd88748243048443f81c10d5e0d741af887702be108c43881530c8a07ca0afc877024221fc43d815f02d221e20afc4cb03821abc24389351fa2141a090c18b10f221dc0af887b024227fc3f0415f8d86134c4878ffa824305540de817b126904661ad835d02bd01a6034811902420ccc32a801b019205b41418535013a082a0b6c1d302da15bc34f81d3004a006c792813f092a2e6a0b6c0c90686006c13e816d013a0a020b6c1d30d222954064824482430464034812102fe0c94010853b04b63e3435280c91f6e1afc52a81d30686009429a816d036e2b74122c23901d90486090806904670d641ad85ad105a077e03f839a824301a47dc8877048a028c43f8119103213240e0816110ea0d641ae83d709aa21ec04686fd0f123334441840519a904661d3806980d204641198121199a093c14881cf03be0a8c814883c8523077c29f84df05b20094160853f0a5a) (ReplayFast.packedGroup 6 0x8ea00dc01305120a2c3ef40138036007c0098b5d00460084203806d0fe1004e009801b011a078c0f28b5d1d7e09f43e787f1034640a415087de811b004c00d81e303ca3afc04682a31075023600d808d03ca078c75f80d305462202069c1e503c609f40d19028811b007c00d82ab004201b405e81c903c6079481c827d0d3e16cc34c81ab035e238c435808d05f2202a046c6b7066a1cc44e78a9d0e5a12e4242875707ea0fcc1b883a1090212d445988bb0c2e04cc1bb40218042078c0f28ebf1125007e00f801b002620dc03688bf03c607945ae827d0fda068c155902910f901b60f181e51d7d004e00d81e303ca3afc00d802116ba023400980230fe2101c449401383ce006c81c869903ca078c13e81ab06421a7c4718b5d041e004c7bf806d05521f6c3eb82b102be37fa036c1e70fe221cc435806d1015023600d8b5d003e22fc15487ec80db0ac40368cdc8047007c00d8021011a008c3f6408d803e006c010840b0812223a011c4050fc5008606985c90509007e00d90390d223c6c00d8b5d03c6079475f827d0346007c0098fa1016e14bc29e85b10231006e00d808d022a21240f282a10daa16b442e401b822a212400d829f05321f4c7de88248037218408a884910260cbc010801b10b2008c36382a110b9008e08a884910aa0a7c3e9808d025a150401181e51f0e213c21b86d5098a055432186b103ca16841e782db02f2097c1348ded089637a200dc1151092204c43086b1065e008442a8155098a190c09681210b42006c0bc82010f7e1cbc1a381470ff90486046811983ca1b52046c115025202340908021065d0236009801f025202dc096811510923ee442c86b7011a1bf43948119068d0236009801f025202dc7dc88591026028c08a808c825b045442481c50ff904864308855025204844094129822a2124059829f0fa50236046885500420caa090c11510920554262816d0ff9046608a884905fe1ff208ac115104a078c0a541158252210408a884502320482094c30703ce078c17482e70d1e04ea090c2b103ce0bd40f48df8823307a408a884503ce078c18388410562374410e8e02822b0c9443081e50646204c2a080230a5e004c42786130252047430480e4804305ac0104101856a0c8207bc54d00ae32742bf84050f0a3c2c1b340c38ad6153c10b858081731a7c348863680d3186c2bd40639ac21ee40908118804b130c26684c9151100860f381e50cb60c8200dc4cb0cd10056010801b02ea20240bd8063002a2a74034828d0ffd00860bb8175003602e4034802101861acc012812f02620a34080402582f600540e380631576046c012902b00360a8c3f34025838e05ec03180151576046c0878fbb003627243c586f7026a3dc406a806b0d8a14fc012835906b6027452a82c10c660dd400584b30436013c1d740c382ea02e4034801b051a216a05cc0150036018c0bd86b5153a0714101858d0236229200ac35902e2125c05c801500360a8c3f740b9802a006c20581690fce04b407b40158036125c05c8405002a202205cc49706b60d745a2889102d203dc44484b90976030c44640158036018c012801506b6101409388a5023602e40f683e51b0618cc0f940f780360d6c1ae84050816072c08a80f70fce2d1444441159116064c3f440f780361acc031817b038e04c408d80f681870d7c1ae84af0d1a3fec0cf851303aa05741ad84710846006c29f80250a5a005409486130186045420288891036250444b41158a7e14b43098015004a04a445288c31282207a061c53f0a5a184c00a802502520b0c36e40b980c60d641ae835f1b46363c6c284490c66369a00dc0c3041e02e4031817b0a7e00941ac835b0036251409e82c11cf239ec7448e7f061608e482580211c921e6414480570461006e08a8ccd0036030c0ef81408037030c05c801b0a6a053208ac497018602e400d8535115223044068115029205360348021041a052e185823c82931fcc05c886d02d222d4099806302f63b1435b8161043e2ad208ac1df018702e4031817b022a030c0a4814b10da1fcc0b489ff116a20344608133038e0534379871705be07c442f829900d1052e360801b0a6a082c031817b004a0d6400a835b06ba05a40eb891f1ede0e5c14c802102962954319812709b2239c0c58867100e226c44481c707ca04120a5c1750fde21a4360802506b200541ad835f14aa27fc1cb885b0c6607c445281271ac9052606a81488187006c05c85350416045441e882b02920ce4031817b06b6247c7b7882f104e13ac061816913fe20cc3fd88390262185c80c81c710621bcc37b876b0db21e2c108815113e620d40a7883e825b12e410c40b9817204560358114817302e4096863302ed04b605c8309002a052c7ae8193060e00841ad835f161214fc012835d024e05fc09682c3084606740c588a9199a0a3c428419d802a009409387fb106620bc4188835023610640f6412d81720c241838021025a20f4666819c825b02e4184814b1eba005430f817f05de04b4012812713fe0c1c010806302f6062c45286b71772201a0c5c35906be359427c821d0ae505fe00a802501720c240938f5d03260d6c1ae82e11ee23334406883d112a22a425983750dba046c11483e51a99052e05c8309128a18cc0a5821b05c2009400a81271559052e0128359002a)))) (q (q (ReplayFast.packedGroup 6 0x13e22f80f8808f11146384023804213b40d384ef005226bc2d68023008e26b4150894b053a40a44c94047804200a44d785ad0b4213b427884ef09e6011c25f81c114d229440f88a730d660a844a5832514620cdc0a9804f07de1f0c4ba404f8d6613bc2788a69009e1e9c3c6850b091625d2027c4ef09e629442da86b30d4a176c1518087051a24940f784291415011e0108029135e13b42d68a7709de29c424d82a11296011c81582a3124d011e27689e703d2077c5bd4023804200a401189ae8053008427684ef00522f444d5402989da13bc27e40238042319402384ed004600a44d5404796e20b5c1668b35180e2f92014caf902e600a2011c5ad004612fc0f88c4c804716b401084f3135a26842028c4c80430084011804718ca075c16b8b70808f008c01081d7097206b40d3804703220f3405e84b9035a069c023819100461a4c34d83cd0d02013c0598b9316ea2e643308201016902f616b807304ca32aa011c02103ae12e40d681a7008e064460f8023088e117462883c71829008e25c81ad034e011c0c8802100460f3433d8acf16e217fc0f64023897206b40d380470322307c0eb80b309e6008c05a817f017a078413585230cf20ef46378329121a101c51b40bd897206b40d380470322008c05a802103ae2dc45c983c716ea2d9427b80390aa62dfc1b486330e6a00240188b5f0da6012c5c740b5897206b40d38047032202cc27680b4804712e40d681a7008e0644010865d077a19e45b88c6104ca2f241aa81ec804300840ef8023004202f41d084b9035a069c0238191016613bc27981e314a224942038b748047008405e81d709da13bc538849b0046077c04840bd83ae111c0a1804f83ae013c1d1402380420e8460f81e28043075c27684ef0042008c26384c10236260a011c1d7004212e40d681a7008e064405984ed004602f40e4811b1315072627683290236259205ec29f09da046c469402383ae008425c81ad034e011c0c880b309de12ec011811b11a1008e14f84bb03ae13bc08d896309de0ca44c34021897206b40d38047032202cc011817f0046075c25c81ad034e011c0c880b309da126c25180b503c2008419481e9205227aa010c4f109e628ec51b890d05ae0b4416581e9039202f401089d314320c246058c1f17fd078616882cb0e621c9c38f8313053e24ac1938908816b249c53c832903c9008e0eb84b9035a069c0238191016602d405684ed09de07844938a7105a207a424d89e70046079614f8a3e804713c42768a6b09de29c41918a3307d6287c18280231ea62ffa0f0c4b9035a069c0238191016613bc25e892503d2279414f90291479075e02380f882ff13bc4928a7506520a7c51e404f897206b40d38047032213c427780f908be111c22e8c83185e1eb42188b1f078e0f4c1ca8bf50bd2312c6328c7119562b5c0f08353009e00242c483e50a92012c0bf41c5851627f2023c1c5180a06240878029008e075c10881e503d50846108841d1605075e25c81d6842313bc2798a51036a069c1ca8afb01ce101c4924047980a043c0148aff15c210ec222844316062c5c5788633008e1b42101c24b1605079601481e50421071627681c5040628fc1918a3309e213b453584ef14e21a4c0d38f2305e20fac7928a1e842312e401481d7078a2be2101c4ed038a06d414f8a8b124d07166028189021e0714193802915fe10ec2228b03162e18cc10f8aec838b30140c4810f038a080c108421988b630520e2c189021e13b427784c10c1207141918a35043e0864183830b2002289c4f882b103d22d6a10fc10f00522b8458b82c5198e2baa0e2c4ef09da13040c48a490d6213040e2421980522bb20e2cc05021e071421d821180522bfa0e2c10f09de13b42788a7d130604c60e28130840713b427884ef150a2a2420c8a78840313cc10084bb097a295c203892a840313bc27981fd080e1a2a0fec925098e24e20f8c4ef09e641fc52841eb83d607c4728826303e713ec5c941f18a4609bc0f141ed97ca06241658b3483d72c4c5708aff04ca126c2f741e589362bfa0f1cb7109362dea0efc4f109de30143d68c590751075e0d381ad0322197c08780288123320c16b8b7a80ab01540488b4a80ab015423341d5809a013c04341cb8a96153c5cc41bd801e3be20ddc407081229da0dcc03d1fb106960c38eee826304c42c6414b8d863c6a094c1a50665046634681288037006c0f1814b02310676329842f0ecd064e26b80ad07720f62033c0670df1062e050859f04b101c602780dd00e21a520bfcc4906f905ee07a842682f340d41e5842282ef1a7c348863882eb161428b858282e300ac55e40898ae231e200ac0150111014e00a8052817f005405f4097802a025a021c015008505b600a8c6c82b700540ad416b802a323a081c015020505a600a863e82c300543a9415f802a1b2a0aec0150c95055600a8f2c829f005476b414d802a3b62013c015004d052600a8544828f123455b41418282097468d41419bd6097c682412d825a391209ecced05ae348a09dc1310d6e098209ac2770da904ce134826b1a6104b6134826b1a8104a634c85e4800300041da40238a82008a080c163020104862ad823682332274009411581321672069c01504e2004c7b9408d85ee0c52036c59b17cd008e31181fc80430ce416e401f9e82) (q (ReplayFast.packedGroup 6 0x278a011c48d091100864a78951090e2552004c021036642240238031005200940158b99163a00240e5844d004206cc0da81a709e6008c5b283d1072a0f0c5708aa316ea039c05a8b708047012c07a844d151e008c49b87330e721cd43b187a50da605ec212860d0afa11a45ba86ad0c86008427185cf0ba21e5a015c02b05ae03e2015c031004206cc0158047078631941e88b17004a00a40da81a709e60e54027803901ce0142015c009045200c40268009004a2d2c0438f67126e1ccc39e86e70e6a1b4c0158ad71dc21b3c01b802901ea076c1ab8055006600e448c837300ae05f403982490d9900ae36780250ab600c45a58037045e2a8401c4025808e021c01884f109e600940428f630726246400480f9009e085402581cb05ae00dc1c7804d1ece26143d94025806200a41ab80471732008c5b5806f163a0e4c22680f500122a8c0e5822303aa00ac01287330f660e3c5b2402583ba1b34041804b03ba3b8438686cd03ea0094126827117261c6c5ab408580622cc416b8c4a809f00c456b82d7153d01360188c2f05ae2cb201ccb37006200e2023c03120a100e663882d716e900ce0ab80848063307c0488033008e0024018804b16f62d9422580390a9a0da439a86d30115011e0198021036619f402685610c2617fc5ad4033808e00cc0188009042e153c01081b30cfa10840428633009a158430985ff17d6023c5544047814a09a432f40338066011c052826915e1011e0428021036618cc0048031042e153c025867d0842307c02685610722184c2c085ff0f322fa45f5804f0d9e011a019c0a5010a18cc1018361006200242a78091006e00cc1b487350da6030a052c021036619f427684ef031e1382048c0210366108407c408f8012075402580f907ba05c2043c417183e30140144085811e02446048087177e02141338aec810b023c5af804d17b6021460582d7164e03fc0109053036502460478021036602146058b5f05ae12945934087811e02146058b5f05ae2c9c0268bdb062e00840d9818d0d26069c791832a810b023c0268bdb004206cc0d886a10bfe00c40f782ed057e2d7c33e8317177e41bc2ae82651811013604882cb011e2d7c04882cb01e6043c1578021036613b4277800900aa18cc60f867d006202145bd8441010e02f455180a5005601340a281710dc61bbc08f816f09c102f65b58c1f16f61104025849f16ca00e42a683690e6a1b4c2c0820f0005024604880f8816b03645b34091804242240d9408f804206cc04790890121023e018808f05e21a840d881ef05da00840d980910cfa13b427784e101f2063c16882c715c22d6c2ff8acf057e2e4c18b84fa812302445cc82d51639024616882d31695023e17886a1036207bc17680210366024404780b505a62fd480084a5062e32ac1328bd8816b0244047802103662d6c07f900120a60c5c25281f315c1024601084210365023e16482c51731021e232804720b6411a035c0b31691013e59882cb17c5011e2328f12805313bc278805517ee024459c40238bd617b40118b7a804b16242c58b711ca22d5a011c7ad16b5008602380230c660094011803103de1a840d882ed0042050c09282f7133203e2012c023006207bc35081b105da011c242800900960094014802109da13cc5fc854d028604941b180f90e6a266408986d3135626842c0857d0d66101411180d6808f008c01880090096009401480210d2613b427886a109de18f4178804700d6021c027830b0612252c0a18125037e03e44cc8117022626ac4d3848b020a04ec07b8c18810f008c018821d0011011e01180310012029401480090096009401084ed09e2050c09280f9022626ac4d3848b183210045624025810e03e402381430052009401086a5091e023c05e8c68811f023c0a18145016a2afa0a1c0290042250a05ec4ed09e6044c47789ab080a268205ac029004213b427b8971022626aa047c0230052009435280090062123c05a808f042e013c185807f18a9013e014802109da13bc027408f8046011c0148c1f09da13c45bd8b75093e023c5bf40b5808e1a4c350863c814b07bc38282231545021e0108124809f264c4f384bf13c9011e0118395006207bc01480210c66049407c8241042625a44a740298052111c010812501f100a60118c1f004200a460a845d008d00a60118c1f004200a4023c125167100a60118021010e307c0ff83951582319c0148aff078e31441f2838f186d00a60da84ed034e13bc051817301b2039c47084bb11bd008e01284b90d361a4c27884ef09e61a040118c7d078a00742198029008e320c2218c2e808f111410c40298d261a6c25c80250d02008c1e685ad036a069c277802914e60a8c075892480530084349869b0972009434085ad004613cc1e68029036a13b40d384bf14a6013c0dd8046809f06d427681a715f60294023c0eb124d00a60da81a7135a0a8c07588dc804b00840128029135d009627684ef004a011c25d84c11375011e27784ed004a26dc26389b4804700840118047009e02d4043c087098602f2027cc65088a013a05ec4ed09de13cc4d184c914bd02d61f280b5088a10ec2218c4b19220e3c617404f98a2301402740b5816a114422d804f180a31d461b838f182902d66418b1f1895021e27684ef09e6269425d89a2808f011c6338c0518e2) (ReplayFast.packedGroup 6 0x4c199832b04a20c7c03983ab161a05aa039c6b904e2004c3158049012d011e36a8343008e033413c859d023d013e015803b009e02a40c781890002041405f902f012a01ca05fc02b0076041402780a9031e062411e81f700020e5462a8007023603941358d88815309c40098247005a057c0bb860f0665013e015803b0002083c13882390612042c0828a95031e052c039804f012b3154246811b1b8209ac6a9404f872a18cc62a811b00de1b843e28f1702ea002c3cf84cf0e762ac4443403b8056000411f824303ee07e40278ef10daa04d413a8105068600ec0238ecb028a00d40c68085a05e01cc2468c54808f041424a8c55008e046c01a403b86860ccc19586b90ca2009408f803b1d9639840a290890069013e000802b047e07bc0fb824305e2041454a81fb012a021405f804f073a02a407e8f628153063c817807303f201141388013068602b405440bf892e12540398c55038e046c3e28a25028e1bcc37b87170e561cc407d82df148d02a60aa827518aa123447d404f866602a419583330ca21ae402283d1009e2ba405b86811942007430782c081530e7c35c862d092a050a04ac02b030e04a40ec407397c20a84079402b80fe00aa038c11504e2004c199832b0d7209441e880970d01018e0998a90809f045419986b9068609dc01d822080573ca411f81f903f603240008271002600ac34c82770b8604d4031804500d20cb41998899039a013a034c0970455018e11f802b04ee07ec00f404f8152040a01acbdd19d609b46ac402b9f5600d411f81fb005500ee3158631004900ae7c6827100260d0c52e833306560db4128802a806b090c0988f8c800300d4038827100260e5401d830b20521b1411e80f90c76068c0f781fb000202fa01dc071006a0e541c8855f00760f4c0318095009e19ec34f83aa80c707ec0fb8709029e001c549404f84e2004c1a1827f012a01a42cb802a807701fc038403580e2083c138801300fe01cc031823d01f207ec0fb803b000e40a411281a31dd6165c027863b07260244092803504d20b4c67c40359a9e355c6a58ceb006a352201dc271002603e4549859704ea013c01d863a8143007409f406380fe0c2c04a867b00fe01e411c830b012a19fc184807d00c63fe4138801304fe09f4016815f019a034c15d8385033a0caa031c10518aa046c04a867f0ce23fe405080b900c611ac1938124814309c40098343092a047c016815f04f2011c1ec806f014216642178026812b04142d083330296315408b8be1012a038c2b6403b872604ec1348d271a5a34ac694803b018504ee7028cff1c1e38247038035806a030e2ec80c2821f37cc12f8d0c82130564684825f1bdd03ee48282a3143503ce151891280e701c403f807d04e2004c1ea8073047a03e40fd81f70ed205b405b877d044a0624082800701e6315408d80e504ba35a2079c27100260d0c2cb82750072013c08740e59c0a383422e8d4680e701f403f83cd15d20f5403c8271002608e4184830b15a6042c0828a95004e01cc13f802d02be2e843078c55023603940378f170016070c12e8cbc80e7045420984b5064e0c5c088812b0a5615740d78063021a1254218407181e6157c09d823f03f207dc0fd8243041e0d0c7d5830b020a03ec33f867b029e2bd4084827b017205041c78495008e3154656811b0c1601c4039813d1aa211146aa413d84ba09a409e407189662ab40388374821309c400983430b5204220a7c27100260d0c2cb8277021103ee2af827100262e8408885b118760ccc19683cf06de3bac29c815b1132068c766819081e708fc0fd8243010b03cc1cf406398aa046c0318085001603ec22a844f1b8d03ce31684950c6a050a023c125008e06140c080f282870d0c1cd801f1ec609dc7fa831f0049027e18e809f07d904ee1e9813a8123024415188ef01be0a5209dc23f03f6090c00f82770261033e1e6839b073e3bb40674131868604541cf811f8c5a18d4012411d88ea009208bc2a10546244c48b81c70b46038a087c22d18a903e62e380f882172b4c8074109805616c200fc39b073e125400f4007800e041415082a30edd041608282a113a1041646582a312cd03fe105815b029e008a00cc01902d903f61e38eec81eb0f9407a40f98d3e1a4401685911742025c31c40f78132167c7a28179078103d61b987490e861b6c3ae817d05360a74208404f8686157405f804f0b6103ce09f8022805705ac015404f8ce6013a061c5690185039e5a4807f1389036611c8fa681af09cc26740c38a9a283205ed0570a4902d60e980ea814b15841db40918122046c08e88c48123233408988dc811f0974676408b82ce009a043c9171256235c04388e5091a046c17f86b7154a04c425d81fd12661c2c18c8613019502261848242810f12340cb4085862e3aaa041c06500c2008a039c10b0c022c3a014c03f005101be03780731b76116c6c84073888611146cd406f9456371a002c33d05ca0b8c002809f0045019e30f8b2080130024033405b801206e202bc00901110016004800480a70024029405580120e2a028c009073101260048048809f00242fc404d8012333a025c0090dc9011e00480fc8073002408440378012016a019c0091ea100c600487c0805700240ae40298012179a012c0090d55008e00481b68043008401189e70916))) (q (q (ReplayFast.packedGroup 6 0x44e28115173a199411f824300e2415c08f839c800b00044e2808900022d244e28fab0002271411f80010dd214c40158b9d16920834032804b066500066668007000a00040078015005a0ca400c85c700660c1c7aa810b0081006600380010652001400a82470daa011400c402d800a001c0078015000200b41e486d5007a020402e8f7e805b0014003800f000200b477581a3035600541a1805b0da900b60028eeb034600040078f25006d00567c68a8703a602142e38f250e11003e0038005000209c400983430f6a03247c68a8700ee01ec34c802d0b8e0a040af803500662c64029832b194204040454007800e32ec0038015007e003c1838032801f0054003803f008a0ca400280011f1a3bac2b180cd001e044c36a837f0075011635f867b00cd00fe01f8007002a001404e8f25039e011a01fc007079200540028eeb03463c92003cccd000d007e34b831b05d5001e00a8005000209c400987b51f1a1a6401685c70b86057c00386d5006a01a400280010f6a3e342e3801e806b0cb415b8898800f00043da800701d1006601b86bf0ce200fa00ac0050002005400c80351976010600280010daa003c01b83290cf6158c0898125011e04f412f8d44807f0d0c13f8eeb00c2036a01bcc470792330201ac01519760004002801500322a54362800f006e0ca401a8107007500de00280010686158c089803b07a600d400f839b0ce2015a01acc4707a6007a00cc34303a62fec0284015800a0004138801300321ed475f8f5b00c2082c293853300290066002800104e2004c1a180c91f1a2a1c140869f0d2200b4032815f00320cac0258183135100665fd8ed32079001e0028a8707a6033a002c00700920012007c75505360a7446a4005800201140078007039e0c8c01b8329000a01cc36285e31e46228405d8ecb013200640408041007e1c3c0318457006902662e181bd04b5006600b801880e700040038045001e073c1918f39006f09c400983430132060c20d805b006e14c42cd80c9014a0a0a018c01104da029a007c00f000e0014039800f1eea001a007c001008a000c04c900f2026001c3be80c9068600a401e80050bc20454138801300ee009c01c80f70d8a321c22c803115aa0a0c011869f005a040c0a6815f0c0618cc1cb83d1001e0a7447380a709b22cfc13582a701be352c07a8d4280931b1407880671e4a012418b81cf0cde0cc2022c005000e00040228f150d8a178c4a98ef1046a1d5405781cf06523c8c45080bb1d96051401a818d0f62030c246870e817718cc3878609025902be002800700e71b142f1804e80931b14792830717ae0132022c0bb00e6001c0248045034a3c92024c073022a001c1cf86c51e4a0c1c30f84950092050c3c740a5815e03fa039c007000a039413c8195035e01cc00080bb043602641bf8ad501a201147778a6f01a60c8c1948539057e043405286dd155a12cc2ec80dd11ed0346039800701ca09e40688ff9022a0d0c1cd81d10d8a0092072c07301763fe404c80070506409c777800d008a00be017839a80e7001c000834304ea1a7405d8073008a0e6a039ceef034a01ca05dcf29000d01ce19181830836008c2988ba2800f001c00285e0805f0e7c24a8c0e800f00043da80c915160cac18b831f005e02ec00087b5000e256403940bb805e001c18f831700021ed4138801302d201ce038869f16ed01c635c804c805f0004003831f0f6a03241868033050600bc03880e8805f00043da800701920c340198283063e00bc038c6b9006100ce2e38072805f0004003831f000a0d0c34e839b0d7200cc038400f804224fc017400780021ed40648a8b06650016002867b0ce219dc04f8597000209c400983430b5a16bc007832507da005c00e80cd000e1a7c07c815f01722c8c1a482bd0046180c239813e800f09c40098343004a0a0c00385770415003e00285ad00021ed40648a8b06560c5c00285ad00021ed42d7867b0ce219dc2cb827100260d0c0b580250c7209dc18682ef02d22562002c00519760392002c111005a311c07580e500020d0c05d80fb039e0c8c1f6846b001e005c06680810416001437840fb85360a7446a8301022200b445083310ac60c7c08986c5004a187449880f301f629ea079c4cb210d02ee088802d0a56311c1a180f306460fb42358017003a02ec10540f38eaa044401688a10662158c18f86c5009a009430e80f3018603ee1a6811f0e2903ce08984cb01f60a8c4f780f3139903ee47488f301e70bdc84340eb81ca032409582771f820324095809f068603940e98023000209c40098f29188e3d540b480ea81cb00041998ccd074e1ed206dc0330415030e47a82a313e902fe38e8de8811f023c675406f81b60374657825d1961002e00585bb00de0b2c0d44019801a0062054c90d1226232c48b81c701c5025e48b8913122212f402c4001999a000204acaa503fa12ec25e892a81233b4c19840859f1a1a4452a407384e2004c2e1809702ed00ae18e8183065d001e313862302910006003802b000201cc112804e80e701cc121807d000e00ac0009029044a0694023c125008d01ce1858006809f02440928034808f024401dcbd317d9001e01d823d03ee013c0008bd50056001a01dc02b020a00ec184804f000201e40238ecb00e602140c6803502363152039c6d504e2) (ReplayFast.packedGroup 6 0x403c800b061600dc31c823d0c360832005c003001200042d68b488007001400586c10012006c00085ab0b4e010c0b585e50a6616f400883111f4e000c0bb834d1e46017c2ff81cf03322fbc09c802e8007000400480110622002c360801b0b56010c29980051f4e000c2f286a70b4e05ac18383490a2a003c00980b90bfa11ec0238109001a0082009c00500020c441a4800f060e006c0b586c10c6600fc57a800d033218245f740118016002400d86c10b56010c2f281190b4e05ac00285a1000201e4008817702ca048c11e86050bfe12141ca8bfd01e200d43518041031640440e383d909720164043829f05162812008c00500f201f4005800900361b042d580430bca168400082f106160ccc19686a3029601040088017091a004c05c81090c0a17f40c5871b0846007409380148027000400485a10016006c36085ab008614cc2f2800506160ccc0a5801700fa01e4196801101b2083c08c85cd072a18cc009804900a222645f98af50892180409384611abe035c6b540138b4e16ac38d85d50025005e00b829f051223f200bc1c50151005602081c7008a025c145809b023627f2009c01d072a18cc24a819308660582008c5ab202202b45f98026801f00f4574805a801700140008009120601e41e48c4701ce1b14814822506160684198823d041a007c0264009800a000403f80090bc2039c0058329064a074c19e8001001e001400080e10052413c00080150076066c143895d0226265a007c6d512b20152005c009000a01fc03d80770002039c4ff809d190e0814178800b0daa00c44a9818b00fe0f6c15c83950bb225ac765400b83a60cf400280e10022000405980ab066200a4013816300460534005829d050e285c4cb895d142a28442458bb080170004019800f13de27dc4ca819b01e627d2004c0090b5a0004002807f00ee039c04e820500120c9419481d3067a0044338867b0cfe19dc4ff807b0b5e16a40b58257004a18dc2428395024a002c467895915ea050400680510c8e030409e8cbc8017004400280030002028c07083cd01560ff408180270072002c14e828713f2265c4fd802b12b900264ff800500fe000c06a80010012173436085e50412005c1a281d3190e004c4ac806d009200340ba879f0f421cec38982ad003230d40108108803300141ca863300a20484558896119f609cc67e4013802e074c04e80090d8217946658119000a01fc001807b00ee000405180e1202202cc1e980ab06620e5c0818bf3090a0c84013815100260a1c414880f011a1fe200bc005000201fc4ff85a1138e26f44b981c701c62a9a004c9ff000a01fc2d080030002039c62383c91f4e024c00480b5018a1c6c0248141001a176401989f713ea071c07180c080130f24002807f0006024c00080e7190e0bc40e9833d001227fc03d807701c20f5405983d3015600a41988397004e121408f863300720c6c005829d050e26e450b899717622572005c00b01821b72008c013051a0a1c41d400d80920044114821d04be373a004c53d0a5e16c2002c0050bc200142d680090aba0004016801906220014364801b008617942ff85bd01e2081c10d8199001a005c1e787b117de00bc0e783231f4a3c8c0a0863300de0424463848d11e900be017804b0516263c4df89c30cda2522025c8e905ee231a017c02f0516263c4e18505129100be09b88c6802f0e7c0178633002e3c8c38d819f039e0242006c3d3073e00bc319800d002e3c8c0e780b6807f027c38d85d513ba012c00b801d0046009409f847302c1002600c8001005a0c4400286c90b56006c2d3816b0c720d2401b833d0196081c2f2821b008e002457a814100de23e430488f0801316f41e9803f073600345748008808f1c6c03680170141006600c804680a302fc12e82691a31012e18f82568093043c12e82691a3d011e12182f10b4200b400280010b5a0ccc08c8fc3008201241e283cf07be011c1ce8485008a1a8c05481c70516281407189fc808f090c11f8001008d0126121823f0736011e1849056808b0a7c04a40418dda0a7c354403f87a600ba016c0e9016600142f080e9000a16b4002802d0002404419881d3063202ac0588bfb02323f04076832117e6031c0f38026805b129c002402b82a60232003c00716a6044c514400785460a3446d40058002001c48180190009001e074802d00020014003802b120500de3628066805b001c04e800480570c141214007800a001c000890300330c2c1214015952e2b6c2eb85d901dd001e003800503a6028c19e800101660f441e98bfb0f6204948158c87005a0bc410d8033001e27344fa819b132a25ac4f4812f09921bfa007c001051a00643e24007801e00040038902801f000400780050056005410d8325015609547dc832903a60cf45fd8bab07360e7c3238037152e00cc09280c1023600ea01bc6bf067a19c42d480570b96047479040339652255a016c083040900ae05983310056001419e81d301662fec1cd80091756191c05586c513fe00bc0e880251e321964187402b800a0e6c1cf8c47092a3c8200cc113131d0056007800503a60cf4000820517f6020a007c001000f08fc82b839a800b00045a489c51f5600040358001138a08fc0028243000e049401d80750a3e0a84477400780020c2405e400580022d244e28fab000a)) (q (ReplayFast.packedGroup 1 0x1c002800101ce08940018009009d001e002800101ce0894004807d0006001c54a8eef0075000e00480010006002c2d689028017000c33d8677000a) (ReplayFast.packedGroup 0 0x2002400180050bc2240a002c0030bc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25954 : (runProg 6 (evenMask 217) (s25954,get4 s25954 0) p25954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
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
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h24 h26 h76 h82 h86 h88 h90 h94 h100 h102 h104 h106 h116 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4080 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,Z5460,Z960,Z960⟩,⟨(R Z2028 u104 104),Z6476,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7222 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4542,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1179 u88 88),Z5856,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2240,Z6668,Z2240,Z2240⟩,⟨Z3224,Z7604,Z3224,Z3224⟩⟩,⟨⟨(R u65 Z441 65),Z4809,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1408 26),Z6083,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2472,(R Z6907 u82 82),Z2472,Z2472⟩,Z3456⟩,⟨⟨(R u94 Z703 94),(R Z5044 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u100 Z1796 100),(R Z6218 u82 82),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2671 u36 36) u60 60),Z7108,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4180,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,(R Z5635 u106 106),Z979,Z979⟩,⟨Z2102,(R Z6559 u116 116),Z2102,Z2102⟩,⟨(R u127 Z3056 127),(R Z7260 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4657 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z5962 u82 82),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2303,(R Z6704 u116 116),Z2303,Z2303⟩,⟨(R u127 Z3258 127),(R Z7749 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4880,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1499,Z6108,Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6944,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3593⟩,⟨⟨(R u79 Z743 79),(R Z5165 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨Z2753,Z7144,Z2753,Z2753⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4318,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z5735 u106 106),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2140,(R Z6591 u116 116),Z2140,Z2140⟩,⟨Z3124,(R (R Z7290 u82 82) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z318 15),Z4712,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1285 u90 90),Z6008,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2354,Z6747,Z2354,Z2354⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨Z569,(R Z4913 u76 76),Z569,Z569⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6159 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),Z7036,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3644⟩,⟨⟨(R u15 Z762 15),(R Z5215 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z6310,Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z7165,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4366,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z5829,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2156,Z6624,Z2156,Z2156⟩,⟨Z3194,Z7387,Z3194,Z3194⟩⟩,⟨⟨Z380,Z4764,Z380,Z380⟩,⟨Z1369,(R Z6036 u82 82),Z1369,Z1369⟩,⟨(R Z2397 u106 106),(R Z6826 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3353⟩,⟨⟨(R u79 Z648 79),(R (R Z5005 u76 76) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,(R Z6194 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2575 113),Z7063,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3694⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5289,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6412,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z7185 u82 82) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4108 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,Z5485,Z966,Z966⟩,⟨Z2040,Z6488,Z2040,Z2040⟩,⟨(R u26 Z2984 26),(R (R Z7231 u82 82) u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4624 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z5865,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2246,(R Z6679 u116 116),Z2246,Z2246⟩,⟨(R u63 Z3239 63),(R Z7624 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4842 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u124 Z1429 124),(R Z6090 u116 116),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2478,(R Z6912 u82 82),Z2478,Z2478⟩,Z3463⟩,⟨⟨(R u94 Z714 94),(R Z5051 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 Z1800 100),(R (R Z6222 u82 82) u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2706 49),Z7116,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4202,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z983 24),Z5646,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2121,Z6564,Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R (R (R Z7275 u82 82) u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z275,(R Z4664 u106 106),Z275,Z275⟩,⟨(R u24 Z1201 24),Z5980,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2318,Z6711,Z2318,Z2318⟩,⟨(R u127 Z3262 127),Z7757,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4886 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1542 94),Z6130,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2526 113),Z6973,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3615⟩,⟨⟨(R u79 Z747 79),(R Z5173 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),(R Z6268 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2787 102),(R Z7152 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3842⟩⟩,⟨⟨⟨Z88,Z4326,Z88,Z88⟩,⟨(R u22 Z1026 22),Z5743,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2144,Z6598,Z2144,Z2144⟩,⟨(R u63 Z3140 63),Z7327,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4736 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1292 26),Z6016,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2361,(R Z6752 u82 82),Z2361,Z2361⟩,(R u127 Z3299 127)⟩,⟨⟨Z587,(R Z4922 u76 76),Z587,Z587⟩,⟨(R u94 Z1644 94),Z6164,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2542 49),(R Z7043 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3651⟩,⟨⟨(R u15 Z767 15),Z5236,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1958 102),Z6320,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2852 127),(R Z7170 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4456,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u22 Z1088 22) 24),(R Z5838 u106 106),(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2203,(R Z6636 u104 104),Z2203,Z2203⟩,⟨(R Z3201 u30 30),(R Z7396 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4771,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1389,Z6044,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6873,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3375⟩,⟨⟨(R u79 Z659 79),(R (R Z5029 u76 76) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u36 36),(R Z6199 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2597 49),Z7070,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3703⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R Z5295 u106 106),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z1981,Z6428,Z1981,Z1981⟩,⟨Z2912,(R Z7192 u82 82),Z2912,Z2912⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4124,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z971 24),Z5496,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6539,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u124 Z3002 124),(R Z7236 u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u1 Z212 1),Z4636,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1189 24),Z5890,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u100 Z2273 100),Z6688,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3250 127),Z7650,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z463,Z4854,Z463,Z463⟩,⟨(R Z1469 u30 30),Z6095,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2503,(R Z6916 u82 82),Z2503,Z2503⟩,Z3506⟩,⟨⟨Z719,Z5062,Z719,Z719⟩,⟨(R u100 Z1848 100),(R Z6227 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2727 113),Z7131,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4228 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z987 24),(R Z5688 u106 106),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2130 u106 106),Z6571,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z3110 124),(R Z7279 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u102 Z286 102),Z4680,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1236 26),Z5994,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2343,Z6716,Z2343,Z2343⟩,⟨(R u63 Z3268 63),(R Z7766 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4891,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6136,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2530 113),Z6999,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3620⟩,⟨⟨(R u79 Z753 79),Z5178,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1899 102),(R Z6284 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2801 u86 86),(R Z7157 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4344 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1064,(R Z5818 u106 106),Z1064,Z1064⟩,⟨Z2148,Z6608,Z2148,Z2148⟩,⟨(R u127 Z3154 127),Z7357,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4746 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1302 26),Z6023,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2370 u38 38),(R Z6763 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3319⟩,⟨⟨Z618,(R Z4931 u76 76),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6172 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),(R Z7047 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3666⟩,⟨⟨(R u79 Z788 79),Z5260,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1968 102),(R Z6338 u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2871,(R Z7175 u82 82),Z2871,Z2871⟩,Z3984⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4472,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1129,(R Z5843 u106 106),Z1129,Z1129⟩,⟨Z2217,(R Z6652 u104 104),Z2217,Z2217⟩,⟨(R u94 Z3212 94),(R Z7472 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z406,(R Z4777 u106 106),Z406,Z406⟩,⟨Z1394,Z6064,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6894 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3420⟩,⟨⟨Z676,(R Z5035 u76 76),Z676,Z676⟩,⟨Z1765,(R Z6204 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z7097,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3725⟩,⟨⟨Z922,Z5303,Z922,Z922⟩,⟨Z1999,(R Z6440 u116 116),Z1999,Z1999⟩,⟨(R u49 Z2927 49),(R Z7198 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z975 24),(R Z5601 u106 106),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2084,Z6552,Z2084,Z2084⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7253 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4649 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u22 Z1193 22) 24),(R Z5942 u116 116),(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2295,Z6696,Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z7673,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z474,(R Z4876 u106 106),Z474,Z474⟩,⟨(R u94 Z1479 94),(R Z6102 u82 82),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2514 49),Z6936,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3575⟩,⟨⟨(R u15 Z732 15),(R Z5120 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6232 u82 82),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2738 113),Z7135,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4240,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,Z5729,Z1004,Z1004⟩,⟨Z2135,Z6583,Z2135,Z2135⟩,⟨(R u124 (R Z3119 u116 116) 124),(R (R Z7284 u82 82) u116 116),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨Z300,Z4694,Z300,Z300⟩,⟨Z1277,Z5999,Z1277,Z1277⟩,⟨Z2348,Z6736,Z2348,Z2348⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7836,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4897,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6148,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z7028 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3637⟩,⟨⟨Z758,Z5187,Z758,Z758⟩,⟨(R u102 Z1906 102),Z6292,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2834 127),Z7161,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4354,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),Z5823,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2152,Z6616,Z2152,Z2152⟩,⟨(R u127 Z3165 127),(R Z7378 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z366,Z4751,Z366,Z366⟩,⟨Z1341,Z6031,Z1341,Z1341⟩,⟨Z2384,Z6777,Z2384,Z2384⟩,Z3327⟩,⟨⟨(R u15 Z634 15),(R Z4955 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6182 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R Z7051 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3689⟩,⟨⟨(R Z810 u76 76),Z5264,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6348,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u24 Z2878 24),(R (R Z7181 u82 82) u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z4000⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4532,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1171,(R Z5849 u106 106),Z1171,Z1171⟩,⟨Z2230,Z6660,Z2230,Z2230⟩,⟨Z3220,Z7573,Z3220,Z3220⟩⟩,⟨⟨(R u1 Z426 1),Z4783,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,Z6072,Z1400,Z1400⟩,⟨Z2466,Z6900,Z2466,Z2466⟩,Z3437⟩,⟨⟨(R Z694 u30 30),(R (R Z5039 u76 76) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1786 u36 36),(R Z6211 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),Z7102,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3733⟩,⟨⟨Z949,Z5440,Z949,Z949⟩,⟨Z2016,Z6456,Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R Z7215 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4054 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4092 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z962,Z5461,Z962,Z962⟩,⟨Z2029,Z6480,Z2029,Z2029⟩,⟨Z2961,(R (R Z7224 u82 82) u116 116),Z2961,Z2961⟩⟩,⟨⟨Z194,Z4544,Z194,Z194⟩,⟨(R Z1180 u88 88),Z5857,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,Z6672,Z2241,Z2241⟩,⟨(R u63 Z3232 63),(R Z7616 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4810,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z6084,Z1411,Z1411⟩,⟨Z2475,(R Z6909 u82 82),Z2475,Z2475⟩,Z3458⟩,⟨⟨(R u94 Z705 94),(R Z5047 u76 76),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u100 Z1797 100),(R Z6219 u82 82),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2672 u36 36) u60 60),Z7109,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4188,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z5639,Z980,Z980⟩,⟨Z2104,(R Z6560 u116 116),Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R Z7264 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z247,(R Z4658 u106 106),Z247,Z247⟩,⟨(R u24 (R u22 Z1198 22) 24),(R Z5964 u82 82),(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2304,(R Z6706 u116 116),Z2304,Z2304⟩,⟨(R u127 Z3259 127),(R (R Z7751 u104 104) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4883 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1529 94),Z6120,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2520 49),Z6945,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3595⟩,⟨⟨(R u79 Z744 79),Z5167,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,Z6256,Z1885,Z1885⟩,⟨(R u22 Z2768 22),Z7146,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4320,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5738,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2141,(R Z6592 u116 116),Z2141,Z2141⟩,⟨(R u63 Z3127 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4720,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),Z6011,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2355,(R Z6748 u82 82),Z2355,Z2355⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z579,(R (R Z4914 u76 76) u106 106),Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6160 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2539 113),(R Z7037 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3645⟩,⟨⟨(R u15 Z763 15),Z5218,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1955 102),Z6311,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2847 127),Z7166,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4368,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1082 22),Z5831,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2189,Z6627,Z2189,Z2189⟩,⟨Z3198,(R Z7389 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z390,Z4765,Z390,Z390⟩,⟨Z1375,Z6038,Z1375,Z1375⟩,⟨Z2401,Z6828,Z2401,Z2401⟩,Z3355⟩,⟨⟨(R u79 Z656 79),(R Z5007 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6195 u82 82),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2593 u82 82) u116 116),Z7066,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3697⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5292 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,Z6416,Z1977,Z1977⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7186 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4110 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R Z5489 u106 106),Z967,Z967⟩,⟨Z2050,Z6492,Z2050,Z2050⟩,⟨(R u26 Z2985 26),(R Z7233 u82 82),(R u26 Z2985 26),(R u26 Z2985 26)⟩⟩,⟨⟨(R u1 Z206 1),Z4628,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z5870,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2249,(R Z6680 u116 116),Z2249,Z2249⟩,⟨(R u63 Z3247 63),(R Z7631 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4851,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 Z1438 124),(R Z6091 u116 116),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2479,(R Z6913 u82 82),Z2479,Z2479⟩,Z3465⟩,⟨⟨Z715,(R Z5053 u76 76),Z715,Z715⟩,⟨Z1808,(R (R Z6223 u82 82) u116 116),Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z7117,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4204,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,Z5647,Z984,Z984⟩,⟨Z2122,Z6566,Z2122,Z2122⟩,⟨(R u124 Z3101 124),(R (R Z7276 u82 82) u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4672 u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1202 24),Z5982,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2319,Z6712,Z2319,Z2319⟩,⟨(R u127 Z3263 127),Z7758,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4888 u106 106),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6131,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2527 113),(R Z6975 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3616⟩,⟨⟨(R u79 Z748 79),(R Z5174 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),Z6272,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2791 102),(R Z7153 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4328,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1027 22),Z5747,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2145,Z6600,Z2145,Z2145⟩,⟨(R u127 Z3151 127),(R Z7340 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4740 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1296 26),(R Z6019 u116 116),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2364,(R (R Z6757 u82 82) u104 104),Z2364,Z2364⟩,(R u127 Z3300 127)⟩,⟨⟨Z588,(R Z4926 u76 76),Z588,Z588⟩,⟨(R u94 Z1645 94),Z6168,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2543 49),(R Z7044 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3661⟩,⟨⟨(R u15 Z768 15),Z5241,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1959 102),Z6331,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2855,(R Z7171 u116 116),Z2855,Z2855⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z141,Z4458,Z141,Z141⟩,⟨(R u24 (R u22 Z1089 22) 24),(R Z5839 u106 106),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2204,(R Z6640 u104 104),Z2204,Z2204⟩,⟨(R Z3202 u30 30),Z7421,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4772,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1390,Z6052,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6884 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3380⟩,⟨⟨(R u79 Z660 79),(R Z5030 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1737 u38 38),(R Z6200 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2598 49),Z7076,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3716⟩,⟨⟨(R u26 (R u22 Z881 22) 26),(R Z5297 u106 106),(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨Z1983,Z6432,Z1983,Z1983⟩,⟨(R u49 Z2920 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,Z5499,Z972,Z972⟩,⟨(R Z2055 u36 36),Z6547,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7250 u82 82) u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z213 1),Z4638,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1190 24),Z5918,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u124 Z2274 124),(R Z6691 u116 116),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3251 127),Z7651,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4855,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1470 u30 30),Z6096,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2504 u104 104),(R Z6929 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3551⟩,⟨⟨(R u15 Z726 15),(R Z5066 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1853 100),(R Z6228 u82 82),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2731 113),Z7132,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4232,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z988 24),(R Z5689 u106 106),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2131 u106 106),Z6572,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3113 124),(R (R Z7280 u82 82) u116 116),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u102 Z288 102),Z4682,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1261,Z5995,Z1261,Z1261⟩,⟨Z2344,Z6729,Z2344,Z2344⟩,⟨(R u63 Z3272 63),(R (R Z7824 u104 104) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4893,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6139,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2531 113),Z7007,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3632⟩,⟨⟨(R u79 Z754 79),Z5179,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1900 102),Z6286,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2806,Z7158,Z2806,Z2806⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4348,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1065,(R Z5819 u106 106),Z1065,Z1065⟩,⟨Z2149,Z6611,Z2149,Z2149⟩,⟨(R u127 Z3162 127),(R Z7359 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4747 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1303 26),Z6024,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u102 Z2376 102),Z6766,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3320⟩,⟨⟨(R u15 Z621 15),(R Z4932 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6174 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R Z7048 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3670⟩,⟨⟨(R u79 Z792 79),(R Z5261 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1969 102),(R Z6340 u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u24 Z2872 24),(R Z7176 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3990⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4502,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1130 24),(R Z5844 u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2219,Z6655,Z2219,Z2219⟩,⟨Z3214,Z7481,Z3214,Z3214⟩⟩,⟨⟨(R u1 Z414 1),Z4778,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1395 26),Z6067,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6896,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3432⟩,⟨⟨Z689,(R (R Z5036 u76 76) u106 106),Z689,Z689⟩,⟨Z1782,(R (R Z6206 u82 82) u104 104),Z1782,Z1782⟩,⟨(R u113 Z2633 113),Z7098,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3726⟩,⟨⟨Z925,Z5304,Z925,Z925⟩,⟨Z2001,Z6444,Z2001,Z2001⟩,⟨(R u49 Z2929 49),(R (R Z7199 u82 82) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z976 24),Z5605,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2086,Z6555,Z2086,Z2086⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7254 u82 82) u116 116),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4652 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5955,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2300,Z6700,Z2300,Z2300⟩,⟨(R u127 Z3255 127),Z7677,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4877,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u94 Z1480 94),(R Z6103 u82 82),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2515 49),(R Z6939 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3578⟩,⟨⟨(R u15 Z734 15),(R Z5141 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6236,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2739 113),Z7136,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4242,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5732 u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2137,Z6584,Z2137,Z2137⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z7285 u82 82),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4698,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z6000,Z1280,Z1280⟩,⟨Z2349,Z6738,Z2349,Z2349⟩,⟨(R u127 Z3292 127),(R Z7841 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4898,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6151,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z7029,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3639⟩,⟨⟨(R u15 Z759 15),Z5189,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1907 102),Z6298,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2837 127),Z7162,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4356,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),Z5824,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2153,(R Z6619 u116 116),Z2153,Z2153⟩,⟨(R u127 Z3166 127),(R (R Z7380 u104 104) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4753,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1343,Z6032,Z1343,Z1343⟩,⟨(R u102 Z2388 102),Z6791,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3328⟩,⟨⟨(R u79 Z645 79),(R (R Z4959 u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6184 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z7052 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3690⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5265,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6404,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2880,(R Z7182 u82 82),Z2880,Z2880⟩,Z4002⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4536,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1174,(R Z5851 u106 106),Z1174,Z1174⟩,⟨Z2236,(R Z6663 u116 116),Z2236,Z2236⟩,⟨(R u94 Z3221 94),Z7592,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u65 Z434 65),Z4802,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R Z6076 u104 104),Z1402,Z1402⟩,⟨Z2468,(R Z6901 u82 82),Z2468,Z2468⟩,Z3451⟩,⟨⟨(R Z695 u30 30),(R (R Z5041 u76 76) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1787 u36 36),(R Z6212 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2645 u116 116),(R Z7104 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3735⟩,⟨⟨Z950,Z5451,Z950,Z950⟩,⟨(R Z2024 u104 104),Z6460,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),(R Z7217 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4056 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4094 u76 76) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z964,Z5463,Z964,Z964⟩,⟨Z2038,(R Z6482 u116 116),Z2038,Z2038⟩,⟨Z2965,(R Z7228 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z199 1),Z4552,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1181,Z5859,Z1181,Z1181⟩,⟨Z2242,Z6675,Z2242,Z2242⟩,⟨(R u63 Z3233 63),(R Z7617 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4827,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,Z6087,Z1425,Z1425⟩,⟨Z2476,(R (R Z6910 u82 82) u104 104),Z2476,Z2476⟩,Z3460⟩,⟨⟨(R u94 Z709 94),(R Z5048 u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u100 Z1798 100),(R Z6220 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2673 u36 36) u60 60),Z7110,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4194,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z981 24),Z5640,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2107,Z6562,Z2107,Z2107⟩,⟨(R u127 Z3061 127),(R Z7267 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4660 u106 106),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u24 Z1199 24),Z5968,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2312,(R Z6707 u116 116),Z2312,Z2312⟩,⟨(R u127 Z3260 127),(R Z7752 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4884 u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u94 Z1530 94),Z6123,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2524 49),Z6969,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨(R u79 Z745 79),Z5168,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,Z6260,Z1886,Z1886⟩,⟨(R Z2774 u38 38),Z7147,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5739,Z1023,Z1023⟩,⟨Z2142,Z6595,Z2142,Z2142⟩,⟨(R u63 Z3128 63),(R Z7292 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4733 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1290 26),Z6012,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2358,(R Z6749 u82 82),Z2358,Z2358⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z580,(R Z4917 u76 76),Z580,Z580⟩,⟨Z1606,Z6162,Z1606,Z1606⟩,⟨(R u113 Z2540 113),(R Z7038 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3647⟩,⟨⟨(R u15 Z764 15),Z5219,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1956 102),Z6314,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2849 127),(R Z7167 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4428,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1083 22),Z5832,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2191,Z6628,Z2191,Z2191⟩,⟨(R Z3199 u30 30),(R Z7392 u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z400 u88 88),Z4767,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1376,Z6040,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6842,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3357⟩,⟨⟨(R u79 Z657 79),(R Z5008 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6196 u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2594,Z7067,Z2594,Z2594⟩,Z3699⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5293 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1978,Z6420,Z1978,Z1978⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7187 u82 82),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4112 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R Z5490 u106 106),Z969,Z969⟩,⟨(R (R Z2051 u36 36) u38 38),Z6535,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2986 u60 60),(R Z7234 u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u1 Z207 1),Z4632,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z5883,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2255,Z6683,Z2255,Z2255⟩,⟨(R u127 Z3248 127),Z7632,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z455,(R Z4852 u106 106),Z455,Z455⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6092 u116 116),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2501 u104 104),(R (R Z6914 u82 82) u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3467⟩,⟨⟨(R u94 Z716 94),(R Z5055 u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1817,(R (R Z6224 u82 82) u116 116),Z1817,Z1817⟩,⟨(R u49 Z2713 49),Z7128,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,Z5660,Z985,Z985⟩,⟨Z2125,Z6567,Z2125,Z2125⟩,⟨(R u124 Z3107 124),(R (R Z7277 u82 82) u104 104),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u102 Z282 102),Z4676,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1207 24),Z5984,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2326,Z6713,Z2326,Z2326⟩,⟨(R u63 Z3266 63),Z7761,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z512,Z4889,Z512,Z512⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6132,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2528 113),(R Z6979 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3618⟩,⟨⟨(R u79 Z750 79),(R Z5175 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),Z6276,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2793 102),(R (R Z7155 u104 104) u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4340,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1039,Z5751,Z1039,Z1039⟩,⟨Z2146,(R Z6604 u104 104),Z2146,Z2146⟩,⟨(R u127 Z3152 127),Z7341,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4744 u76 76) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1297 26),(R Z6020 u116 116),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2367,(R (R Z6761 u82 82) u116 116),Z2367,Z2367⟩,Z3317⟩,⟨⟨Z590,(R Z4929 u76 76),Z590,Z590⟩,⟨(R Z1657 u88 88),(R Z6169 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2544 49),(R Z7045 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3663⟩,⟨⟨(R u79 Z786 79),Z5244,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1960 102),Z6335,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2859,Z7172,Z2859,Z2859⟩,Z3980⟩⟩,⟨⟨⟨Z158,Z4460,Z158,Z158⟩,⟨(R u24 (R u22 Z1092 22) 24),(R Z5840 u106 106),(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2212,(R (R Z6644 u104 104) u116 116),Z2212,Z2212⟩,⟨(R Z3203 u30 30),Z7432,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4773,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1392,Z6056,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6886,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3392⟩,⟨⟨Z669,(R Z5031 u76 76),Z669,Z669⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6202 u82 82),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2606 49),Z7080,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3718⟩,⟨⟨(R u26 (R u22 Z882 22) 26),Z5299,(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨Z1984,Z6436,Z1984,Z1984⟩,⟨(R u49 Z2921 49),(R Z7196 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z5503,Z973,Z973⟩,⟨(R (R Z2056 u36 36) u38 38),Z6548,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3018,(R Z7251 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z221 65),Z4640,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1191 24),Z5922,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z6692 u116 116),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u127 Z3252 127),(R (R Z7670 u104 104) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z472,Z4856,Z472,Z472⟩,⟨(R Z1471 u30 30),Z6099,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2505 u104 104),Z6930,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3553⟩,⟨⟨(R u15 Z730 15),Z5070,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1859 100),(R Z6230 u82 82),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2732 113),Z7133,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z989 24),Z5698,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2133 u106 106),(R Z6576 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3116 124),(R Z7281 u82 82),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u102 Z291 102),Z4684,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1273,Z5996,Z1273,Z1273⟩,⟨Z2345,(R Z6731 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3273 63),(R Z7825 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4894,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6140,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R Z7017 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3633⟩,⟨⟨(R u79 Z755 79),Z5183,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1901 102),Z6288,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),Z7159,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4350,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1070 u86 86),(R Z5820 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2150,Z6612,Z2150,Z2150⟩,⟨(R u127 Z3163 127),Z7361,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z353,(R Z4748 u76 76),Z353,Z353⟩,⟨(R u26 Z1304 26),Z6026,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u102 Z2382 102),Z6767,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3321⟩,⟨⟨(R u15 Z622 15),(R Z4933 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6175 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R Z7049 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3680⟩,⟨⟨(R u79 Z793 79),Z5262,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1970 102),Z6342,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2873,(R Z7178 u82 82),Z2873,Z2873⟩,Z3992⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4524,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1167,(R Z5846 u106 106),Z1167,Z1167⟩,⟨Z2223,Z6656,Z2223,Z2223⟩,⟨Z3215,(R Z7486 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z415 1),Z4780,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1396 26),Z6068,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2454,(R Z6898 u116 116),Z2454,Z2454⟩,Z3433⟩,⟨⟨(R Z692 u30 30),(R (R Z5037 u76 76) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1783,(R (R Z6208 u82 82) u104 104),Z1783,Z1783⟩,⟨(R u113 Z2634 113),(R Z7100 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3727⟩,⟨⟨Z940,Z5307,Z940,Z940⟩,⟨Z2002,Z6448,Z2002,Z2002⟩,⟨(R u49 Z2930 49),(R Z7200 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4164 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z977 24),(R Z5625 u106 106),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2095,Z6556,Z2095,Z2095⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7255 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4653 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5956,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2301,(R Z6702 u116 116),Z2301,Z2301⟩,⟨(R u127 Z3256 127),Z7680,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4878,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u94 Z1481 94),(R Z6104 u82 82),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2516 49),Z6941,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3579⟩,⟨⟨(R u15 Z741 15),Z5144,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6242,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u113 Z2744 113),Z7139,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4244,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5733 u106 106),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2138,Z6587,Z2138,Z2138⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z7286 u82 82),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4700,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),(R Z6002 u104 104),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2351,Z6742,Z2351,Z2351⟩,⟨(R u127 Z3293 127),(R Z7846 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4902,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6155,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),Z7032,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3641⟩,⟨⟨(R u15 Z760 15),Z5211,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,Z6302,Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z7163,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4358,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z5825,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2154,(R Z6620 u116 116),Z2154,Z2154⟩,⟨Z3177,(R Z7381 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u24 Z372 24),(R Z4761 u106 106),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1364,(R Z6034 u82 82),Z1364,Z1364⟩,⟨(R u102 Z2389 102),(R Z6811 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3351⟩,⟨⟨(R u79 Z646 79),(R Z4963 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6186 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),Z7058,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3691⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5267,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6410,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7183 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z4004⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4538,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1176 u88 88),Z5853,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2237,(R Z6664 u116 116),Z2237,Z2237⟩,⟨(R u94 Z3222 94),Z7596,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4806 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1405 26),Z6079,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2469,(R Z6902 u82 82),Z2469,Z2469⟩,Z3452⟩,⟨⟨(R Z696 u30 30),(R Z5042 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1788 u36 36),(R Z6215 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2668 u36 36) u60 60),Z7105,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3739⟩,⟨⟨Z951,(R Z5457 u106 106),Z951,Z951⟩,⟨(R Z2025 u104 104),(R Z6468 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),(R Z7218 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4062 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4096 u76 76) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z965,Z5484,Z965,Z965⟩,⟨Z2039,(R Z6484 u116 116),Z2039,Z2039⟩,⟨Z2971,(R Z7229 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z200 1),(R Z4621 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z5863,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2243,Z6676,Z2243,Z2243⟩,⟨(R u63 Z3235 63),Z7622,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4835,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u124 Z1427 124),Z6088,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2477,(R Z6911 u82 82),Z2477,Z2477⟩,Z3462⟩,⟨⟨(R u94 Z711 94),(R Z5050 u76 76),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u100 Z1799 100),(R (R Z6221 u82 82) u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2700,Z7112,Z2700,Z2700⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z982 24),Z5643,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2108,Z6563,Z2108,Z2108⟩,⟨(R u127 Z3062 127),(R (R Z7269 u82 82) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4662 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1200 24),Z5970,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2313,(R Z6708 u116 116),Z2313,Z2313⟩,⟨(R u127 Z3261 127),Z7754,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4885 u106 106),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u94 Z1536 94),Z6124,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2525 113),Z6972,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3614⟩,⟨⟨(R u79 Z746 79),(R Z5172 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1892 u38 38),Z6264,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2782 102),Z7151,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4324,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1025 22),Z5740,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2143,Z6596,Z2143,Z2143⟩,⟨(R u63 Z3138 63),Z7305,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4734 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1291 26),Z6015,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2360,(R Z6751 u82 82),Z2360,Z2360⟩,(R u127 Z3298 127)⟩,⟨⟨Z581,(R Z4918 u76 76),Z581,Z581⟩,⟨(R Z1629 u30 30),Z6163,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2541,(R Z7041 u82 82),Z2541,Z2541⟩,Z3649⟩,⟨⟨(R u15 Z765 15),Z5221,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1957 102),Z6316,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2850 127),Z7169,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4444 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1086 22),Z5834,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2192,(R Z6632 u104 104),Z2192,Z2192⟩,⟨(R Z3200 u30 30),(R Z7395 u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z401 u104 104),Z4769,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1388,Z6042,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6847,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3359⟩,⟨⟨(R u79 Z658 79),(R Z5009 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6198 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2596 49),Z7069,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3701⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5294 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1980,(R Z6424 u104 104),Z1980,Z1980⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7190 u82 82),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4122,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z5491 u106 106),Z970,Z970⟩,⟨(R (R Z2052 u36 36) u38 38),Z6536,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u124 Z2992 124),(R (R Z7235 u82 82) u116 116),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u1 Z211 1),Z4634,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 Z1187 24),(R Z5886 u82 82),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6684,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u127 Z3249 127),Z7646,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z459,Z4853,Z459,Z459⟩,⟨Z1447,Z6094,Z1447,Z1447⟩,⟨(R Z2502 u104 104),(R Z6915 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3498⟩,⟨⟨(R u94 Z717 94),Z5058,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u100 Z1846 100),(R Z6226 u82 82),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2719 49),Z7129,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z5683,Z986,Z986⟩,⟨Z2128,Z6568,Z2128,Z2128⟩,⟨(R u124 Z3109 124),(R Z7278 u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z284,Z4678,Z284,Z284⟩,⟨Z1235,Z5991,Z1235,Z1235⟩,⟨Z2342,(R Z6714 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3267 63),Z7762,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4890,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6135,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2529 113),Z6980,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3619⟩,⟨⟨(R u79 Z751 79),(R Z5177 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,Z6280,Z1897,Z1897⟩,⟨(R u102 Z2796 102),(R Z7156 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4342 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1063,(R Z5817 u106 106),Z1063,Z1063⟩,⟨Z2147,Z6607,Z2147,Z2147⟩,⟨(R u127 Z3153 127),Z7356,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4745 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1298 26),Z6022,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2369 u38 38),(R Z6762 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3318⟩,⟨⟨Z591,(R (R Z4930 u76 76) u106 106),Z591,Z591⟩,⟨Z1659,(R Z6170 u82 82),Z1659,Z1659⟩,⟨(R u49 Z2545 49),(R (R Z7046 u82 82) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3665⟩,⟨⟨(R u79 Z787 79),Z5255,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1967 102),Z6336,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2865,(R Z7173 u82 82),Z2865,Z2865⟩,Z3982⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4468,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u22 Z1095 22),(R Z5842 u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2214,(R Z6648 u104 104),Z2214,Z2214⟩,⟨(R u94 Z3210 94),Z7451,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4776,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1393,Z6063,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6891,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3417⟩,⟨⟨Z671,(R Z5032 u76 76),Z671,Z671⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6203 u82 82),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2610 49),Z7081,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3719⟩,⟨⟨Z917,Z5300,Z917,Z917⟩,⟨Z1990,(R Z6438 u116 116),Z1990,Z1990⟩,⟨(R u49 Z2926 49),(R Z7197 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4140,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z974,Z5507,Z974,Z974⟩,⟨Z2083,Z6551,Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z7252 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4648,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1192 24),(R Z5926 u104 104),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6695,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u127 Z3253 127),(R Z7671 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4858,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u94 Z1478 94),Z6100,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2509 49),Z6934,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3572⟩,⟨⟨(R u15 Z731 15),Z5099,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z6231 u82 82),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u113 Z2733 113),(R Z7134 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4238,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,(R Z5725 u106 106),Z990,Z990⟩,⟨(R Z2134 u106 106),Z6580,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 (R Z3118 u116 116) 124),(R Z7283 u82 82),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R Z294 u86 86),Z4692,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1274,Z5998,Z1274,Z1274⟩,⟨Z2347,Z6735,Z2347,Z2347⟩,⟨(R u63 Z3274 63),Z7835,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4895,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6144 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R Z7020 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3635⟩,⟨⟨(R u79 Z757 79),Z5186,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1905 102),Z6290,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),(R Z7160 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4352,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),(R Z5822 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2151,Z6615,Z2151,Z2151⟩,⟨(R u127 Z3164 127),(R Z7374 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4750 u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1308 26),Z6028,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u102 Z2383 102),(R Z6776 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3324⟩,⟨⟨(R u15 Z633 15),(R Z4934 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6176 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z7050 u82 82) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3686⟩,⟨⟨(R u79 Z794 79),Z5263,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6344,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u24 Z2875 24),(R Z7180 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3998⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4528 u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1168,(R Z5847 u106 106),Z1168,Z1168⟩,⟨Z2229,Z6659,Z2229,Z2229⟩,⟨(R u94 Z3218 94),Z7488,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u1 Z424 1),Z4781,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1397 26),Z6071,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2465,Z6899,Z2465,Z2465⟩,Z3434⟩,⟨⟨Z693,(R (R Z5038 u76 76) u106 106),Z693,Z693⟩,⟨Z1785,(R Z6210 u82 82),Z1785,Z1785⟩,⟨(R u113 Z2635 113),Z7101,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3729⟩,⟨⟨Z948,Z5311,Z948,Z948⟩,⟨Z2015,Z6454,Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R Z7201 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4176,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,(R Z5634 u106 106),Z978,Z978⟩,⟨Z2096,(R Z6558 u116 116),Z2096,Z2096⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7256 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4656 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z5960,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2302,(R Z6703 u116 116),Z2302,Z2302⟩,⟨(R u127 Z3257 127),(R Z7685 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z481,Z4879,Z481,Z481⟩,⟨(R u94 Z1482 94),Z6106,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2517 49),(R Z6943 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3589⟩,⟨⟨(R u79 Z742 79),Z5145,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6244,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u113 Z2745 113),Z7140,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4252,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5734 u106 106),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2139,Z6588,Z2139,Z2139⟩,⟨(R u124 (R Z3123 u116 116) 124),(R (R Z7287 u82 82) u116 116),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u15 Z315 15),Z4710,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1283 u90 90),(R Z6004 u104 104),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2352,Z6746,Z2352,Z2352⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z562 u76 76),(R Z4910 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6156,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R Z7034 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3642⟩,⟨⟨(R u15 Z761 15),Z5214,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1917,Z6304,Z1917,Z1917⟩,⟨(R u127 Z2841 127),(R Z7164 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4360,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z5828,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2155,Z6623,Z2155,Z2155⟩,⟨Z3189,(R Z7385 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z375,Z4763,Z375,Z375⟩,⟨Z1366,(R Z6035 u82 82),Z1366,Z1366⟩,⟨(R u102 Z2394 102),Z6817,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3352⟩,⟨⟨(R u79 Z647 79),(R Z4988 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6188 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),Z7062,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3692⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5285 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1975 102),Z6411,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7184 u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z4006⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4540,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1177 u88 88),Z5854,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2238,Z6667,Z2238,Z2238⟩,⟨(R u94 Z3223 94),Z7600,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z440 65),Z4807,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1406 26),Z6080,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2471,(R Z6905 u82 82),Z2471,Z2471⟩,Z3454⟩,⟨⟨(R Z697 u30 30),(R Z5043 u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1789 u36 36),(R Z6216 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2670 u36 36),Z7106,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3741⟩,⟨⟨Z952,Z5458,Z952,Z952⟩,⟨(R Z2027 u104 104),Z6472,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z7220 u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4064 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25954 ok25954)
