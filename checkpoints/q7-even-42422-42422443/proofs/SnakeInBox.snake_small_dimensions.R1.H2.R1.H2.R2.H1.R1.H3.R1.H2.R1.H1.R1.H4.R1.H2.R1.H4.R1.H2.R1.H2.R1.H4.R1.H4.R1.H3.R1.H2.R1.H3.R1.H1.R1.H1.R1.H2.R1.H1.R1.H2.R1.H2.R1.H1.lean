import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s33078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 90167738761252) (lf 57349)) (node (lf 10805813393) (lf 1116992771199516696) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929465358) (lf 9150666044325327929434) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 129750157590623) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 900799099506311300) (lf 1597484) (lf 828760193340211250) (lf 900799099506311300)) (node (lf 11745452175) (lf 8043744272225569259548) (lf 11745452175) (lf 11745452175)) (node (lf 135804116164807) (lf 860278798225293332) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332411) (lf 8117234002149041668108) (lf 8255332411) (lf 8255332411))) (node (node (lf 720655664502898824) (lf 927848738104918074) (lf 6979977284) (lf 720655664502898824)) (node (lf 135802102669463) (lf 119860592590926) (lf 135802102669463) (lf 135802102669463)) (node (lf 761885) (lf 122606687518758) (lf 761885) (lf 761885)) (node (lf 17249018097) (lf 945832894541742092) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627475) (lf 810727102059282448) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 109963242897460) (lf 581699) (lf 581699)) (node (lf 15839568036) (lf 990900782491205702) (lf 15839568036) (lf 15839568036)) (node (lf 3408193) (lf 990873288056635412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3408255) (lf 828753595465138214) (lf 1335435)) (node (lf 10773348927598900822020) (lf 1080977167783411736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7584096337) (lf 909832137216704520) (lf 7584096337) (lf 7584096337)) (node (lf 16577880275) (lf 8707529810309797806088) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 14362894422) (lf 101160439021624) (lf 11476787339)) (node (lf 30240126951443) (lf 16107044908) (lf 30240126951443) (lf 30240126951443)) (node (lf 8120967257) (lf 945837291984273428) (lf 8120967257) (lf 8120967257)) (node (lf 14020102025499227619436) (lf 7969741114352389636108) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1220629) (lf 138551888470140) (lf 129750157590596) (lf 1220629)) (node (lf 66524279136281) (lf 819750793317302316) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 105015306780722) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 7453223277486374420500) (lf 3375377) (lf 3375377))) (node (node (lf 121506572230805) (lf 8043744265628499492880) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 1080966172667019322) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361844068098148) (lf 1062960575552520266) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359055) (lf 81371645935636) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9463472261) (lf 1080971122617221136) (lf 91266445082662) (lf 9463472261)) (node (lf 1035923583015338118) (lf 102265050841116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8929206034056095482002) (lf 860278797688422412) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 8707628889501600137224) (lf 8121147447) (lf 8121147447))) (node (node (lf 79174300680324) (lf 13423108140) (lf 101162049732664) (lf 79174300680324)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 860280998322323492) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 828739302619283468) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 1080983770423492698) (lf 990902976481296458) (lf 3691192343)) (node (lf 32439015923739) (lf 102258876825644) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 122608834625604) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490079) (lf 801722102901522452) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 12080021528) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 1135039055815114816) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 7785406544) (lf 1941613) (lf 1941613)) (node (lf 3293529) (lf 801730898189238308) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13355786375) (lf 131954482479128) (lf 1062942977796112426) (lf 13355786375)) (node (lf 1053944579064422562) (lf 8855256896282189807644) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852466197) (lf 1004418175020449804) (lf 7852466197) (lf 7852466197)) (node (lf 66528305946681) (lf 7969903241739952013320) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892968591) (lf 1008913530592428078) (lf 1062950674914705464) (lf 13892968591)) (node (lf 99517816152213) (lf 1638464) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321755) (lf 990896932388569124) (lf 6510321755) (lf 6510321755)) (node (lf 1958079) (lf 8707754992490189996044) (lf 1958079) (lf 1958079))) (node (node (lf 48932092846089) (lf 900805697044971536) (lf 129750157590608) (lf 48932092846089)) (node (lf 12483723420) (lf 1008919572671741996) (lf 12483723420) (lf 12483723420)) (node (lf 1925315) (lf 122610311200836) (lf 1925315) (lf 1925315)) (node (lf 3506477) (lf 945837291111743508) (lf 3506477) (lf 3506477))) (node (node (lf 1237135) (lf 117653515894808) (lf 1237135) (lf 1237135)) (node (lf 6241787973) (lf 1117024662405972080) (lf 6241787973) (lf 6241787973)) (node (lf 138554573168868) (lf 118760074444888) (lf 138554573168868) (lf 138554573168868)) (node (lf 3309923) (lf 990882084149559332) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 155655) (lf 3506553) (lf 8117540260117842952228) (lf 155655)) (node (lf 303139) (lf 1080966172666970136) (lf 303139) (lf 303139)) (node (lf 131405532717199) (lf 9298276037806919712880) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 6272523563778688778248) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 109960827576452) (lf 12215148598) (lf 97861904138290) (lf 109960827576452)) (node (lf 131403384971431) (lf 9150593952646429409308) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571270) (lf 1004403881905946644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 738667309266403340) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570256915) (lf 1080971125435793466) (lf 990907372917112900) (lf 5570256915)) (node (lf 135801968320663) (lf 123159664394326) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977949) (lf 93464864260138) (lf 123709890977949) (lf 123709890977949)) (node (lf 3162371) (lf 972854492306014220) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 109960826978320) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 1008916279774150708) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1062958376529264710) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 7969939277134040809492) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 107212047581200) (lf 8117396146029278461990) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 1135024762163740696) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396716473473078771728) (lf 945830694914506760) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16309182643) (lf 6789140484234552836104) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 15033983072) (lf 101162049634360) (lf 13624500363)) (node (lf 102816619602099) (lf 100067235512366) (lf 102816619602099) (lf 102816619602099)) (node (lf 12691900407449987498008) (lf 990896931314827284) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 14020102025498824900700) (lf 7305676342096147333132) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 29138736029701) (lf 1008919579315667022) (lf 945866977925791818) (lf 29138736029701)) (node (lf 66524816023577) (lf 837768490630152236) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 101161445654584) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 8707601874500905631764) (lf 3424537) (lf 3424537))) (node (node (lf 88521223348365) (lf 9298167898639304491024) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466154191170060422) (lf 123158724870208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960491) (lf 122609103437898) (lf 7449960491) (lf 7449960491)) (node (lf 3211601) (lf 7305658340891777351716) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 10939105304) (lf 8707836071577133973542) (lf 11074117765)) (node (lf 32438747504683) (lf 117658213859356) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973368853) (lf 1004403881369075724) (lf 5973368853) (lf 5973368853)) (node (lf 16712130775) (lf 828737103596027912) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 119859854393388) (lf 8117513249515194957880) (lf 1171471)) (node (lf 29140480991253) (lf 113261912113206) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 105014366863396) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 8707691942095406694412) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 1135030264486920288) (lf 990907372917112912) (lf 14429642899)) (node (lf 12550824091) (lf 119852807749676) (lf 12550824091) (lf 12550824091)) (node (lf 876647) (lf 5369266239) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 801722105317441556) (lf 3260709) (lf 3260709))) (node (node (lf 188431) (lf 1638424) (lf 188431) (lf 188431)) (node (lf 1053962173196812426) (lf 1117005970708299854) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389533805) (lf 1004423677276291154) (lf 8389533805) (lf 8389533805)) (node (lf 3490139) (lf 801730901410463780) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 990885382684540970) (lf 13355901063)) (node (lf 24741897609229) (lf 963856087936139292) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852302357) (lf 990868890211549196) (lf 7852302357) (lf 7852302357)) (node (lf 136905775325369) (lf 1062924286098538504) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 44531361882121) (lf 963877534721294388) (lf 1062958370958917700) (lf 44531361882121)) (node (lf 12148056213) (lf 15033172032) (lf 12148056213) (lf 12148056213)) (node (lf 8389369947) (lf 105014367256612) (lf 8389369947) (lf 8389369947)) (node (lf 8658067569) (lf 7969903243938975268876) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252200188107210760) (lf 100065222246416) (lf 8707854110164899299410) (lf 84628054252200188107210760)) (node (lf 532543) (lf 1117012562409111596) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 129755190755396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227955) (lf 1062930883168206868) (lf 3227955) (lf 3227955))) (node (node (lf 8191210140627507527822) (lf 136347495268376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241787917) (lf 8265123242996786741326) (lf 6241787917) (lf 6241787917)) (node (lf 7584211023) (lf 122610042962008) (lf 7584211023) (lf 7584211023)) (node (lf 3309929) (lf 891802891542118436) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 990882085760368676) (lf 1204357)) (node (lf 1351843) (lf 136347495432216) (lf 1351843) (lf 1351843)) (node (lf 1071978770998018190) (lf 860277697908342792) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323209296) (lf 7969624018563054534664) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5033271307) (lf 1597504) (lf 1062947375842721842) (lf 5033271307)) (node (lf 1425552) (lf 12080021548) (lf 1425552) (lf 1425552)) (node (lf 9076798001593970114710) (lf 891817739512496148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 7969732107153134878732) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 136352529055808) (lf 990910671452045380) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 136354072559706) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160135155868) (lf 105014769909802) (lf 123160135155868) (lf 123160135155868)) (node (lf 3293443) (lf 990868891620835340) (lf 3293443) (lf 3293443))) (node (node (lf 10477894764999764770828) (lf 1116971880478670864) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12027736546106338197510) (lf 1080963973643763766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 122609103142986) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 945837293393559572) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 878297594512916496) (lf 91264834371622) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 1117015860944044056) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5839151123) (lf 105012488208392) (lf 5839151123) (lf 5839151123)) (node (lf 8389599349) (lf 738665111048454152) (lf 8389599349) (lf 8389599349))) (node (node (lf 24740957921293) (lf 16644595832) (lf 891813888269008952) (lf 24740957921293)) (node (lf 102816619585683) (lf 123156980039726) (lf 102816619585683) (lf 102816619585683)) (node (lf 136904298930377) (lf 81370840555540) (lf 136904298930377) (lf 136904298930377)) (node (lf 141304224653533) (lf 765688909446594572) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99516339626117) (lf 1135020368882270286) (lf 1062960569982255178) (lf 99516339626117)) (node (lf 136901614297269) (lf 1008905279020367916) (lf 136901614297269) (lf 136901614297269)) (node (lf 106390194929471084095537184) (lf 972882535221231672) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3391773) (lf 747678907372978196) (lf 3391773) (lf 3391773))) (node (node (lf 14832378013) (lf 85766202163224) (lf 14832378013) (lf 14832378013)) (node (lf 118760746303624) (lf 1008919572671742016) (lf 118760746303624) (lf 118760746303624)) (node (lf 16846266603) (lf 122610042732624) (lf 16846266603) (lf 16846266603)) (node (lf 3162451) (lf 765702101170208804) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1006706695) (lf 13086752792) (lf 7305739408983605051434) (lf 1006706695)) (node (lf 90068884532267570048622626) (lf 136349911810076) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7852417093) (lf 891789698409218060) (lf 7852417093) (lf 7852417093)) (node (lf 16577781975) (lf 828737106011947016) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 136352529055788) (lf 8117540271112959230008) (lf 9731956875)) (node (lf 64325255864357) (lf 138550679928886) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407790235) (lf 909817291058266148) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 945832893065232396) (lf 2056439) (lf 2056439))) (node (node (lf 963870385950048390) (lf 9663873040) (lf 118754235842640) (lf 963870385950048390)) (node (lf 16845856923) (lf 138546787123244) (lf 16845856923) (lf 16845856923)) (node (lf 1925349) (lf 115461539381316) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 7969822183543728963604) (lf 3211559) (lf 3211559))) (node (node (lf 1319063) (lf 15033171992) (lf 1319063) (lf 1319063)) (node (lf 7315529803) (lf 1117010368754810966) (lf 7315529803) (lf 7315529803)) (node (lf 110016824881924623630630956) (lf 1062964973599031378) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408225) (lf 828752498369429540) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9739988966106397196292) (lf 927848736091652124) (lf 945849387216158762) (lf 9739988966106397196292)) (node (lf 1351104630041640972) (lf 1134992876326354972) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 103367511432038939215151126) (lf 1062954524816015372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315055288) (lf 6051198665889813790732) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10035389081661512728584) (lf 927841589735833654) (lf 972888576092618820) (lf 10035389081661512728584)) (node (lf 31339772796951) (lf 13826064462) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605853) (lf 122606687125542) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 909804098328018956) (lf 8658034785) (lf 8658034785))) (node (node (lf 1946378251) (lf 123154966773776) (lf 990910672257384536) (lf 1946378251)) (node (lf 1564859) (lf 1117024657037197356) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 7785406532) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 891794097865015316) (lf 3424567) (lf 3424567))) (node (node (lf 4362346525) (lf 819754091852234776) (lf 4362346525) (lf 4362346525)) (node (lf 7315431437) (lf 8265123247394833252438) (lf 7315431437) (lf 7315431437)) (node (lf 16175194343) (lf 120959097798748) (lf 16175194343) (lf 16175194343)) (node (lf 3375473) (lf 909817291662245924) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 6789167522324991524902) (lf 1204359)) (node (lf 1351717) (lf 123158724870168) (lf 1351717) (lf 1351717)) (node (lf 5436465169) (lf 105012487815176) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 6789068426640514777096) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 1638595) (lf 97864320352306) (lf 9597722763)) (node (lf 16107552912) (lf 1638444) (lf 16107552912) (lf 16107552912)) (node (lf 5973401625) (lf 105013293219860) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 6272640659568023879692) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 123158725681248) (lf 1062970465587003460) (lf 12013756563)) (node (lf 31339772813337) (lf 136355548954736) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 891817741525762098) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 6272631656766815633428) (lf 3178761) (lf 3178761))) (node (node (lf 10478164980977407000588) (lf 1008916277358231568) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 113812943986823) (lf 9150566945342316298294) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860044900) (lf 1004421477716131914) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162443) (lf 972858891157831700) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 927831143100301328) (lf 891803991053746214) (lf 4630618117)) (node (lf 127005875364007) (lf 1135043453861691416) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970954113218) (lf 1004384090159480844) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389566517) (lf 765686708007419912) (lf 8389566517) (lf 8389566517))) (node (node (lf 86321394720907) (lf 102259078152236) (lf 8707773031077955321912) (lf 86321394720907)) (node (lf 8929061901273753084066) (lf 113261777895476) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1117015867454570696) (lf 1062972117538930708) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153060609606910172) (lf 801717707270930444) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 98966046916740) (lf 1117010368419266646) (lf 945866980207509578) (lf 98966046916740)) (node (lf 136351858475188) (lf 963870381587218476) (lf 136351858475188) (lf 136351858475188)) (node (lf 123709890961569) (lf 105015709433912) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522845) (lf 6789167512429386874900) (lf 3522845) (lf 3522845))) (node (node (lf 14832345229) (lf 1080949679992307736) (lf 14832345229) (lf 14832345229)) (node (lf 1663051) (lf 1080983764853276736) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 129755190755408) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 7969759141945038684196) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4765048839) (lf 117660831105048) (lf 8707691958588081111082) (lf 4765048839)) (node (lf 102816082649227) (lf 1134992876326191132) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852499033) (lf 1004413776973873164) (lf 7852499033) (lf 7852499033)) (node (lf 2039929) (lf 74774575874056) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 109964250431534) (lf 990893080071340088) (lf 11745222795)) (node (lf 101716973740197) (lf 119859250413626) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029609626) (lf 945860936114782244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 1062926485121695756) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 1008885487810838544) (lf 1062970465587003472) (lf 31337759285257)) (node (lf 12550840477) (lf 123158724870188) (lf 12550840477) (lf 12550840477)) (node (lf 1925351) (lf 118753631862852) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 828743703081713684) (lf 3244331) (lf 3244331))) (node (node (lf 1269911) (lf 98959536521240) (lf 1269911) (lf 1269911)) (node (lf 5033730061) (lf 1135026966287581274) (lf 5033730061) (lf 5033730061)) (node (lf 1135039063399416036) (lf 115456506323026) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3514795) (lf 909817289648930852) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188963496839159812) (lf 1080971123422527516) (lf 8707854088174666743850) (lf 1188963496839159812)) (node (lf 1433647) (lf 1080973872201596956) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 76973599350796) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 7453151215494289850380) (lf 2056315) (lf 2056315))) (node (node (lf 88520417976457) (lf 1008913531129298998) (lf 111058459639876) (lf 88520417976457)) (node (lf 101717107957911) (lf 16107765872) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 1004421475300212774) (lf 8389402717) (lf 8389402717)) (node (lf 8657838145) (lf 76972793921548) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361555) (lf 109960826814480) (lf 1062970466124005468) (lf 10537361555)) (node (lf 1441222253865320504) (lf 8264961095818015064110) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7852564549) (lf 122608834707526) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 8707773011286746021908) (lf 3359035) (lf 3359035))) (node (node (lf 6509830169) (lf 1116991671687872536) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 9150593984532266614870) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 129749620686943) (lf 16040943791) (lf 16040943791)) (node (lf 3506545) (lf 972867685371740196) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 8117513238520078680100) (lf 155653)) (node (lf 15100813469) (lf 1135007169977434136) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929432590) (lf 9298276025712291807322) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 129757338304620) (lf 1974385) (lf 1974385))) (node (node (lf 900799099506311300) (lf 11678277678) (lf 7969822200036403380274) (lf 900799099506311300)) (node (lf 16040452267) (lf 8265123215508996046876) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 860280997248581652) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 8707529812508821061644) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 963877535123947578) (lf 129749620490308) (lf 1204243)) (node (lf 100617327796375) (lf 123159127523406) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 860285396771553322) (lf 8389369885) (lf 8389369885)) (node (lf 17249018081) (lf 8707809035685718540300) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111123) (lf 819734301314039824) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 1008905279020466228) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 990900776048754758) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 81370840432660) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3473791) (lf 7305739406784581795878) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 981902372551442456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6510223377) (lf 909801897895477256) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 666607519426314248) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 14631067738) (lf 945857082321043512) (lf 13624270987)) (node (lf 32439284424723) (lf 16643981356) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510288921) (lf 1004418175557320724) (lf 6510288921) (lf 6510288921)) (node (lf 14020102025499227619420) (lf 8707610877302113878028) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1677893651) (lf 963883583041880142) (lf 990900775847329862) (lf 1677893651)) (node (lf 35737953542169) (lf 837765192095219756) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843423) (lf 97864320278578) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 738671708118220820) (lf 3457297) (lf 3457297))) (node (node (lf 10537361549) (lf 8265123208911926280208) (lf 10537361549) (lf 10537361549)) (node (lf 8486466157489772093634) (lf 9298167921729048674362) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 1062960569982378058) (lf 1925227) (lf 1925227)) (node (lf 3440975) (lf 1062930883705405460) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10000343173) (lf 1135014318145765392) (lf 1062940778772955174) (lf 10000343173)) (node (lf 1035927981061849222) (lf 10469507100) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241853523) (lf 1004393985764278284) (lf 6241853523) (lf 6241853523)) (node (lf 7986667575) (lf 801715508247674888) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771571798154) (lf 13423370284) (lf 1062950674377605176) (lf 85771571798154)) (node (lf 31339638579237) (lf 102266795671606) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139091) (lf 860285396368900132) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 7969822179145682452492) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 1135026965952036954) (lf 1062960569982451786) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 13422297132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214564909216) (lf 111063492804676) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178789) (lf 7748434233061047418900) (lf 3178789) (lf 3178789))) (node (node (lf 778273) (lf 12214255640) (lf 778273) (lf 778273)) (node (lf 1053962173398212802) (lf 981897981886939214) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194667) (lf 14966227024) (lf 7584194667) (lf 7584194667)) (node (lf 3359067) (lf 7453286336677250744356) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208351879) (lf 136352529055768) (lf 891806191687614506) (lf 11208351879)) (node (lf 1053937981793255562) (lf 9150404801462079504412) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852499013) (lf 972882532268441612) (lf 7852499013) (lf 7852499013)) (node (lf 66527500640313) (lf 8707773004689676255240) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187857) (lf 1080971124630487086) (lf 909835981346619460) (lf 1187857)) (node (lf 12416622757) (lf 13825065024) (lf 12416622757) (lf 12416622757)) (node (lf 68725987057755) (lf 990882084351082532) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 891789699818504204) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84628054144109948558278664) (lf 9297861653864642740240) (lf 8117540285406610391122) (lf 84628054144109948558278664)) (node (lf 16912957620) (lf 1135020364117164076) (lf 16912957620) (lf 16912957620)) (node (lf 1925283) (lf 12818645060) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 972858889278619668) (lf 3359023) (lf 3359023))) (node (node (lf 1826967) (lf 119852807585816) (lf 1826967) (lf 1826967)) (node (lf 7315529797) (lf 1135039060915486832) (lf 7315529797) (lf 7315529797)) (node (lf 1957999) (lf 118754235899992) (lf 1957999) (lf 1957999)) (node (lf 3342691) (lf 90166933356580) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8707836070477622345764) (lf 77978150488493595035746308)) (node (lf 319523) (lf 119852807749656) (lf 319523) (lf 319523)) (node (lf 1071978770998051014) (lf 12818571332) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084153425) (lf 6789032397843495747592) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1138699) (lf 13087719478) (lf 97864320057394) (lf 1138699)) (node (lf 131403384971407) (lf 9298239962830412316700) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191327264458147414166) (lf 105013293121556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 7305649320498383061004) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570453523) (lf 1135014320964337722) (lf 115455700910148) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 136353804124246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 105014769614890) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 8707836057283482812428) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 927820693310537744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 8043744285419708792884) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 108864469893190) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 8117513229723985657876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 878287698908119056) (lf 8707691956389057855526) (lf 1089541)) (node (lf 1026919682161262724) (lf 1008926169741606936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728595) (lf 1004421473286946824) (lf 1728595) (lf 1728595)) (node (lf 1126035163082014898) (lf 738665110243147784) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 7453250302387237781643) (lf 16107462768) (lf 1062950674377506872) (lf 7453250302387237781643)) (node (lf 100617462112403) (lf 102266258800686) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709622509769) (lf 990873288258060308) (lf 123709622509769) (lf 123709622509769)) (node (lf 139105067180253) (lf 765688907835981836) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3556974613) (lf 1080977173353726030) (lf 972888576092667978) (lf 3556974613)) (node (lf 11511308769138242404404) (lf 98960341893164) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1843297) (lf 891817741928415288) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 738671710534139924) (lf 3490073) (lf 3490073))) (node (node (lf 10805813397) (lf 10469212184) (lf 10805813397) (lf 10805813397)) (node (lf 8486466157489704943750) (lf 131954818023488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266859) (lf 115455096930384) (lf 8255266859) (lf 8255266859)) (node (lf 3244369) (lf 747687703466000420) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 13086588952) (lf 1062940778773151782) (lf 11074183301)) (node (lf 58827026571307) (lf 119857237147676) (lf 58827026571307) (lf 58827026571307)) (node (lf 6241804357) (lf 105012756250636) (lf 6241804357) (lf 6241804357)) (node (lf 16712130743) (lf 7969822176946659196936) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 123156241842220) (lf 945857083797553208) (lf 3154255887)) (node (lf 64324987412517) (lf 123157516910646) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855819) (lf 90166329376804) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 828739305035202572) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 1117024662070427760) (lf 1062964968028782672) (lf 12282159239)) (node (lf 16845856947) (lf 123151745286188) (lf 16845856947) (lf 16845856947)) (node (lf 942183) (lf 12818448452) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 828743699860488212) (lf 3309861) (lf 3309861))) (node (node (lf 516111) (lf 13825064984) (lf 516111) (lf 516111)) (node (lf 8634058124478159274122) (lf 1135020369217814606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 115461539561554) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539291) (lf 828752495953510436) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13356032135) (lf 85766403620892) (lf 93465468338218) (lf 13356032135)) (node (lf 59926403964965) (lf 1008892084880932892) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761367) (lf 1004423672578670604) (lf 1761367) (lf 1761367)) (node (lf 141303956054201) (lf 74774575972360) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10035172900632860393480) (lf 1008913530995081268) (lf 108859436351556) (lf 10035172900632860393480)) (node (lf 828761849185206420) (lf 16107044928) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6241869853) (lf 122606553301028) (lf 6241869853) (lf 6241869853)) (node (lf 8658067553) (lf 8117477196528920117260) (lf 8658067553) (lf 8658067553))) (node (node (lf 84628054252200188107194376) (lf 9664200720) (lf 990907374527807570) (lf 84628054252200188107194376)) (node (lf 516155) (lf 1080987063388209196) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 129749620613188) (lf 1876069) (lf 1876069)) (node (lf 3309875) (lf 81371645640724) (lf 3309875) (lf 3309875))) (node (node (lf 1318945) (lf 138546786959384) (lf 1318945) (lf 1318945)) (node (lf 7315529741) (lf 9150593980134220103758) (lf 7315529741) (lf 7315529741)) (node (lf 7584210991) (lf 120953259155548) (lf 7584210991) (lf 7584210991)) (node (lf 3342697) (lf 891802893152731172) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1062939679261524004) (lf 1335429)) (node (lf 1368227) (lf 138546787123224) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 860280996443275272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 8707493781512778776584) (lf 16175194349) (lf 16175194349))) (node (node (lf 2885804043) (lf 1638435) (lf 97864320155698) (lf 2885804043)) (node (lf 1966254) (lf 12214255660) (lf 1966254) (lf 1966254)) (node (lf 1777753) (lf 909832138022010900) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 8117306059743079727116) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161191059) (lf 113263121031246) (lf 1062968266563715140) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 131956428636256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 860288695843356722) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3449251) (lf 1062926485121990668) (lf 3449251) (lf 3449251))) (node (node (lf 85837127537679366701088780) (lf 1134986279256588304) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504384708614) (lf 1116992771199598646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 945866978798223434) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 8117540251321749930004) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 878300893047848976) (lf 945847186716393510) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1135030259721961496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438020456222074355730) (lf 122604674252808) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867061) (lf 8707601867903835865096) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1946296333) (lf 16912769148) (lf 8707755016679445807160) (lf 1946296333)) (node (lf 133603213631667) (lf 100067638165556) (lf 133603213631667) (lf 133603213631667)) (node (lf 123159866687688) (lf 122605479460884) (lf 123159866687688) (lf 123159866687688)) (node (lf 17249050861) (lf 8707628891700623392780) (lf 17249050861) (lf 17249050861))) (node (node (lf 810733704834072708) (lf 981902379597906006) (lf 111058459689034) (lf 810733704834072708)) (node (lf 12416630964) (lf 1135006070465789996) (lf 12416630964) (lf 12416630964)) (node (lf 106390194929471084095471648) (lf 1004421476508172344) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3440925) (lf 7748380189865518874644) (lf 3440925) (lf 3440925))) (node (node (lf 10537312397) (lf 109961631989784) (lf 10537312397) (lf 10537312397)) (node (lf 13490503816) (lf 1080977167783411776) (lf 13490503816) (lf 13490503816)) (node (lf 15906726091) (lf 120959097602128) (lf 15906726091) (lf 15906726091)) (node (lf 3195219) (lf 7305676355290286866468) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1543577607) (lf 13423370264) (lf 828755795293700138) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 138548935098396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5570600981) (lf 1004411577950584844) (lf 5570600981) (lf 5570600981)) (node (lf 16577781943) (lf 74772159954952) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 138551552344108) (lf 972878681561825336) (lf 9731956871)) (node (lf 64325255864341) (lf 12482773050) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675210) (lf 1004413778584485924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 972854491232108556) (lf 2056431) (lf 2056431))) (node (node (lf 13745439023113) (lf 810727101253746704) (lf 1062968266563715152) (lf 13745439023113)) (node (lf 102816351084699) (lf 113263120072748) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 115455096930372) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 8117396136133673811988) (lf 3309863) (lf 3309863))) (node (node (lf 1319055) (lf 16107044888) (lf 1319055) (lf 1319055)) (node (lf 5436432397) (lf 1135024767264325718) (lf 5436432397) (lf 5436432397)) (node (lf 139104396091627) (lf 1062964968028889170) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440993) (lf 8707691955289546227748) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188959098322862084) (lf 963877533110681628) (lf 8707809052178392956970) (lf 1188959098322862084)) (node (lf 1351139264859291684) (lf 927851484870721564) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 103367511432038939215052822) (lf 1062926485121916940) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905708208312) (lf 6272559594774731063308) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10035389081661512712200) (lf 927848737836482614) (lf 990902974870536260) (lf 10035389081661512712200)) (node (lf 65424767508531) (lf 14362935382) (lf 65424767508531) (lf 65424767508531)) (node (lf 794717) (lf 909832139229970470) (lf 794717) (lf 794717)) (node (lf 8658034753) (lf 945832893065330700) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959660571) (lf 136349106503696) (lf 8707854113463434182744) (lf 3959660571)) (node (lf 1564855) (lf 1135043453861691436) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 14966227012) (lf 7047258149) (lf 7047258149)) (node (lf 3178809) (lf 909808493958610964) (lf 3178809) (lf 3178809))) (node (node (lf 6509830173) (lf 98960341893144) (lf 6509830173) (lf 6509830173)) (node (lf 7315628045) (lf 8855419057754612645974) (lf 7315628045) (lf 7315628045)) (node (lf 16175194319) (lf 120954064461916) (lf 16175194319) (lf 16175194319)) (node (lf 3441009) (lf 8707773020082839044132) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 7305676356389798494246) (lf 1335431)) (node (lf 10773132750418740527108) (lf 136352864600088) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 62128917192783) (lf 74773166587912) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679251) (lf 666607516205088776) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403029131) (lf 13825761358) (lf 1062947376379822130) (lf 10403029131)) (node (lf 1966224) (lf 13825065004) (lf 1966224) (lf 1966224)) (node (lf 66526963769431) (lf 81370236452884) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084845) (lf 6789149493632830849036) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161240211) (lf 131954818703472) (lf 120954064437316) (lf 14161240211)) (node (lf 66524279136309) (lf 138554572243056) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 105015306682418) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 6789140490831622602772) (lf 3211529) (lf 3211529))) (node (node (lf 10478164982626875768844) (lf 1080973871396290576) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 127008023060679) (lf 8855446061760190873654) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551800420) (lf 990902975072010314) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195211) (lf 990873288862040084) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 963877532305375248) (lf 8707755006783841157158) (lf 2483200005)) (node (lf 127005338427527) (lf 10469343260) (lf 127005338427527) (lf 127005338427527)) (node (lf 981902380672499858) (lf 860277698176778252) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389300) (lf 7305676339897124077576) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 86321394720901) (lf 107214866432044) (lf 945857082321141816) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 123157382692916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 136354476007624) (lf 105013293514772) (lf 136354476007624) (lf 136354476007624)) (node (lf 1056891) (lf 828739301813977100) (lf 1056891) (lf 1056891))) (node (node (lf 810733704834072708) (lf 1135024766928781398) (lf 8707836091368343273546) (lf 810733704834072708)) (node (lf 16644513974) (lf 981884780365135916) (lf 16644513974) (lf 16644513974)) (node (lf 1153045214564942040) (lf 122607895478328) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359007) (lf 8707628896098669903892) (lf 3359007) (lf 3359007))) (node (node (lf 8117288054694580748428) (lf 1116978477548142616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6107553867) (lf 1080987063388209216) (lf 6107553867) (lf 6107553867)) (node (lf 16846250187) (lf 129749620613200) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 8117333094534983532580) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 119859854393368) (lf 828755797709619242) (lf 9597689991)) (node (lf 129205167055019) (lf 6715398554930970476572) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241853461) (lf 76972189941772) (lf 6241853461) (lf 6241853461)) (node (lf 66528440295481) (lf 891787498379329544) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892706443) (lf 927848737299611694) (lf 8707854095871248138296) (lf 13892706443)) (node (lf 101716973740181) (lf 123157785346106) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 945846088077295652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 76973599129612) (lf 2023647) (lf 2023647))) (node (node (lf 48929945329673) (lf 1116971880478343184) (lf 120954064437328) (lf 48929945329673)) (node (lf 16980074677) (lf 131954818023468) (lf 16980074677) (lf 16980074677)) (node (lf 1990887) (lf 122610042732612) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 891794094777991188) (lf 3391789) (lf 3391789))) (node (node (lf 1269903) (lf 102258474057752) (lf 1269903) (lf 1269903)) (node (lf 7315628107) (lf 1080987069293920352) (lf 7315628107) (lf 7315628107)) (node (lf 131957302051044) (lf 122609640308818) (lf 131957302051044) (lf 131957302051044)) (node (lf 3539297) (lf 90165322743844) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110510650499207) (lf 1135014318951071772) (lf 1062942977796407338) (lf 110510650499207)) (node (lf 11142328850567594852366) (lf 1117002669220626460) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415303) (lf 122604942688268) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615723) (lf 666609716033650700) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731940489) (lf 1080971125167358006) (lf 115454224498756) (lf 9731940489)) (node (lf 135802102669491) (lf 16644636792) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321693) (lf 990896932522786854) (lf 6510321693) (lf 6510321693)) (node (lf 17249050873) (lf 1062926485121794060) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 927820693310373904) (lf 129750157590632) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 1008901980485582894) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 945864786217418822) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 909808496374530068) (lf 3391803) (lf 3391803))) (node (node (lf 4362346513) (lf 100059853537304) (lf 4362346513) (lf 4362346513)) (node (lf 44535523139655) (lf 9150666042126304673878) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 12818743400) (lf 16040911055) (lf 16040911055)) (node (lf 3539313) (lf 990882084149657636) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 945846088681275428) (lf 286725)) (node (lf 15100813457) (lf 102258876825624) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 9150666047623862812768) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 5460866824533992112136) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 109960357789828) (lf 13087653934) (lf 8707691962986127622194) (lf 109960357789828)) (node (lf 11745419407) (lf 8855419025868775440412) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164759) (lf 860285395295158292) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599027) (lf 666609718449569804) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 981891933633462330) (lf 7785283652) (lf 3422724115)) (node (lf 135801968418983) (lf 131955220676686) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 860288695306485802) (lf 8389369885) (lf 8389369885)) (node (lf 17248952545) (lf 945832895347048460) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627467) (lf 9150404794865009737744) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 1080962874132135988) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1004423676470984774) (lf 7047274567) (lf 7047274567)) (node (lf 3473729) (lf 1062930883168305172) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3506559) (lf 828753596270444582) (lf 1335443)) (node (lf 98967120789636) (lf 1008923970718318616) (lf 98967120789636) (lf 98967120789636)) (node (lf 7583965201) (lf 1004413776705437704) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 6272631650169745866760) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 14631329882) (lf 972878680487919672) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 16912449580) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120901657) (lf 972882532805312532) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025499227553884) (lf 6789167508031340363788) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 29139004497941) (lf 981897979403911246) (lf 1062958370958999622) (lf 29139004497941)) (node (lf 66524816023605) (lf 95661806960684) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 122607492825138) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 7748371182666264117268) (lf 3490065) (lf 3490065))) (node (node (lf 121506572230797) (lf 9298140877041540218896) (lf 121506572230797) (lf 121506572230797)) (node (lf 7896134315035445444742) (lf 9298239979323086733370) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 1062972121162809418) (lf 7315742795) (lf 7315742795)) (node (lf 3457359) (lf 6789149506826970382372) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074084997) (lf 1335320) (lf 91267250389030) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 13423050780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973368901) (lf 860280996711710732) (lf 5973368901) (lf 5973368901)) (node (lf 16712130803) (lf 828737102790721544) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771370446980) (lf 113260637044780) (lf 101162855039032) (lf 85771370446980)) (node (lf 31339638579221) (lf 12214337590) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439131) (lf 1004400584444756004) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138689183988937637950) (lf 8117396131735627300876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838921751) (lf 1080987068958376032) (lf 1062960570519355466) (lf 5838921751)) (node (lf 11585104751532957843482) (lf 113254932676652) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843877) (lf 111057050353732) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 801722104512135188) (lf 3195173) (lf 3195173))) (node (node (lf 221207) (lf 12482723864) (lf 221207) (lf 221207)) (node (lf 981897982089117834) (lf 1008919579651211342) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742765) (lf 1004421478253002834) (lf 7315742765) (lf 7315742765)) (node (lf 3391835) (lf 801730898994544676) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355835527) (lf 138551552344088) (lf 8707755008982864412714) (lf 13355835527)) (node (lf 1053944578863022218) (lf 9297978754052024352796) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241689621) (lf 972854491702034444) (lf 6241689621) (lf 6241689621)) (node (lf 113643749955258445950812216) (lf 972852292208951304) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9346855575561) (lf 1135014320159031342) (lf 108857020432452) (lf 9346855575561)) (node (lf 12416622741) (lf 14362001472) (lf 12416622741) (lf 12416622741)) (node (lf 53332555816989) (lf 105014367158308) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 909804095912099852) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107210772) (lf 9664036880) (lf 8707836095766389784658) (lf 84628054252200188107210772)) (node (lf 16912957596) (lf 1008923970718318636) (lf 16912957596) (lf 16912957596)) (node (lf 1990851) (lf 6980100164) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 990873288056537108) (lf 3162419) (lf 3162419))) (node (node (lf 1564815) (lf 123151745122328) (lf 1564815) (lf 1564815)) (node (lf 5436383245) (lf 1135043458961997944) (lf 5436383245) (lf 5436383245)) (node (lf 7584211051) (lf 1062968272133914712) (lf 7584211051) (lf 7584211051)) (node (lf 3178857) (lf 1062939679261229092) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 990882084955062308) (lf 1106053)) (node (lf 352291) (lf 123151745286168) (lf 352291) (lf 352291)) (node (lf 999912930287337614) (lf 12818645087) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242088) (lf 630578719186059272) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1812045835) (lf 13087752250) (lf 891810590539431986) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 9298275991627431346204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571222) (lf 81370236354580) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 7453223273088327909388) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659219) (lf 113260637044800) (lf 1062964968028782660) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 138552827412566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 990896932791222314) (lf 139103322218653) (lf 139103322218653)) (node (lf 3219847) (lf 972854493111320588) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 981863889644290064) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 8855274924974350483510) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 122608835002438) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 945837292588253204) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 10939924496) (lf 828753598686363686) (lf 872488965)) (node (lf 1368103) (lf 1135026961187029016) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 990896930509520904) (lf 6107619411) (lf 6107619411)) (node (lf 8121131123) (lf 7305649318299359805448) (lf 8121131123) (lf 8121131123))) (node (node (lf 1155085) (lf 16107724912) (lf 101162854940728) (lf 1155085)) (node (lf 133602945179827) (lf 11677466670) (lf 133602945179827) (lf 133602945179827)) (node (lf 136904298930391) (lf 1004423673115541524) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599021) (lf 7969759128750899150860) (lf 16980599021) (lf 16980599021))) (node (node (lf 3557007381) (lf 1117005968225271886) (lf 990902974870585418) (lf 3557007381)) (node (lf 11511308765289750364184) (lf 109963242799148) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 106390194929471084095537232) (lf 1004413779926663224) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3522841) (lf 6789149498030877360148) (lf 3522841) (lf 3522841))) (node (node (lf 121506840682645) (lf 810733698323546136) (lf 121506840682645) (lf 121506840682645)) (node (lf 119310502125705) (lf 136352864600128) (lf 119310502125705) (lf 119310502125705)) (node (lf 7181262891) (lf 122609640030288) (lf 7181262891) (lf 7181262891)) (node (lf 3293521) (lf 8707610890496253411364) (lf 3293521) (lf 3293521)))) (node (node (node (lf 738671712145571973) (lf 107214597963800) (lf 801734199945347114) (lf 738671712145571973)) (node (lf 32438747488267) (lf 123155772080156) (lf 32438747488267) (lf 32438747488267)) (node (lf 7852499027) (lf 76972189843468) (lf 7852499027) (lf 7852499027)) (node (lf 16577880279) (lf 8117396129536604045320) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 123158389325868) (lf 8707809059874974351416) (lf 5301739535)) (node (lf 64324987412501) (lf 131953610063926) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410684874907) (lf 122606552907812) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 909804095509397516) (lf 2105567) (lf 2105567))) (node (node (lf 14429642887) (lf 1135039060579942512) (lf 115456506216528) (lf 14429642887)) (node (lf 12550758555) (lf 131948912050220) (lf 12550758555) (lf 12550758555)) (node (lf 106994141370981130044981282) (lf 6375997508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 828743700665794580) (lf 3326245) (lf 3326245))) (node (node (lf 86441664369572614215221262) (lf 14362001432) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436432453) (lf 981902379933450326) (lf 5436432453) (lf 5436432453)) (node (lf 7584194605) (lf 115455701016658) (lf 7584194605) (lf 7584194605)) (node (lf 3318163) (lf 828752496758816804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 878301993364799516) (lf 1062942977796210730) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 1080949679992602652) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215151174) (lf 105012756545548) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754200477912) (lf 945830696323792904) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10035389073414974177288) (lf 1135014320561684532) (lf 111056043720772) (lf 10035389073414974177288)) (node (lf 1499191) (lf 16643981376) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 105014501081126) (lf 8389369947) (lf 8389369947)) (node (lf 8658067521) (lf 909804097522712588) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 13422952464) (lf 115456506396754) (lf 1269787)) (node (lf 516151) (lf 1117015860944044076) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 129757338239044) (lf 7315726437) (lf 7315726437)) (node (lf 3326259) (lf 7748524305053594992660) (lf 3326259) (lf 3326259))) (node (node (lf 2214830105) (lf 819750793317302296) (lf 2214830105) (lf 2214830105)) (node (lf 7315628101) (lf 9298167932724164952142) (lf 7315628101) (lf 7315628101)) (node (lf 7449731119) (lf 1062970471157170268) (lf 7449731119) (lf 7449731119)) (node (lf 3244397) (lf 8707755005684329529380) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 90167738957860) (lf 1597573)) (node (lf 1400995) (lf 113263120072728) (lf 1400995) (lf 1400995)) (node (lf 6510223439) (lf 860285394489851912) (lf 6510223439) (lf 6510223439)) (node (lf 17248952557) (lf 6051198663690790535176) (lf 17248952557) (lf 17248952557))) (node (node (lf 2885902347) (lf 1638563) (lf 945853786067976242) (lf 2885902347)) (node (lf 16107552912) (lf 12482723884) (lf 16107552912) (lf 16107552912)) (node (lf 6510288983) (lf 909808494965243924) (lf 6510288983) (lf 6510288983)) (node (lf 16846119099) (lf 738667311682322444) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 117661167542358) (lf 118755041148996) (lf 12013723795)) (node (lf 1515577) (lf 136354475212896) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 105015306387506) (lf 138553297944732) (lf 138553297944732)) (node (lf 3482023) (lf 76973599424524) (lf 3482023) (lf 3482023))) (node (node (lf 10478164982626875818004) (lf 927851484065415184) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 118211393167559) (lf 8265123229802647207990) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108016365720617126) (lf 1004418179181199434) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293511) (lf 972858890352525332) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 878301992559493136) (lf 1062940778772856870) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 1117024657037197336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605361377491) (lf 860268902083624972) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306044981) (lf 738665113464373256) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3020038157) (lf 16913031292) (lf 909828285167910968) (lf 3020038157)) (node (lf 133603213598867) (lf 12080119860) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354476007638) (lf 1062954525352886292) (lf 136354476007638) (lf 136354476007638)) (node (lf 17249050845) (lf 801717704049704972) (lf 17249050845) (lf 17249050845))) (node (node (lf 85771907383428) (lf 1008923977362178134) (lf 7969939306820854759498) (lf 85771907383428)) (node (lf 136351858475188) (lf 837769590141796396) (lf 136351858475188) (lf 136351858475188)) (node (lf 106390194929471083827036192) (lf 105015709335608) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3473693) (lf 8707610881700160389140) (lf 3473693) (lf 3473693))) (node (node (lf 121506572181645) (lf 981870486713761816) (lf 121506572181645) (lf 121506572181645)) (node (lf 118760746303624) (lf 1117005965339246656) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906726059) (lf 120952655151184) (lf 15906726059) (lf 15906726059)) (node (lf 3277139) (lf 7453250307880231714852) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617319431) (lf 113262784528408) (lf 7969822195638356869162) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 85766202294300) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7852417045) (lf 909832137485139980) (lf 7852417045) (lf 7852417045)) (node (lf 16577650871) (lf 945830694041976840) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745239183) (lf 878300895061114926) (lf 8707836081472738623544) (lf 11745239183)) (node (lf 64324987297813) (lf 13423296570) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191345281055680184474) (lf 105014366961700) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 990868890010025996) (lf 2056415) (lf 2056415))) (node (node (lf 31337759301641) (lf 819734300642705424) (lf 118755041149008) (lf 31337759301641)) (node (lf 138001260044443) (lf 117661166649388) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 122609640030276) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 828743702276407316) (lf 3162411) (lf 3162411))) (node (node (lf 1564833) (lf 16643981336) (lf 1564833) (lf 1564833)) (node (lf 6241738821) (lf 1008926176720978010) (lf 6241738821) (lf 6241738821)) (node (lf 139104396091621) (lf 1062972121699680338) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473761) (lf 828752499174735908) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1188963496369373188) (lf 981891931620196380) (lf 8117540263416377835562) (lf 1188963496369373188)) (node (lf 1351139264859291660) (lf 981894680399265820) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 119311441748167) (lf 1062972117002059788) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315055288) (lf 6789068428839538032652) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 9731956877) (lf 963877534855512118) (lf 111057654333508) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 14631370842) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 105014501179430) (lf 8389402717) (lf 8389402717)) (node (lf 8657969249) (lf 972854491232206860) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107144219) (lf 138548129792016) (lf 990910673062690904) (lf 6107144219)) (node (lf 1564847) (lf 819750793988456494) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 909835982755938374) (lf 7315693637) (lf 7315693637)) (node (lf 3211577) (lf 7748542319452104507412) (lf 3211577) (lf 3211577))) (node (node (lf 2214797329) (lf 1008905279020367896) (lf 2214797329) (lf 2214797329)) (node (lf 12249124504285802479628) (lf 9150566962934502342742) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16175194287) (lf 122610311397468) (lf 16175194287) (lf 16175194287)) (node (lf 3457393) (lf 909817292467552292) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 8707628905994274553894) (lf 1597575)) (node (lf 10773348927599370608674) (lf 138551887888408) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 53331750412305) (lf 122604673859592) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 666607517010395144) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 13826023502) (lf 891813885987291192) (lf 11476770955)) (node (lf 1466419) (lf 14362001452) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 122605479264276) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329366109) (lf 747674508521160716) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161436819) (lf 136352865214584) (lf 129749620686916) (lf 14161436819)) (node (lf 35737953558553) (lf 138555109113976) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 1062954527366152242) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 738671707312914452) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 1135017066924834832) (lf 86322065875085) (lf 86322065875085)) (node (lf 118210990497927) (lf 9150666024534118629430) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361843598311524) (lf 111063493050442) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391821) (lf 990873289667346452) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630683653) (lf 981891930814890000) (lf 909818389563260966) (lf 4630683653)) (node (lf 819750800901554310) (lf 95667980976156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089988771729391762) (lf 738667311078342668) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 7453250292487068925960) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 10939269164) (lf 972878680488017976) (lf 702640716170477700)) (node (lf 8929061900174174208146) (lf 131953475846196) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 81371645861908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 7305739392490930634764) (lf 1056887) (lf 1056887))) (node (node (lf 98966516703364) (lf 1008926174237950042) (lf 972888577971781706) (lf 98966516703364)) (node (lf 16644513972) (lf 1008906378532012076) (lf 16644513972) (lf 16644513972)) (node (lf 1013431976714764448) (lf 108864469516356) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408159) (lf 6789203541226405904404) (lf 3408159) (lf 3408159))) (node (node (lf 270363) (lf 1134992876326060056) (lf 270363) (lf 270363)) (node (lf 7181295691) (lf 1117015860944044096) (lf 7181295691) (lf 7181295691)) (node (lf 16846250155) (lf 129757338239056) (lf 16846250155) (lf 16846250155)) (node (lf 3473751) (lf 765702103586127908) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10134560903) (lf 123151745310744) (lf 93463857627178) (lf 10134560903)) (node (lf 129204361715851) (lf 810733699129049116) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852466245) (lf 122604942393356) (lf 7852466245) (lf 7852466245)) (node (lf 66528306077785) (lf 8707754990291166740488) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745222791) (lf 963877534318641198) (lf 990893080876646456) (lf 11745222791)) (node (lf 12148170917) (lf 131953878499386) (lf 12148170917) (lf 12148170917)) (node (lf 1810525) (lf 1004418176631062564) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 891789697402585100) (lf 2023615) (lf 2023615))) (node (node (lf 48932092846101) (lf 85771570872336) (lf 129749620686928) (lf 48932092846101)) (node (lf 16980074653) (lf 136352864600108) (lf 16980074653) (lf 16980074653)) (node (lf 1892547) (lf 120959097602116) (lf 1892547) (lf 1892547)) (node (lf 3440941) (lf 909808493555908628) (lf 3440941) (lf 3440941))) (node (node (lf 1564827) (lf 4295327768) (lf 1564827) (lf 1564827)) (node (lf 6241738765) (lf 1117015866312949856) (lf 6241738765) (lf 6241738765)) (node (lf 138554573168874) (lf 990910678095855704) (lf 138554573168874) (lf 138554573168874)) (node (lf 3162467) (lf 945846087204765732) (lf 3162467) (lf 3162467)))) (node (node (node (lf 110510650499205) (lf 1335340) (lf 93466273841194) (lf 110510650499205)) (node (lf 11142328850567594819598) (lf 1135017067730141212) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441649815) (lf 860277698713649172) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 7748299120674179547148) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715085) (lf 1116999922186387510) (lf 118753162035268) (lf 10805715085)) (node (lf 101717107859607) (lf 16913072252) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 1004423674323501094) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050865) (lf 76973599227916) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 1008885487811002384) (lf 12550643867) (lf 12550643867)) (node (lf 1441222253865320480) (lf 819754092523339828) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6778560549) (lf 1004418178912763974) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 945837291111841812) (lf 3350935) (lf 3350935))) (node (node (lf 6509830161) (lf 981884780365135896) (lf 6509830161) (lf 6509830161)) (node (lf 44535523139599) (lf 8855446081551400173658) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911023) (lf 14966227048) (lf 16040911023) (lf 16040911023)) (node (lf 3178869) (lf 90166933454884) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 945846089486581796) (lf 90119)) (node (lf 123156108116112) (lf 1008908577555300376) (lf 123156108116112) (lf 123156108116112)) (node (lf 113813078204559) (lf 9298276029010826690656) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946257) (lf 6051162634893771505672) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 109960827576454) (lf 13087703092) (lf 828760195756130354) (lf 109960827576454)) (node (lf 16040452263) (lf 9298140883638609985564) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 1004400583371014164) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 6789140486433576091660) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 1008913531397734458) (lf 972892974139195460) (lf 5570207763)) (node (lf 135801968418967) (lf 136353267253326) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103322218715) (lf 105014769516586) (lf 139103322218715) (lf 139103322218715)) (node (lf 1157563659344281824) (lf 8117540246923703418892) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 14698111115) (lf 900822189719633936) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 1116991671687970868) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 108864469794886) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 81371645739028) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3539327) (lf 7969822193439333613606) (lf 1597587)) (node (lf 125356406513826) (lf 1117010363385823256) (lf 125356406513826) (lf 125356406513826)) (node (lf 62128917192721) (lf 945860934235734024) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 6567779555349635563528) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 15033720928) (lf 990893079265837112) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 98967723868206) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526963769369) (lf 1004421474092253204) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020088513050675347548) (lf 765688907030675468) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946361877) (lf 981897981551394894) (lf 1062958370959196230) (lf 1946361877)) (node (lf 66524279119897) (lf 819754091852234796) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827031) (lf 105015709040696) (lf 1827031) (lf 1827031)) (node (lf 3375385) (lf 8117306064141126238228) (lf 3375385) (lf 3375385))) (node (node (lf 14832345243) (lf 9150593946049359642640) (lf 14832345243) (lf 14832345243)) (node (lf 8486430125394151096454) (lf 113263120072768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 111058459811914) (lf 7315742763) (lf 7315742763)) (node (lf 3178833) (lf 747687702660694052) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 1597464) (lf 945847188998209574) (lf 10000375941)) (node (lf 1400875) (lf 113260167282716) (lf 1400875) (lf 1400875)) (node (lf 7852466259) (lf 860288693293219852) (lf 7852466259) (lf 7852466259)) (node (lf 16712130791) (lf 7305739390291907379208) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771571798148) (lf 113262784528428) (lf 7969939296925250109496) (lf 85771571798148)) (node (lf 64325255864371) (lf 13423263798) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139083) (lf 860288694903832612) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 828739304229896204) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 1117015865977405536) (lf 972892974139195472) (lf 12282159251)) (node (lf 12550824107) (lf 117653516058668) (lf 12550824107) (lf 12550824107)) (node (lf 942181) (lf 122609103093828) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 8707664924895688933396) (lf 3227941) (lf 3227941))) (node (node (lf 221199) (lf 524312) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 1080977173689270350) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722662957) (lf 990907373118521426) (lf 62129722662957) (lf 62129722662957)) (node (lf 3473755) (lf 8707664933691781955620) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 945849385739747370) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 927827290380304412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852498965) (lf 1004421473555382284) (lf 7852498965) (lf 7852498965)) (node (lf 113643749955258445145505848) (lf 990866690986868744) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 18143082815497) (lf 927848737702264884) (lf 945864778902454340) (lf 18143082815497)) (node (lf 101716973625493) (lf 14630469696) (lf 101716973625493) (lf 101716973625493)) (node (lf 761947) (lf 1062954526426628132) (lf 761947) (lf 761947)) (node (lf 8658067577) (lf 7748542315054057996300) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252196339615170568) (lf 98965710602256) (lf 972892976018292818) (lf 84628054252196339615170568)) (node (lf 16912908444) (lf 1117010363385823276) (lf 16912908444) (lf 16912908444)) (node (lf 1990819) (lf 14966128708) (lf 1990819) (lf 1990819)) (node (lf 3195187) (lf 81370840334356) (lf 3195187) (lf 3195187))) (node (node (lf 1826959) (lf 131948911886360) (lf 1826959) (lf 1826959)) (node (lf 7315628113) (lf 8043744299713359953998) (lf 7315628113) (lf 7315628113)) (node (lf 7584211047) (lf 118760074543192) (lf 7584211047) (lf 7584211047)) (node (lf 3211625) (lf 90167738662948) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 8707854084876131860516) (lf 1138821)) (node (lf 417827) (lf 131948912050200) (lf 417827) (lf 417827)) (node (lf 1071978770998050958) (lf 1004379691844468744) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242064) (lf 630578719991365640) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 2885787659) (lf 1335360) (lf 909824989048946738) (lf 2885787659)) (node (lf 16174669969) (lf 11677319212) (lf 16174669969) (lf 16174669969)) (node (lf 9076798002144061472918) (lf 122605479165972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 738667310071709708) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094675) (lf 119857706909760) (lf 115456506216516) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 123159932829786) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499295962) (lf 1062954526829281322) (lf 138553499295962) (lf 138553499295962)) (node (lf 3285391) (lf 8707854071681992327180) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 1008885487811166224) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504854511682) (lf 981884780365217846) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 111057050402890) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 8707809040083765051412) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 13087408144) (lf 909818389160558630) (lf 1409359877)) (node (lf 30239724199943) (lf 1080987063388209176) (lf 30239724199943) (lf 30239724199943)) (node (lf 7718232147) (lf 1062954524547579912) (lf 7718232147) (lf 7718232147)) (node (lf 8389566579) (lf 7453223270889304653832) (lf 8389566579) (lf 8389566579))) (node (node (lf 1946263563) (lf 16644333688) (lf 8117459206319666413624) (lf 1946263563)) (node (lf 133603213615283) (lf 13423198254) (lf 133603213615283) (lf 133603213615283)) (node (lf 136903762043081) (lf 105013293416468) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599005) (lf 8117333081340843999244) (lf 16980599005) (lf 16980599005))) (node (node (lf 99516339626131) (lf 1135020366734786638) (lf 111057654382666) (lf 99516339626131)) (node (lf 11511308769138242387992) (lf 981883680853491756) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 106389051217826615441096736) (lf 105015709139000) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3375389) (lf 747678906567671828) (lf 3375389) (lf 3375389))) (node (node (lf 10805813389) (lf 819740897712504856) (lf 10805813389) (lf 10805813389)) (node (lf 14497161414) (lf 981897974504865856) (lf 14497161414) (lf 14497161414)) (node (lf 16040960235) (lf 118760074313808) (lf 16040960235) (lf 16040960235)) (node (lf 3342673) (lf 6789167521225479897124) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 107214866432024) (lf 828755794488393770) (lf 1105927)) (node (lf 58827831894059) (lf 131951865233436) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241804309) (lf 122604942295052) (lf 6241804309) (lf 6241804309)) (node (lf 16577880247) (lf 8707691939896383438856) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 136350381572140) (lf 945857084602859576) (lf 5301985295)) (node (lf 31339638464533) (lf 136351656640566) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855771) (lf 909832139095752740) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 76971183210508) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 702640708586242064) (lf 990910671452045392) (lf 14429905047)) (node (lf 16845856939) (lf 136347495432236) (lf 16845856939) (lf 16845856939)) (node (lf 1892581) (lf 14965932100) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 7748461254658811691028) (lf 3162407) (lf 3162407))) (node (node (lf 1319067) (lf 14630469656) (lf 1319067) (lf 1319067)) (node (lf 6241787979) (lf 1008923977697722454) (lf 6241787979) (lf 6241787979)) (node (lf 8389500973) (lf 122609640210514) (lf 8389500973) (lf 8389500973)) (node (lf 3375457) (lf 7969822192339821985828) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 878304192388087836) (lf 93466273644586) (lf 1122313)) (node (lf 59926403915789) (lf 1116978477548437532) (lf 59926403915789) (lf 59926403915789)) (node (lf 103366625961301253300994070) (lf 76972794044428) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140754200477880) (lf 8707836055084459556872) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10035389081661512728588) (lf 107214598045750) (lf 945866977925742660) (lf 10035389081661512728588)) (node (lf 31339772796967) (lf 16912449600) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 91265841004582) (lf 6241869853) (lf 6241869853)) (node (lf 8658034801) (lf 8707773006888699510796) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946378259) (lf 113259361976336) (lf 1062964968565866578) (lf 1946378259)) (node (lf 516143) (lf 1135030259721961516) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 12818743364) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 8707754996888236507156) (lf 3359031) (lf 3359031))) (node (node (lf 2214830097) (lf 95661806960664) (lf 2214830097) (lf 2214830097)) (node (lf 6241689613) (lf 9150666037728258162766) (lf 6241689613) (lf 6241689613)) (node (lf 16175194347) (lf 1062970465587028060) (lf 16175194347) (lf 16175194347)) (node (lf 3285391) (lf 909817290051633188) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1062939679798427684) (lf 1138823)) (node (lf 1466531) (lf 117661166649368) (lf 1466531) (lf 1466531)) (node (lf 7583965263) (lf 860288693024784392) (lf 7583965263) (lf 7583965263)) (node (lf 140753663541484) (lf 6567707497755597504520) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5033517067) (lf 1638467) (lf 990889782341763122) (lf 5033517067)) (node (lf 16107552912) (lf 524332) (lf 16107552912) (lf 16107552912)) (node (lf 8120901719) (lf 1004413777510744084) (lf 8120901719) (lf 8120901719)) (node (lf 9298289549712696230074) (lf 8707601870102859120652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 119860190797914) (lf 120953259130948) (lf 14161207443)) (node (lf 35737953558581) (lf 138553498501216) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553499295900) (lf 97862910771250) (lf 138553499295900) (lf 138553499295900)) (node (lf 3383707) (lf 1062926485658894348) (lf 3383707) (lf 3383707))) (node (node (lf 10478164982626875817996) (lf 981894679593959440) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 127007486189767) (lf 8855419040162426601526) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044900) (lf 972888576562495562) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342663) (lf 8707836061681529323540) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 109964250185744) (lf 91267250290726) (lf 2483134469)) (node (lf 100617059360903) (lf 1135039055815114776) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361344659) (lf 666609717040283660) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121131061) (lf 6789167505832317108232) (lf 8121131061) (lf 8121131061))) (node (node (lf 3020136461) (lf 98960543219756) (lf 7969903268128231079992) (lf 3020136461)) (node (lf 6863008549520194945170) (lf 13423247412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136354006221000) (lf 1062930883168428052) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980484317) (lf 801717704855011340) (lf 16980484317) (lf 16980484317))) (node (node (lf 98966516703378) (lf 1080981571400237142) (lf 8117513259410799607882) (lf 98966516703378)) (node (lf 136351858475188) (lf 100059853537324) (lf 136351858475188) (lf 136351858475188)) (node (lf 141302345474265) (lf 1062954527768805432) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490077) (lf 747678909788897300) (lf 3490077) (lf 3490077))) (node (node (lf 14832345237) (lf 1008892084880637976) (lf 14832345237) (lf 14832345237)) (node (lf 14497161352) (lf 1135020364117164096) (lf 14497161352) (lf 14497161352)) (node (lf 16040943819) (lf 12818645072) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 765702101975515172) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764803079) (lf 117658683621400) (lf 828755796904312874) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 109961632120860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6241853509) (lf 909804096918732812) (lf 6241853509) (lf 6241853509)) (node (lf 9150697582724241866934) (lf 1062924286098440200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 878301994572759086) (lf 972878682367131704) (lf 13892722831)) (node (lf 12416622771) (lf 113262180548666) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956933029675162) (lf 122606553006116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 76972793823244) (lf 2056383) (lf 2056383))) (node (node (lf 31338296188949) (lf 79169132363792) (lf 120953259130960) (lf 31338296188949)) (node (lf 9224227823600260169882) (lf 119860189937708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 118760074313796) (lf 1876131) (lf 1876131)) (node (lf 3195179) (lf 8707691946493453205524) (lf 3195179) (lf 3195179))) (node (node (lf 1826977) (lf 16912449560) (lf 1826977) (lf 1826977)) (node (lf 7315480645) (lf 1080983770759037018) (lf 7315480645) (lf 7315480645)) (node (lf 1135039063399416036) (lf 115461539659858) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490145) (lf 891802890871013412) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1188963496839159814) (lf 1008913529384468508) (lf 8707836073776157229098) (lf 1188963496839159814)) (node (lf 1351139264859242508) (lf 1008916278163537948) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 135804250415315) (lf 105012756643852) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754200232120) (lf 666609715228344332) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 9731956873) (lf 981891933365026870) (lf 1062960569982206020) (lf 9731956873)) (node (lf 101717107957927) (lf 15034024032) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 1004418176765280294) (lf 6510321693) (lf 6510321693)) (node (lf 8657969217) (lf 990868890010124300) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107389979) (lf 79169132527632) (lf 1062968267100749912) (lf 6107389979)) (node (lf 1441187619047669792) (lf 8043600166933097791534) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315693605) (lf 108864469598278) (lf 7315693605) (lf 7315693605)) (node (lf 3277113) (lf 8117477200926966628372) (lf 3277113) (lf 3277113))) (node (node (lf 4362346521) (lf 1080962874132037656) (lf 4362346521) (lf 4362346521)) (node (lf 12249124504285399777292) (lf 9298140915524447191126) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16040943823) (lf 129755190755432) (lf 16040943823) (lf 16040943823)) (node (lf 3482023) (lf 945846087204864036) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 801732000922091558) (lf 1204363)) (node (lf 10773348923200854310916) (lf 1008919572671741976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62127843434513) (lf 891817738707189768) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 7748299118475156291592) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 14362632278) (lf 909828284765208632) (lf 13624254603)) (node (lf 32439284441139) (lf 15033172012) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882073) (lf 945860935041040404) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658419804) (lf 747674509326467084) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 138551888207996) (lf 7785480260) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 810743593928343596) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 97864320016434) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 7305649324896429572116) (lf 3326217) (lf 3326217))) (node (node (lf 10537361557) (lf 9150512881256066826256) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 1008908577555349562) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361844068098150) (lf 111057654505546) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3490125) (lf 1062930883168501780) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 1008913528579162128) (lf 8707773021182350671910) (lf 4630814725)) (node (lf 1035927981531652258) (lf 100066027552796) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970752647314) (lf 1004392886252634124) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 765686708812726280) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 4496818220) (lf 990893079265935416) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 136351522422836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 122605479559188) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 7453313345080875483148) (lf 1056879) (lf 1056879))) (node (node (lf 1237015) (lf 1008926176385433690) (lf 8707854105766852788298) (lf 1237015)) (node (lf 1531963) (lf 1135007169977434156) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191840) (lf 108858027065412) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473695) (lf 801722102096216084) (lf 3473695) (lf 3473695))) (node (node (lf 270359) (lf 360472) (lf 270359) (lf 270359)) (node (lf 99740291233317385788735498) (lf 1117024657037197376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 12818743376) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 6789203550022498926628) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208302727) (lf 123158389325848) (lf 93465468239914) (lf 11208302727)) (node (lf 837765199679471754) (lf 819740898383806492) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5973254165) (lf 945832893937762316) (lf 5973254165) (lf 5973254165)) (node (lf 66528306077753) (lf 909801896888844296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 981891932828155950) (lf 1062950674377801784) (lf 13892706439)) (node (lf 12148170901) (lf 136351925076026) (lf 12148170901) (lf 12148170901)) (node (lf 6510321755) (lf 1004421475165995044) (lf 6510321755) (lf 6510321755)) (node (lf 1958111) (lf 891789699013197836) (lf 1958111) (lf 1958111))) (node (node (lf 31338296188937) (lf 702640711002193936) (lf 7785480272) (lf 31338296188937)) (node (lf 16980025501) (lf 138551887888428) (lf 16980025501) (lf 16980025501)) (node (lf 1990891) (lf 120952655151172) (lf 1990891) (lf 1990891)) (node (lf 3457325) (lf 81369229721620) (lf 3457325) (lf 3457325))) (node (node (lf 1826971) (lf 13422133272) (lf 1826971) (lf 1826971)) (node (lf 7315480589) (lf 1135030264822464608) (lf 7315480589) (lf 7315480589)) (node (lf 138554371817700) (lf 990910671653404760) (lf 138554371817700) (lf 138554371817700)) (node (lf 3195235) (lf 972867685371641892) (lf 3195235) (lf 3195235)))) (node (node (node (lf 79174032212100) (lf 548908) (lf 1062942978333311018) (lf 79174032212100)) (node (lf 11745452199) (lf 9298086840443081441308) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415255) (lf 1004392886789505044) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615675) (lf 7969660049559096819724) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715081) (lf 927843788759089210) (lf 120952453726276) (lf 10805715081)) (node (lf 135802102669479) (lf 117661569302606) (lf 135802102669479) (lf 135802102669479)) (node (lf 1024093) (lf 105014501474342) (lf 1024093) (lf 1024093)) (node (lf 17249050849) (lf 8117513225325939146764) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698127515) (lf 1134986279256424464) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 9150404814656219037748) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1004421477447696454) (lf 15906676901) (lf 15906676901)) (node (lf 3375425) (lf 972858889278717972) (lf 3375425) (lf 3375425))) (node (node (lf 6510092321) (lf 1080963973643681816) (lf 6510092321) (lf 6510092321)) (node (lf 43435743043599) (lf 9150593986731289870426) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 129755190820972) (lf 16040714415) (lf 16040714415)) (node (lf 3277173) (lf 1062939679261327396) (lf 3277173) (lf 3277173)))))))
set_option maxRecDepth 524288 in
private def p33078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ee22a9108a21711a422a910aa4ef061c06881e8a45f1bc428f9273085a1f0c3e2881f10261f3c3dc9277245d49e60b9851f24e610b43e187c5103e204c39787b9032a49de0df8470a4eb1bc425084f724da07cc3ed81950e731e2c39c525f83fe497a939c1770d0610b425e4f279e4e3f7478e844f1fc114d628d8534944b12942508497144949c62f885ef0ad149be3e98805900e2012936c51b03e613dc298526ba4d6271c18f89c2a4d70ca41908ac4a4d3211c1948890a4cf224492f88a8a4cb010c03f50479ed64454224910ea06f3e7488d845322d510f6314843c959f2b3c4ea4f379e6e411c2299036a4c732fc6ed84531ae510f608e843ca4c31bf48f592490ad1497e28d86f90a6247cc500525d871216fc2b4525b808a017c03f4acf95da0c745675259822610fa92bc015003a01fa92ad2492499494e021813524a3006403f524f8a4e148c25a524d80be090a925c5250a4e10e2924c5910b1a1b8a152c20f05492da65b3842d16d1491e1c5811308793c9e9238f2508963c9a923c46508a6400a8f5c6fd23d549161c5843ca48715fc11452418b0a015c2ce8075247f1fa438ec7cd0e3948f60218084a3473b8c77883fb1df943ae87590f907f644123b1d1a30ec548ee065827ca47316fc05482649e7315c42ce4b878bfa17e42b44b7f841a023c12a45438e0a150a5bec49f093a2f721edcb7d07b63b541eb8f0e87b72df41ed83d51db10f6e1ed8b7d9dde3bac1f68ecc93f70fa41f283d321e527e671b8f3902b641524f8c9fb13e227e45be832916fd27e618e8321170d27c64fd89f913e20c7c4f952378da21b1c33a523587ba0f6488c422580920892919c5510aa61a5a5c9c593172548c636b86d30da208e418981e1051908ee36b86d304760a32917c4a10a61103e29180d7081d0df6375836903fe0df2916c6ed06f548ae28d86f5084e14ca914c5770b4e083404791d304a6489e3aa8742a44b031c37d86e2a4470e1c294852707552dbe14680a301c20f1a3d1c09704a51d9640587648e2f17342e48b6e8e27035c08044038a361edc3dd87170e261f3c3d185330382100a910c11d08810bd61b682f4a2fb0da48be521f870e019407083aa8483084c03582870481487617b8b92a43743f41f88ef4a433027c1e2521782fe05ec1e252158a4e0524014817903d1484e3bf9211903e1d8a907c1d503ca0402906c51b0a66064c905c7d10e63204c39840c78d0e1a142b440c38186003c063520984260902903c09f078d2e4e1098b92a40b480c88191fd21d9480e90183d907ae3bea901d13107e23b9272fce531cd20f5c72f5201838e03ba8ffc175097d47f61ef83d71d9d46ae29480e1235547ee04f83c8a3f347e488183ef1df547e61f683f31d9d47de77b915907e243fa8fac51b03fe45f429991f38f0e1f5e3ec87d6a3e3012411451ef808e043401451ed86e21a4c8f5c5ef0dc547a629283710d2a1b8a8f3c629023a0aea8f2c5730441478e2c48059072547868c291df80e647763a2871b901a1c6a8edc0fb00fd476608891d5808e06cc09950c7a14a431c85bd1d5216d475e10487430fca088431b859c8cef1a2c37146738cee1b2433950c7a14a431c86b51c582ca1edc40f8726a18f11a423184511ea243448638113238947561e690bca38b15542a984512389474e104803704de088a8e8c04101f603028e7c0bd033a06a40f451cd869a07a23f6c8010fd9472e07191c98c060a5207cc1af01f202f28e3c655029e0c3a8e2d0c7098210fa041c017001e020a3ccc79910161d0a10fc039041a09a42be821ea38706d409a51c18af60b5411151bf8caa053c24651bd83e60734298873b103e1f3a404c72b0fb2202209ec68909ad04de09e8011026d022604e80bc810f02240068086a377148c2a151b7871246da8dcc10d026546de2df80a9078d46d62a5859ca3670b8c7ac51b185ba3d228d7c09d04fe098a087c133003e043407e80bc821b043c08681e8a35b121c32b4fb58eca202c3fe40058b0e00142ce874f9f6a1d3a8d5c5ff081d46a629485ff0825469e0348028a34b14a420747958f9a1e528d1c81f0fe11e3640587988e171c2c3c64005800a00042c382329f6b202c3f245a58b4e16947da475590161d528d0c2e50679467e108919e8f6b1dcc196470f8e1e1ed23f3c58507211c3638687e6a33f0ba4112519d805a00cc767478f8e1a1e3a173c21105ce08923a8c751101a1d9a8cdc80d0ea146661088224a32f044409d47578ea220343ab4229842208a23b4c80b0e9d1d663b488010eb108ae108822aa32b161c2ce5193822604ea8c8c7d50e471fdc39145e1840202ec0dd41498292053401445dd8bc215442ee518f8296051c014518d8d1205fc26b43f58b9e02d41fa4b9380d6090a0e5c1cb038e19fc1a286a514231de440f880e94030da41be47158bd6108437a851d019607f429987cf0faa1c5c38a87c30e461fd425f80ef07be183a075c0b101d527ee5008a11064e0c6c4fd4a1194022e4c18c8a1094030c9418b83231401289e25184a1092a289a8c5c17b02fe0f228c4d18921720fc484f518987be0f64855518788c6112c86751858412087a8c1cbdb0846266a8c0c421082e2f128bfc06300ce07a2702d17f1c0a00b40188e709c0b45fc70a80371c0945fe01780350076381a8bec1ff06f5) (ReplayFast.packedGroup 6 0x3ba988c6d905194c3e3828540a61b16d4130530b8dda4c2650086a5260f1ffc3c0530583f602d497952b583fe4ad2954d2a90c1d3cde29a8f3702d14bc637b92f0a607071c97953018d060eec25f52ff86f61cac0b452fda31e0c4297bc1f109fa4bda97dc69509b54be6321814508e54bde21392b4a5eb011c05f52f394024afc07742b58d1e060415a8356a5e34b1c977d2af0c1d4bb6399872902c9206e39c881aa5d709bc7554ead9d5a09bc83b5291a52203ba974c177097d4b9e09f81e8a5cb0e5c2b452e380be4822970c26306ad48069008196a5bf050c0b452dd8dda280296dc57f044d4b660bf84d8a5af115487d52d58b260ea2969c1db02014b460ba84f1259f19f425f52cd8efa20620e5c67f0d4a072c407921104f54b2e0c4869509b11cb60b1872d0f954b260f98532a58f07c4962c6f714014b0e2848540a58317d430b52bf8e4a1e1a953c50d254d4af6500827725771d7c3c252b98df2280295bd20b032d4ad637c8a0123e614ca959c173032d4ac604f80c4a55f1e243fd52ad840a1502955c0b70b9a09da954d29d0a694a9e10185408e571cac3c352a583721502951c67d254310b425e529f8a664a763eb87f8a5371e8439052998bda09f2948c7230e6949e633e84bca4ef0f647ed52738a6249a635292618ffe1f428f5c14323d5495610191baa477028405491a4a46b016c02e81e8a45f17cc208522d808202f4914c01700fd48362f98616a3ff0e5424751fd808a46628fcc11d0c520af28fbc00d003204ea8fac7ff0d5147ae3948168a3cb084c93051d78af2475a087c047021d47862759278a39f011c8e751bd8a3646f238ac4e10e29470631f922ea363084c92a51af83e648325b7c38916dd411e01891e0959f3e24823482786d247d2412d1f923ed03ae0f780ea9047149493b48218a3a49ca40fc3df2469204e34391ea902349a4458480d86de48ea405d26b159d201e1b4922c900309bc91447a38b5a1e8a3fbc51d23fd1f9e1c087e68fb300ec8e047cd841247923e4c3d123f903e602080f88f170ba48d843bf842a46ba10dc209043509ee1b7827a84a308341284255841a095212bc20d04ad094e106825287070e0c1df45338a3614ca1c7c381071d0e4e1c08392846b082c11a4231841608c2119c20b046509f61b7827c84430824110421d84120872111c20904450a9e10782a686f70da41bd437986d20de21bbc36906ed0e461c0839088670e1421944bf8a3a12fa200c52108011e263c587888e5b1e2c39641cd8fb2073239bc7d90e6d1e7e3ec879e8efb1f643e447258fb21c92395c7d90e551d363be874c8e3f1df438f476d8efa1db2005c7cd00151f063e687c08f5b1f343d647f58fee1fd23d2c7f70f491d7e3fb875e8f77201c3dd47ff902620423e2c8130f891e76409879c8ef7204c3bd475b90261d6a3efc81f0fbd1c4640f87108f87207c3e147b7903e1eda3d0c81f0f411de640f87788edf207c3b747ef8fde1ffa3bbc7ef0eed1eae40087aa8f5320343d44775901a1dd23eec80b0fb91c2640587088f63202c3d846c590461b1240ec8270d891f8e41086c48fc3209436247df903a1b122a6c7df0a991f763ee854c8e831f8c2a6473f8fc215320e6c74103991cee39f81cc8e231cec0e6400b8e22002a384c70900150d0e1b58342868b0dac1a244bd8a3a12f2236c51f08d911c628f847088df147c23744738a3e11ca298c51b0a6114b628d852c8a5f146c297528b842a4a42940c525251549760ff9280827b149409e45438a46150a926c2132499496610a925ca4570e2c92c521d8b264872112c211044945f60fe922a84771be48be40dd81ba08ea90bc389242d48661c49218a44318a491051fb871247ea8e9c57723a5481e1c49206a3c70e048f1518d8a164632173c04b05cd0a361ba828c844f084411344138a52104a12fc21504bd098e10a826284c3085413044d38a4a134a1e5c38907950f161c483c487870e241e1440d8a521032205c529081510462948410861b0dcc186431186e60c42189c373062510e61c5843886af0dc41ab42438426090a11fc213047d0916109824484cb085413242b7842e0ada15dc217057511061c5844088770e2c21d423d842608f21d4c387075112462938490891f149c247448d8a4e1232185c37306150c3e1b9830e857f085c15f42b9842e0ae215ec2170579099e10a826687570e1c1d543a7870e0e9a1d1c38707450e961c383a4878f0e241e343c987120f2221fc38b087d122629384888917149c245453f8a4614fa26dc52509b5135e29284d689ab149426a44d98a4a13628c5c389231514f6291853c8a77148c29d45418a461502944c38725114a5e2bf91f0a4970e2c9255239842a48e28dfc527237d479e10b91e6a38f0dcc8e35295836e04da949c1651e6f1f4c394c8070e5109062c982408e7b1cf40e647bf8fb21efa3b8c8070ee13cbe7978f36a5230a040508262a51f1644337528d8ba617542b4528b830e04f2944c06b0b260eaa943c0dd01b200a2942c0150aaa08a2941c55d003a4822940c51b0df214c2819c6f9094613dc093926d241649f27c4cf89088e118422e8f609f133e2422a84511ec53e267c48469220d3cce57089c9063a2b1a21ec38b08793cbe7978f3308d240ca797c45508a23cba93fc4f724bd49f60f881730329)) (q (ReplayFast.packedGroup 6 0x8f411f80170ab2099c66085a707ae1cfc66787950fce0f1a60acc1518da346a60acc1518db0dc41b9837518da08f2617c03f041216141bf822123ae1d1438693cb0b3618b42e187dc843f0dc41b98375043e37ec60a8c2f18db006415f855b047d30be1b983750479305667f837306ea345468c8cc30c0b347411e8c2f0ab200fc1b88375002e017c1338c151a0618141359184985f0dcc1ba823e985b0dc41b9837505720adc2ad80190489087e10f8d63184f37dc61383f118d9309e61383d71b39309e67f86e103ca0dcc1ba823f0ab2104490347e787f20e4210fc21f0fce30869dd8c188fcf1f9c609d3bb185d1f9e1eb8c2128021f9c2d38c128fcf0f5c61087e70c3e309a610d3bb1841309e1b98375047a08fc9dd80170ab2309c1e484c107da30b23f3c3d706fe32d4107854d0f1e33fc1b98375047a08fc9dd804f002e156460f8c21078e0fe43f34cb599fe0dcc1ba85830b0a091402f8c1e98274eec609421f99fe087c69e8c719b1233fc1f18d76843f087c6648ce707c63352302c03307c60fc41eb8604843f161402b8031043e35a463887430e961d14385871d0e1a1f9c039859b083e352a638c3710f9a461416082c919160d8413781b3189531563868c4580e6472c2cd421f80620dc462a821f07c60fc41eb86050f9a461416082c904d6320c9e98c448c0b161402b87430e961d14385871d0e1a1f9c03a80730b3607d406686052535087e01880571a1e34dc38587e7043e1d2c38e8073083236e210fc3710f9a087c16082c918e24f4c65a4d378062161402b83730e321d0c3f280750f9a167416083270cb20cdc69b4c5598aa50046d083d9279e31c2a00c37106ea16fc054826698ab0fc41eb9401013a02a462a540186e20dd412f53ff8a9e08fa9fec03105961f329fdd3150b354fe61b9880aa7ef15cc98b87cca7af47748c2495592aa0c7c4ab536d80161d2a6f0d36d178a10644cc4cff86e60dd467dc59300d6091267accf519f6379c32f8de099f7198c3308dfa99eb34c469a865d1a7133ce1b9837507860f142ac8017048933b62d991fa988333b46208cfb08c633fa640c061010931066768cf527ae32041f283cd188233cc9fac047036a4ac21c7c585071d4fce26091faa7e311d49f7c06107514fb635b93eb83720d925bac7490fde18ea4f7c37306ea2dd419089eea7d30d7c52a53e78cb20cea9f2c37106e64f8e08e8629057d4f863f685d0a7bf130428a53dd977e0c845c853db81f60a429e7c37106ea4f3a9ecc26104be15440078228a7af33fc2348ceca7ab0dc41ba930ca7a706cc1b053d186e20d8a9e7c09d04bd4f362c2805707254f2e2c28f38a79311d492353c7822604e29e2c37106e64f0e15c82b70aa600441154335a77a0cd29e0c9c1063a2ad29dfc37306654ef636783730dba0ccc33753bb86e60dd402f823ca77317ac307539b893e4e6a979c36b0cfe1f7a5e3c1fb25e5266e4cd8bc7178a107c4cc4bc7884e106c4ca499b93362f1c20e8bda8c4f10b41dd84e7226d188e3138622a76f19fc35253b59e9a431416a8fcca7671c1495653b1840a150a9d7c3f11ec54d760fe80cd26ba14d29d6c07523ba08828d3c1e9270a469a9d5c38d07654ea60c4869509ad49863759260a74f1c0c33852bf81a2034c0144171a57e0dea057c0af02e2065a9d2c65306254e8e27083bb082a44b29d0c2030a7d4e7e10291baa65b07f420e932ca73b13f40cb539b828618fc2385399a31e00a4155830ea3df027410a91eea72f393c0ad8f5697c32f8420d8bc8a56f106c53c4bcfa56e14c25beca1916fa2f3a9cac4a114354e4e0a784909e6f07e479b539189c626f29c7c1f902d14e369c68bd1094e285a9c6c49b093a286a9c5c63f0cc92ce60a0814316714e262ac8264a70f0f6c40f90f307e244fa9c2c11b022e07a289dd13b1e160f648894b738b9a17245b949e793d617244f353838b9a28da9c0c9ab016e26fa4d3c1f70dda0c8c1bd499fa702269c20a899ea703108c20c8beaa6ff1bb433e84ed26114df61b8817d03d14cde06f85f3266d4dee27a84a324bd4d0613185f726814de62ff80e108214dde0a881e8a6eb1dec3c05373813a4dc295dd2bb04e94dc62da8262a57307fc95c536f8d064ba29b6c41508462652992c7df264948060f787250e6e48029b5d19101dd1cee39d80eea6d3010405e536780aa08d29b2c5bd04c94d8e33e86a4a5db4bb40cd5361808602029afc14706154d7620087a50fa94d5e27a81f926ad4d6e08882b6a6b3053c24753578946498629892610d45072e12481caa6ab0e2c1c484d4a6a718e40968f9ca6a3060c0f4481b9036065a3fbc67d0fee4b34352534f83b613629a6c4a324b94d2e101930ea693043409c5347808648d40145345a46a01fa9a1c7290f060dea9a0c5bf23494cfe2c783a8a67b010c09c533b8f761f4a99cc5e9019a4a6e94d8400a66f0e642084193824e064a99ac7c50fa14cce3be84bea66328040cb932f8e6e1e1a996c0cd01dd4a9e37f92a6a6571edc3e78534a42b02ec90a417982f205ec0145329828205a2993c1e906060a3239dc7230e754c963f8860e8e2b05dc3418714a6471bb498253218f42100298fc64d0dc54c761dd85ed0801188e31186e2a63717b413d5319809608aa98bc59d262b1c343a253138f0e1f5c29a529ba536) (ReplayFast.packedGroup 6 0x4fb2126cc3b184230d468a8c4b191600ec164810518ee355c126854b0e8609f4110454b843e1da43b282a50a96186430f82351aa2015402c8c191a7a010407d8475196a49122a3c57b0c3a088415287650e85093e12787430442151c2a282a50ea208c2127c7690eca33ca126cc3b189609346b793cf1a0e119c6ae81b908ce35741b8837506ca1adc6b4826b151d09366108d15043e312c9e78d07020a30ec164803b04160dc41178d6f0af6187423382211aba1d0c3a381b90eca1fb41b282a70d321adc1a0824d0492093c6b487090ba221ac67488be98ef322c2308d6e986b30ec6108c83186a11a463b4c83990632142348d209907320c6498c9f195d32a60f886f32661327e2348dfa9927087c2c38cff1a1e32a465d857d007e0dfc10f820b0c3a0b2c2288221193e1d0c3ee85a30b5a4fcc6494d0f88c632ea67fc2c908ca11a467f81b91be133fe2be803f04421d1c3f68cfe9a0707c49984cff86e20d9434c8df10d6e37fc13585a70ba218246df4ce983e21bdc9984c83a79e320c2348d1099cb056c03a476d854e1db43a04c7d8de60dea61dcc21199233946638c7d1875336626083c498fb340c66c8cff05ca31f42348ce899cb30ec68783711a3631f42328ce49a370dc40d983649a1f340c66c8d0f06be0c541758d19808e344e08981349a1f340c66c8cff86e233fc67081b906c133fe2328c7d008e33fa681c45119d133fe0d9919299e708c4673c54b054930866108ccf19d230849f28ccf1992114466c4ce5a7d633823fec7fd0c75333e16e93c499870b649e24c21843209f46104cc1802232d600f80c0992301040408c71802e0302618c011185f007c05f4c2d8d6e177a610cc2d185e308461893e51b9611546fd4c31a7ca30c2616cc2f27ca30b46a84c6d80aa05640384c5585aa35ba617c37306e230ba622c5530abe177a620c047238530861b88373184230be16f935a984330849f28c2f1863327c2288cba985f308423493e508a6375a610c37106e63084160935b1ade0b546454c21a7ca35441b8837318424d6c616cd6f08aa322a610cc210f9a00ec613c2df191530866258c2118320dd49ed4c218e8a1c343a5871d043e161c1ba80550062311260fc26f230930562c280570b3601cc20f8390982318242cd49f180e648fc2cd49ef989609a468349ed8b0a166a406c1b301891fce07180be8f7b023c0488d072802350a1c9c2d10441087e620821f06e60dd49ff8392877b15642ef439386e60dd411e800d04510cd638e8c14843f087c13ec27d0ae615c4664427d9ac615f4672421f9882087c67f8d6303ca0dcc1ba823d047e005c2ac8293245e0f1c6db83cd1b39099e0db8364843f31044f88267043e310419a865906e60dd411f858304fa35ba19ac65906e60dd49dd823f18da160c13e8c191a2a4c5c9fe427d807e08843a2870d1e71087e62089f104120cd4133821f04fa0dfc01f82210e861d2c3a2870b0e3a1c343f9846908c6114440689ed1e72166c31687dd0bca27bc02b8c1507220e4c0398417077a03349cd84010f4a1ef24f7cc4119fe0b9464849ed86e60dd42c1823e901b33fc1b98375101a160c2c28245192236040068019036e04d2406cf390b36197c69580570722105c69747f384ce27c49dd8cff06e6307c3f3833b182109f662087f304fa08823f9c7450e1a310467f8d3d0b0a16741b9865f0676349a10fcc4113e2099c10f87eb0e9a088401f8d6e843f087c6b7476382161c2213ec0311841087e6208cff1b1631044f8803f04ce08843a1870b0b0a1f9c2cd876308a6117c37786031882087c2e0837306ea2024122804f07220e4c2f484170c7e183c3f987f10f764844238939b0392051413e89ec9013153c2ac85da8ec7310410f826713e21f9c2c2803f04421d2c38e87430e1617043b193bb18611d8e3778057182a01cc1c88393093207d420f85e90ec6202419489ee9013050c9c5880902c91d8e9dc8763101927c64f88cc8982716cc90349f186e60dd411e823f001a00642ad8ce908c611442348ce119b231f421f8135098206d466783d918750cd619a826713e12ace9e08ab293e333941b98ce9277a2afc32f8337198d0cd61338cff06e60dd419a8d871a7a362c01f89f10cb208843a2870d1e72114423485831af632441228113001a04e24f8ccff06e62afc32f83371a550cd619a8c13277a0dcc4f883371a69304e1b9833318251f9e01f87e70441305602b80749827161401f86cf06e61b743378abf2776304402b82210e861d14385870d0722166c20b89f11a5d3046618865f182d181632f8abe87f300ec0ac93ac866b358c610858506e600c411087450e1a167432c89f1066e349a133c2c1185a099c6618335277e331a19ac2c719d1099e1608267066a0b0c9df8d38866b30b46904267858230b416582d1277e344a10fc21f04ce0b0461683f9066a33941658d1a866b0b0461683730c0a330c1638335198d18161608c2d19fe0dcc1ba82cb0c0a34621fcccc905963452133ccff06ea099c69e8d63199216149dd8c1900ae00c4110874b0e8a1c7462a4267843e33fc60a8c71184e099c67383f918251f9e3a2870d27950fe62c2861d041e0dfc02b8d370e161f741c8846308a20fe41de8ded1ba236842608cf284cf309c2c2861d041e0dfc1b8837306ea30bc9dd8c1100ae))) (q (q (ReplayFast.packedGroup 6 0x1caa06c0410181502e55085cf1635502603083a6a80f187408282a6a80b0414911480390061992948c6ed25214e762db83c8982315b460845478596151a9aec41d26b91f9e2b887e687f30b3c1fc535783e64e729a9c6eb26ad4a9610192a4a383140c9a951b1893647025b7d3bb2361289e1ba8b6e944b2894513532b83fa4caaa01c0fb26d1366624d8d98983f00dc60f4d418076350233bc3710ced4c76067931ca60305dc98053eb84da4faa65dc03119751d4601f8750a587080c961540183e24b723d1c20d0f451f6610487d89803048460053ff81ae48ba8c6c52523194fee10b821527db0d8c1b3817d06ad4fae04785a704a54f9626083c8a7b7012c0db82e902754d3626f934ca79701841d6923ca6b319549ac42f58c820bd29e2c50926954f060bf84d6a77b080c29e53b98db21b4c3159270a75b07640e881baa72716dc1e553918b160e9a9b5c06503d14d4610080d303d13e6e23184691f354d0e2c38232987730ec16482d5212530ee61d8f86a667188c15e4bf98a52035c0f449f383ee059242cc213070e164c063485790ae21642b4494f83e207ec0fb894e825b2fe4096812713e52fe64d8812b14b9289e5138a31144e12645fc53318bee15a2995c0cb084e4dac8be48278df2209a98dc0a709920f2298cc09d04c94c2636586d30d714bd637d866ca56714949a8529189da19f49b1937f103206f4999524b88c2117c6b9522b83e24aca913c1f10162033494892b2a44718741524d998de207e4995939a998b0b541668cc49b0b48646cc4d41859e0882680c2090fb2489c3d14cfd882e2c0a67bc46919d533c69218616988734045b48c431892148c29385250a5237ec67b8cf1251235042258d7d1b0933c66248dfb19ee2da462185230a4a33c42258d7d19f9340629385291a0233dc229922a9a03149c292843b2496340400c855b08d2488c6a0529b93a212544e651dba7f608828e1c1b325e9372e01d8dca9e8301141144e03a53616142c38e0308d23402701c5850b0e31246fd8cf708a234026bec1b50a2133de293852919ee4a246be4c438a4e14a46214d558ed21c6265cc2db23b1325e04e8262991306cc96a4c7b836604da630c71f0f2d317602a93ac98b3017c02091da98932da461c8c4919723274647852519da0f3464b4c4996d230e464785250a520f5c90c8c9697f701246f8469d97f61a7429185251e81300634e8bfb036a148c292851097f72da461c82e71892316463a8a330d9a1b6c3378bfb0c1231725fdcc7b1466197c62c86df0d9a185c6fd8c610a4e1494600842d17f5316662c8c4e84630bbc1184c6b83660d9a34ed19f0d39300e17482248dab0c8c9a181648d3b32b46358cb9197e1a7436a86cd0d72355426f8b69187201246f88cbf14661b3436d8525191219bc32f8c029aab2da461c80491aaa37c617191989aab32fc51986cd0a461b6c644866f0cbe301a635cb6918d64a5c61c4b6996d236e46aa4dd5803e003c09a4d559aaa375465c4dbd80aa411a6aac3eb07e2353a5b4cd55238637c47018dbd07be2da26cac04324a204e25b4cdfb1b2a2da4981c1b71a5b0b9409b4b699b5228cc36685270db61494696866f0cbe2da26decda507a636f2701cdf123864c0c6eacdfb1baa380c2288d6ca607470c1379303233f012c8cf53039bf6333466e845119d537c68e18df11aa94b5617283669be3148c2928df0a5a716d413252b7952e4a760ff86f906f647cc92e51c3992e0f646474d559aaa32b465f8463191d34ee69d865f0cba34ca69dcde90cc634ea6aad1c31aaa37ec94e84631bb54a768e1844b1aa9390629385291c8135566fd8d73089a355294dc5270a52161c2c2922b99e24a246a052219bf6355267cc5270a5233e49448d7ea397010c6c6c05f0109340629385291a024a246c651c39bea37ec6e484511ac1359e2da85d8946728cc6b34dfd8a4e149421d924b0032156c9114a33946637f28c9d2930a6132ce2a88264946711a42288a3319653d060dc8510877b153c1de4dcf802e02f2519cdfb1b9d28862108a20945b0d1c1b049b5936a28cc51584fd145928ce27284f114653ce6067931a9c830eb46ce4e27a53a184270bd3d700f138362228dfb18c137fe1d780849bf7149c2928113087537de1c592209be31adc0db85129bdb15fc6ebc2e3044d374602292429b970b541104c538cb2493a621cc532512310a635c57f05d24c6262ccdb918b236846354db98a4a14a46dbc5b30785368629185250d6e143a6cec061074931661ea83ef18b1362e2828425016607bc374930326613626376867d2611361e03592d49b034adc53949b5936a4e444db4d7b8e0219d233bc6fd0ced35de0e792d29ac701641194d4b84d239023acc2a70eb22dfa69ecd3d05960b3470a4d3d9c2e0b547134d378e0219b4695c6d90c2d347635b8cf29a3712c42a14d118b6630b267fc68909a533ce2da85de99d316d42ed4cbb8ae6461265ac5b3078d32be16a87cc993f156490441098b7e0f22046c385021202343844c938a1e05fc28b4c858a1e145c0bf84da990712ec32484b298ef161c02a823298770b2c7a043918b0a015c1c84b7f8b4e09b45bf4c358b0e4d9a60cc5850b3922fe2358659096d21ae32a93928fdb0e8c1d58061076d1d4601b80311c19174600f80c48a971304915427d86e2) (ReplayFast.packedGroup 6 0x255a4adc323064a256a4a9cabf13020ca44a94955930a25541948321130526164c8895b063a2612a93c1cf0a814f5e9eb8074a9fb1294a7e5525855a18aaa91c4d30315548625b93b0a9431b4c36c94a0843b4c5410e549da93a28624d7c9b1063e26ba488c851063e213247ec911063a23f2a8fc6e10dbe0454a36551d8dee0deaa8dc4bb218d54662e49178aa2f11d41d955158b160eaa9eec3950969411e06b840c9cc3015c8234a0f87a239824ffc9ff063e283a5cecb9d27b9537e0ff81f303f226c250bca17092e286aa58d35916f92efe00f82bc970b2efc5c2538d8b160e8a29fc2050a7d18062a7860096fb4e345be5455891252c2535ca0d03da29aa8a3d0fd228e112c8a7419ba9be4cbc0cd4bbba8aa2eea300c5510c01544e2db83c6a96b07c4a5a55118c825312a87c6e10dbe53a604d809903d125be211841512dd473637086df29d2529c8e6550d80ca0e9aa85c5b904c5542605281e8aa0f0b741ab5505886a1242a81c19d018954062b3843ea9ff003400b80c4a9fb128c5ee54fb829e212c18954f986b60982a7bc047018a007c09a54f5882a2b8aa79c2af289153c619484a729df13ec94e54ed8a1a4eca9a9c67f26a553ae00b83a68a5f128c27b852ea6af13940ba91bc9f8b13f47e29356a9c71294a7154e98b720982a73c1270a020592a72c7bf0f0d538e0938501016e538a976c1270a024bb2a71c32102824bb2898c417077644c2a1dc049011149d6093927491df0504320943a90a3214419088eea9c31fb41d754df83e20deaa6ec1fd083a14d2a6dc4f52539531629093010d0653120b2c1ed02ca0deaa6cc12703ee140c40381658f061e1c394873702c9535e1238356a9ab0c8c55f531d882a4c72a69c30f061a052c90454d18f764e6aa66d4cd06254ebe9d789e909462db2a67c4b1273d53360ec8356a99716bc2ec54c98426085c186545d8b72325a0b2d45d02c9531e33f880f0d4553163e287e2a98716bc2ed54c18062477c65d53318bf64cc2a5fc6e70c621992468c14f11a221aa7c7cf8f088a3da2a5ec0150046031259fc31d167d52ee37086df2973043409a54b783120d92a5ac5010dde18c42e486a9260e0dea468c6290625233e023813489130e2c1c384889097085c1c586290ad12126424884b0ad1233646788d10ad1232e46588cd0ad152ce0068017034a0312a0fc2ad061d4a4e25181f9024e4a4c9364d998946050c6cc938b08aa507aa58c149091d4ebe25284a113c939fe7cb93af1cfd52be0bf843ea9531baca5454ad816e48aaa55c67f0c621a8aa54c4f90a59529e0508262a94b491426d54a383f213cc234852ea943136c0ec8490a83b07e40a0852ea3eb1b9c0fb91f528394bfe0a192fea93f18e47d1549d882a2852a0ec329100d4eae03793aa8c6720143ff86328d830ca4a0e46338c661b02a4dc32915692cae3758f3693b32cac194832513b12cae4ee8327165552665ac841516a5525e093816aa92b142c96c5493868e0982a48c0b314ad523e25585428a5f4a4c297548d8552471aa45c14f062552269719447076505160a28470a90f190409391e0a41707e40fa89709f8b482c2984e358de22c6261dcc3b20023c8c1668fc498c3015c9e68c6100e506fe0df8e348d831a843608664a90b3be432f8efca9071bd479b47538ea6358aa40c6eb09ea14c25cec329063a2e7217ac14105e9301626c84d3030649125f7cbef082a3012a3fc72b13e551f631f8472a8f7141c26c5479883650a2a3bc807260e4d8aa3ac58527ed51ce02b8c2f13d951c60868150a8df190419086669c2f00c470b42578eaa095aa36c11903d151ae06b946aa3eb47d43c0546b8136027c5fc9443081946268c48ec91d760f5c75f54698312060421f5467806232ec02b91dea8cb00fc01b8ed8a8c7053c1885461895a19d29f0c031006e384a833c45120cd1d1e9f087469ac716246b1545f83a246ea5b3cb670f29510608c94408c5f18bc3ee4d3d88362a7a40dc17510364d8a0dfc2191a7a388c1648e4283330d1c175416b833206f40cd416782d606fc0b3545d838a0652a2dc34706c951660dc8366a8af1bcc97f5425879a50925dfca0f064e2efaa2acae308362ba2566c9d315d60c7456652ff83ee4bfa05ec09b0179514e55b89c9024a2912a28d4151fca0f9474b544f85c647f2a26c42d1b31512e27e929c97772eec20a8bb2a89306241ab544780d64822a15c06728554e86a0c93a1018551162c38c770e9e166a71acd3d1c69510e034847d075151061a482bca72b128c9ca543d83f2129c32081410de250f2a1fcb1326262baaa1ec5350fa650ee3948771100a0bd40b282cd0cc93e6e7b38f9b1f4150e60079437802e0212a1ac05f00ba0c4a6e7c00d1b9d50ce20a941ca86340041638fc4a85f0c8c54b542d93ca126c4f04b67894e127c5b2479593d22db424e8b66817b068c05e4133808e04ca3a9c7530f2a478aa15c2fd048550a60ff9312a84f026c0d180c4a84b481c7f9542388f207a2a10c34d04c950760fb941ca83f4a4c29a541d894e4c4a8e2d1c508e5506e08882baa83306e406153138df24c4c11d4c2fa47e01ca099c1b3185e04ca976c1ed25d9505e54f89bf093a2a72a0ac3e307d63a22a09cfdb07e23a3a401c09d01811dbe3b78802a823045415d540f8066015463b8d559aaa)) (q (ReplayFast.packedGroup 6 0x4bc6a9e92f115d14a1654b929d153d41f64d58a4d149e291c0fc841b2a79406626f8a4a943316bc14990190bfa17fc1089243250a15fc00685690766545423a82dd1431406636c87fb2ab654dc989831101c60a4c13c85ff01aa0a0c08081eb040a40626aac0551aa94066160953b0926202c83e90191c523f447d2940f1f95406680c8e0b04d238da80ccf152ac23a6c1349018ab0b3cbcab08f26a6270b8cac182930bfe12bc2d782c101c61adc17295850bb541f654b8aa115362a7c20d93129e2b15cc2bd8f1504d241f2ac2c56b0aa60ecca8a804f0032491470d91df1e4d560e3fd955b2a6e560636c957f867655e616b8312a9670e1c1d945798af2405272cc845113e127445347fb8ff63964abc80f501fa1b6437086df07660e1c1db85f10bea52242f9835f29fe5454a47847508fa12bc0f495110622202ca59957d8092509aabdc0551e5d52ce1af8581296639b49dc82df1e9f3d2c7ac84511e9d55e63098e5898233e9c7ed8fe51fc6161c6085267a4ce22a40ff88909cb339641db87faaaef2a5c51d927f153d397e72f83cd07c6398a2bac5750ae2404aabac5730aee15f488e503f87c60f3481f55738b1a482272cc35f29ee1fec72c835f095e53fcab983b2aa1f00fc9fb4e599cb247c41af94ff2ae21fec07183b32aea0baca8782930b1617e44258e1aaa1f0d7ca7f950eaaeb1b64a88957396d65452a87c3b30db20a4c13c85ff2a2a11d423e95110622543aab8c58d050e4822a98c58727ed396636582930bfe09e4aad835f0ff6038c36c8e5905c60ba416e83b7076619bc18694ff2a2a11d470d950f9016543c7aa8f2d281e3d2aa87c80b1cdb39b42348453219d39b6856845521453966a8785809cab011ca5c4e23867654c270fd02b04d6406270dce551c36387c2288e229cab395423484531cd9395672c84551ca955be2299006aa5f1b64a8882eb28c654baab6c3111015174600885d0aa1f03f407a87fb052617fc1af83b70766154490386e10da61b7ca7f951508fa11d40f4950f018a0044a91c35b0d6e548aab5cfdd1e3a11547f3554b95e2105457b54e395c22be49788a449c132be420b8af096d717fc14947fb96d61fec36c954b0be617bc90385f101fa03d4a718e0925e9538e36987fb06be02b41ad86cb0d721374a7151e58dc21b4c36f86d925064792aa5cb6b0ff603f407a93b129da4ecc95494bd09ba141caa584ad2a76551c16b82e30b024ee2aa5c35b015a538e57d8ae1148a552c56a54b3914e22bc2509423914e223c93f886696d71b64a1192f529652d365a6882716d552cea71835f2965508ea7182930bf217f42ff9207284555a654f925f152d559e589925f15d5508e3fd80fd01ea38269848e0906be508aa71c7fb01fa03d4365939f05261b2c2a0835f297a4aa414385070db2538c25695470cde559616b82e3143216045c354e38db212dca88946329c5544619d82d729150dbe379836f2a21558e2fb91fb208d538e57d8a99148a2724a718ac6a8f32b8457c8af128f22bdaa9fcafb15c22be45788af70de607fca9f518197522f6c53b918125e152ce4888ae115ee49fc52247fb8db2184c3fd92f50d964e7c2e085e3052617fc48894b2aab70a1c14947fb8c26170407e82930bfe124c36585e30ff61504a5947fb8926178c26e87faa9671fec2798af68ff72b8457c8af1082e55143fc87fb0fae1e2492e92c715ee4a9c5224e098dc21b7ca219391296607a2703ce0904d6381a74cd55b04d63a6283dc26920f5352e7098d4b1c65558602a91dea9f316e4a7c4ead84d63ab2aadc0552ab5557e2b991de85130a24a85555d8d961b64338555b8aee477e01891df044145de8bb91132242111c8865177a2ee111422e916ea2ef45dc22891649307085c4c1555980ae015481d55578c3618ea4adc62912b555562bb8220aaa73e7c8bd84692239554671b826b1c51553e827826b1f9554e618f8826aa0b12cca828510aa6354bc17554238dc21b7c36c84b30a2254e4a1194a094d754c4535554d975610845d4554b8de655260b98d02aa7307642598511098a1242a6fc6f70b9a54e43074a639d920f4c85c49af935e298a5e8c6f517a149d60b99274936f049c4db4a6ba9be29aaaa3c6e10dbe55069c2843a935f0ca44d752a9802600840624bd1884217349544a17942e129424c8bd0a9fb07dc0f889b291fb214447e4f8b9f1611447b25395975255045d54a198da61b643154911a72a53f450c485192220ca442855458dee183aaa1c1f702c52e6e5cd831d145d550620d8ba6aa7f106c954553d8dea4aa20c9c1ed03254ae60ff86f90a6a47cc95c553b8d961b643375539a55e4b124dbc6f3136e0ca40b2500984d24022a9bc1d103c204024dbc7d70e6e14c4503927d136d54d65ac84a713bd54ce1c383b0aa63537c0fb81f1136d4b3627692cc94c7298c18e89baaa5f547c15f4be183ee07c44dd4bdd97c22f729c3c42117dd066e249819a91fb23f4431526187b242d240fc631094213d493043db87b64e1c40f83f307de43da966c6ed26024b349db552d8a2a1502a95c059046951562e493b6a5b3142496c419ba8aa2df2092c1250335531627394c4aa53430432e90c4a2a342f48aa865f22a150ce1949432930b1ffc34f4983aa3e00a24c0c1af040d256e08e843e92a7254c4ad8991064e) (q (ReplayFast.packedGroup 6 0x4c2436c8013002a55942b484792a09093e5b5824e9d4f28943fd4b4d969a09bc1368fb0969b3a9c1358e88849f1b6412792f52ab6034c03d95111e292ce649b842d1281232e2db83c2849f0a4c069807b1196081430095712612141c25584b105c60b9416080d52a8e0cecac082ed05f203ec2fc83c31672481413c83eb07c6093a59ccb3922c2452c2289102967317e41e18a189483404c83d8f12943328641e983e521ed286676c83cd1ddd232e1af860101a60b8c2c0849326120c5450c84af06620b5c52082931f721b4c07d80d50bfa17e403d84dd00de1b6407f91890c5628f47db884911962d3459c9482a3131b8436f93852a8e13149bb4a198db20b5caad8a18a2db2be42108af6a28f0cec5be94fb237d3c9687e8c0587de3bd25eec01300360212525c061272118061af8b6b2986180406a8f2501a6153ca0485531e4a1b2c52586b70a7e0b5c36c92f5062a034c03786e10da61b7ca1c833b122232d4a1a9359180a021421c914700225534a4e8bdd2a4603fc9739456a0fb3bd489583d921f93e865678f8908be11147c84f2594961b6479295869e57116422b91049e4b292c069955b00f61b641989511052617fc78ad515075d3ad602194ba9d2305a439583769d1b017cab94e0587aa3b9269ec0a7099a062a520c493062a178c5358a409a0334f45504cfd88aa3b42525ca4b040a1b2c5bdc6b70a812c1674783cd1d192b5e8b684531f41292e5258292955b2ab4ab78f2a955b11442348f249497124c18a835f14d617fc2e085e31481291e16b86d91431093e74e8e891cee3ad401d8105049d29069788a3d960a108467e49b784d2340238dc0fb01a50dbe83e84f709d62c3a069c0d30e364ec4309836f2612137436c92f512223c523fdce911c090dbe1db80d38ff61c6c30985f50be617bc36c836f2a7626dc10293b30a0e0404a9b83c301a655cc188880b23110dbe1b787fb0e36184c2fa85f3136e0814a76953702020d6c06480d32ae64c2428384dd062a49d419d84ad148a28f457049b786de124c38d86132612137478a436f86be1c6c36c87fb155a54eca9b84930bea17cc2f189b7040a4ecca47850702020d6c26e80c901a655cc188836f101628f45628aed138e2b4c572948715cd28f656c836903e20ddc3c387370efa065c56b8521039a02dc59c938086df292c5288a3d1486291c51f836f148126de309849316f64c2426e835b2a76202c4db4b7b8db217d42f8948906212ab638d87fb0c26124c2fa85f30d960c5498482e329f213741ad95670676533c1af82e52ab229aca568b7b152e53d455689c715a6049c1248f3aa9eb53d47db54ada4be0ddc3c38737153e52b456d55678ff61c6c2fa95370be2522493a4b7b969628345bd8b9f024e092478c8f3b04de39ca836cfb720d949d636c9578936f5564535927524be0ddc58a89d1136e1e1a93ac9c715a62ba493a8aecaab3293494e8a42aa8b29cc20b8a78960308143894ad982ea05cc56c4ad796022b5c4108afe8b1b163411f529f8dea4a7c30751bd82e6033c8de52eb95c22bec18f8ac6a58b2b8457d83291391389624c8b0894330ceca4584b48e371c6c10287fb2a891c6e50c8e2505c64c2426e871b0ff61b64a9d955b052617fc96292ea9c4b1fecab68e249dd32d6495a8b429c4b3ba436586d31432389435c84dd2aba124c38d8f1595c2497c57b4e258e362a647748fb92ab61fec16086d91e2a381c07192c51c493c567748fb91e29554e92f8b14a72b4e5492f8b58a5d72bc457c8af7083651e27dbcfb704d64baa7dbce8f04da3edaa3ccae1104e2bda83bc57300ae477a774c71b0ff60a4c2ff80d502020814ac183151dd2124ca3c4ee98db24bd238dca190526035438d87fb020208147744165824e0592774c35f06b63ba498484dd076e124c2e69566a0b32a5c4df832915453ba654b8a9f137e28ec8198a949c4b389477483eb1d0d3ab6727902b2156503c86f471b94321c6c36c955b0ff63ab481fcec921860f948554fb985060a4a78ac7fb1432556c78a8e999d323f4a78ac6d90ff63ab6a9d92c49d333b2413490589c4b09bc74c452f83e6049c297471b8db21c6cac44e079c4a381a748cead1f7209b47484ee99dd209b41378fb69dd33a647474b05960a10545894e2584da09bc7124d3d9a7a2a6a3e4c7c907d60f8c7664e05a0ee3c2c134900a9b030fac1e88ee89823105c5f5471b8ff6556c36c871b0962360238dc7fb2ab62864071958305260a0c1af849326121374abb95670b9a124c98484dd06be499ca1182e305ca381413c8a6b062a0b042f192f11a961c6caac80730e321da46088f1523bd30468098c771f591c6e1718d4b05ca38142ff8279095e4c2416095152aca554c0278019087601cc26087190e3e1c6c3b487eb0e8a31dc81f87cd182155fe23a811e9b0354dcabf4a198d96360435b853f0db2286497a82932a7f17fc2e085e32a7d562697a9582aa7f2444a9f4d818ff63604ab6c2052a8b0a4ca77c0d502014b16a9b956ca55f4abc96254e396322bac19489d29b0328646c0953b097550fe54b9429153d4bc6978943ea3031b64a8884b69b031fec2e08a1909260c541af829301aa17fc2f18101040a538c8c0954d29de36025d4d53d17514abe9579544ab0f4bd419d4a1994320eda989d28119694bc6978953d1499) (ReplayFast.packedGroup 6 0x37bc6398da327e6374a620c61b0a3a147c2198103020e31046464cbd964a04d263cd3f5197a35c41f283e107c60f3463c8df31c02369c2d993f308a63762a5dc099013e46921c7c5210a3e0e3aa5cc04501094fd69fa8d70a95b044c01454a18e0a14eaa4ec705241952560d992b0a7eb0f346d383e507c231e49fa8df2a923187c1525489805a01ca91dc5f324764dc2a43c3730c961b8a084c0a90211520e0359456a8fb1924337547b8e0a17cc2a081d3082145fe009802101813f068bf82449e7f3f0416a82cb1e7d518e05a9490a8af164c1d3544793aa18c44eb5365869e4d927e0cf1d059a3f02801c6250c421b8a7eec44d1fb928462289002868b28441a254358d160d5a94cc12f02624a1a699c0cf253134c66998d3103d150b632386450ad1508e2da9318883f17a420f860e82e307ec0b846678c7e127c33351ff872a47fc0f0841082e305c4078539b828618fc379837b0f061ca43dd880513e64e6c22a8664a83f050c24f947ca7d30a5c07092e78bfe4b9c8d553958e5654729c0c6d1095e4bd2678c6f519e147ee37d86b89aaf0e549bc4cf183fa109c29a407981ae33c49ff807900c210dc2f991a50dfa185c2e9918b247a34be10086b7037533c607d8079886e035c2f991a527fe14a437e8201020202ec03c8cf10a5217cc40980ad270101e636e858f1a5e462c8fd81e900f24632697c6fd0b66185a21bc5f30dfa10dc30b48138dfa204c371868923f510de9ff8397072a4cdc1c385f301ae469429486fd0402174c2ea84370926355c07d93950ad2031c9f486e306e64bd419d880b1a5e311c1f28d269aaf10dc631c493076d10de37e85f3040217542e993ff072e0e5499b838701ae469429493950ad2031c6318101017202ec6768029086e4632631c20101f60eb49f486e31aae36bc1f28c62a7d3462c36e86210c9e07a48c68151003e0f229cac5f327fe035c8d285d3072a00841e4918d0ace00949225381836609329bbc6fd0c2d01e62418069075101de324848e800301e40008076a6db1c0c258853a879716cc1e5532787464e34988c58f0dc54bc631b86389f372b5c8858f9a8c732afc31c8b1ca5df084c14652e7a4720a3293ad3110625019603283a4a4cf07ec5004ad795ae447a461c5e906f1230646088c3005148162a785590bb146f6132828ca3630e8c1d48065234907be0f780b11035469e36986c70c2d268e95384211345462638191ba86f31bdc9778378a3034db410d4bc18dea1bac5e05147961e2c5c2788a4ca03313dc80c4c6d805e31b287bc4df236115d62be85749a3306d468c50af8d1251ea83dc64f283d0bd619082f491a31954468506d8d1e53ca831c0310f99307e2bb8c1e9fd71c0ca674fb98d1252527dbc65528c53ebe2c994468edb0e1c8d3471b841e1db2127c375264d034e069836f28721c6c1278b4116cf544c3e44b418bfe17cc1494a1990163ba2127c6cb14324e7c127836f0c260a4ca9d953e94330dbc127953b0d962d0425d48cd87d60f4475f47958f2a2d9ca16436f86de034c127953b00f61b64ab88faf10162044a64830d055a0b742c088cd24e20a4a3e4d2050f9228627d7c36f01a603ec1278ee9a07e3ad675a83e307d63aea75acec107e24282711c26d20a52dee1378fae96db0f4484f436f8c26093ca9d86cb06de2d061028b7a919b1b64405881129920c341568b8686df093c069835f06b60dbc6e8807d00f61b8436f86d92986154caad80f701fe0a4c1d785ff2a2a518ca5c8e2290933b0482982691f991d4e2a994c286df093c14985ff04f2556c06980ff01ee37442e0807d00f61adc1b7446b87de0f84760436f86be0d6c1d684930bc61b6425a8eb508d6518c175952f1016085ca8f85650c5200a4940836f20521d4c8574601836a53da127c6d9119a4bd40698849164a50e4198860106b60d7c98486e10dbe093c1028507095a03dc0c5923526ed2c9600880190109093e42484b301a62124a1c824f0be6544c5ee860105c64c242f894090a2252841c584350b0249c2466c71b1199291e7f5826b20c5233612785f50c0253e498484dd05c621240698e8d0be60c5403786d923025604a8893b1027e2df44664849849e21249d88601261213742fa94f905c6034c74685f3062a01bc36c871b25ea5604a88813f144a23361ad87fb148e23345a593e916822c945a286f106d646f2523cb6d253a2d3a466d29d28ae2792424c0d3049e180407f80f705c61604249930909ba01ec365835f05ae2124a6784af06624624933942327712126369860105ae034c12780fb05c6160424985f529f24c2474685f30be217bc18a806f0db20cecac09511027e051c523850708760f0c3158849119a3ba478a4849a40a1b4c36c862b0be217bc774884928ae2a5a774ca1916d70f8c5a646018c26093a262c0412561093e5b582930d961804069824f14963ee4aad80fb0bfa17e498484dd05c61b64262939f1dd13c567db906d1df609a47ff4ee98b024bd48a387fb272a3ba2262c0d3049e50e407f80d50c020d6c1af93090dc21b7c26285071e2a021400c818b24693c561ad835f0dc21b7c0088013002a062cab281e908f2551a262c0d3049e50e407f8601098a3c5404244c586b60d7c98486e10dbe007400d8019246a5594262818a9e2b093c259860105c616042fe85f906be))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc6a98d45189a027c63744378ade351462684c127e6256c2d18d170c5a083c2a6410398f2000c1f181031ab2111c6a941038006040c1e88c7907c60f9c1f58d451abe31349f9855f19a1040e00183e31ab1000e00183e50006040c63c845118e6374c2318def08d23102081cc79098a0f941f083cd0f2610dc6cd8c2d0206148428d86b72832177407186030851040e3d3870b071e11742348451020510de28c83890b66481c2ed85df0be61bf421b80130092011c228824d10261e649f9900319c615a42c78c288f3311a4650479398ae344463446198c261b8a21bd2b1013e481c03c80c08867315c6cd8da71b25040e2af85b31b2635d46cb93c91929000e6b580030206313460584c50a3a146428f86190f4e1c2c3d8838f1a7e0e1c21b8ccb04220f4c1f48d451abe16cc2ed85df0c26185435586e30b1e10cc2b44619898a18640748c1b1ba2332c21bc7930f3210da30cc5210a3610a430183d30bb616cc6a24437898a10da219c6190c46400c68b8d53021610ca21bc4371a121e6c6a285b307d2177c35b8d5e8f27131463c879304d2342421bcd1d086d1e4e2b78c3d086f0fa46af41039816131463c851902061e4c2ed85df0dfa1ea43d785f3086e45fc3e0838919da027c8c691d120064b941d947c19f721e5c20547af8a42147428d92071f722fa23d4c6030a42146c06180e308521e9c3d7878d0e9a0a3c9b98d090f36351495880410092011c60d8ccb184632323cdc5210a3a025c2d683828f27302c290851d0a32146c2d185590b6216bc2d985b51a8a342404b83830f361e3c3d4838f1a7e1e4c06194ff01c610a430183cf0bba357c07d80f50d620edc8d286e308f60eaa3c9c7971a8a3ee43c947978a42147428f851b17e20e545f447938a42146c2ee860308520f3c07194191abd040e2628c790a42147428f81030b4615642d885af0b6616d46a28d09012e0e0c3cd878f0f520e3c69f879304064a9c96c85dd291e346c5fb863117e91e4e290851b018653fc071840f08520eac30184ab0e1f1774254c6ff273d040e290851d0a3e176c2ef8705254e030c9cf93b30956141c5f38ced0be6103a001cd6b0006040c94b8c4c8207131428e851b020612a45ea83d3016e0fa46a28a771abe16cc28585de895312a42d983d31a8912a608185df254e147405b83e914ea141c6af41038a3a146c5ab8b5907a60fa46a28d5f0b66141c2ef4003981635ac63c84c50a32332c0018c1b020632ec83193fd05820b5468b8c8d0222475462682691a1233a41a386130c2a4cca081cccb006231e42b787430e961d14385871d0e1a0e3c69f81031ab212a46a984751b0e33bc2c380550b36109403944a98e961c743a187b10a3a147c30d8433089a11540048d5f191a01cc07486011899040e3a587c118f2147c28d865d08c212a4646845902c2357c9818d28800731e466580031ab2118464680430cba15bc8e58cef0b0e16743f2870b071e320469f400398f2000c6a98103191a32bc3a1870b071e380469f41038226380499e8d3f05820e3c3cb874d020600dc62680fb1921040e2b78220800731e42b7851d0a3e186c22a8c8d279634fc1c787970f261d3438784330006040c085933d0726345c16d8d289c03018460593f108ea156c6ce8439248a060c0088117010212cc1028bf89be701146404caf807632ba6efc70527624e826ecc5f31b8f1c0430b4d838e0232de324866c98a3006409a4c419a3232da3f9c4072a191eb625593bc898b13143d68d648f67323402392b08f5b31e42628c510f5a35ac1f58c4d0aa20f446a293f31aa6027c62081b90f661ea4290851b0c12160421480490fe51eb66b2857f1996371c62683d31a8a154c2a8856b0a42146c35b85dd0c061eb461e80b504d210a468487a701524f946c18d528f5b180c1e98d450a42147428d87430e961c2c3d6838f0852334469f80e9016a356460d83ad28c62d649e28b569b8f15fc6658d650a42146c35b81b928321774071860308521ebc3a680fb18360d9c1609062987b00dc35b87d91879360e30d851d0a3e1ec421984550216323468b8d71836e0b7c09b4c3d991a0e4c0db8c3c98df06e405f845518dd336e29b861699a311842238c8d0a96354a655c00f00fd31462628c511ac931be0238c8c98a313146af8c790ad60f9c1f483cf1ad631346a2857f013e332c6288d5918de34fc1c787970e161c7c3f291d1183600c402b8073084a27b2637c553089a119c6a993c91919317e023949498a313146af845918f130f696a8d28986f027c06044c598f231bc2628c3707c60f846f74c378afe0f846718c2908ba377c2288dc70aa64f242348caa985300fc6c18585071e1c2c8eb4c2385aa418a262c3e518f211442628c230aa230a42bf8cdb27e60f346684c2989ba15441f183cd1ae1308e61e857f07c631ca262cc6f18f208642c083e5079a11442a886b70bba131461180c3036a11a46284c2388a2154c2a88c5f18ae4f94260801f087d131630184510aa6148428d80e308521e9c3d7870b0e9a0e3c22e8469186e06e426282c106cd13162a89063098a03ec61144c5a7e613146144da79a3232526d1c0431a25319635b85dc98a332549f98ca0986f317c61b8c5127923192637cc6f18f1367e1ca84ab075d31be231845107ca0f342a88c6f1bd6367c9f98dcc9ae3) (ReplayFast.packedGroup 6 0x2c8659083e507e24572590d11d07d6440258fc65f1dc52aae2d983c8955307dc9cd4a95a8e207a24f7c5630aae177a43fc87f1d763b041e68ebe90ff21fc85083d3213d21fe1f29260891f0f8c4d142ab830e080c8dd86c9055621fc36793b123124a9c291848f029e03ec2ee833b1431123e244848d091e01844f7811b2a0205e2540c2191e7e422c1648f6a8af315c42bc49fd87ca0fc47ff487fa7624a9c2ee887f13fa454c88983e501f63c2a4fec0fb13c3486c1f583e31da521fe10193b123124a9c4f085230406061c8dd86cf10fe27f454080d72a8245da540c7ed0ab20f0a43fc3af10fd296e89d8d8122560f7c77a4a2987764a424f0c9e116e62dc42e78c0893c3125c2528a290b9e27824fec0fb0f9127be07b81e890ff03ec43f48b98ac215542eb487f8556080c8dd86cb030e21fc08488b9286e0f1245cd3b101ae10446c3828d052521fe9d892a70bba1f223dec21525dd0aae10191bb0d964ec40c392a7001a003c00880bb00fa21fc06a85dd05561ef49bc83c50f910aae10191bb0d92462495388b9091e4d6415548b9840646ec36586c9030e46249538523117246aca2b9409051a15642ad8265087e4df48df82ab86760aaa45cc3c90212157c146843f116f46fc5c9487fa7620a4a3dec3a50752103c2ac83c889b34d647d78fb68557053c155880b095a4e9a155c5dd1dd10a8e1ba87050bea1b8a14fc373028e51b413ec64b061d08be155830a84372d348308fe504d23b62105ca8119920dcc45c827d10fe13643de8037045e322c1058d151ade0b5410d8b268417087c1b982c913de082c593422f9502332426c80370f7a09f443f88b9043e0dc41b9935b1a2a27bc1058b27059635ba105c20b05460a7c11788b7230127be1b98375163e0a7c59044d984fa21fc540837118964f4c126427d91722a0466486d70d9e07540ee837306ea27bc625824d03664f3c5558d0704d609246b48a5b13fa09f46ae84d90a822ddc2728b7890ff0dcc5498aa91a2a22e45408cc9043e0a8c1778d2705ca322c1268d6f00761ef43ec874310fe087c105837515292aa6613837305822a4c10dc37306e24f8c6a883851502332410f8c21006e1ef4083820b06ea086c3a18a958e1208bc54748b99502332410f820b06e20dcc1ba8aa9152a322c126803b0f7a27bc59188b9045e2ca4160821b0e861c2408281071a2a4f8c6a84b2995022a5412689ef191633241b88c5516512a565548371152a2aae10f837113de312c61081b31a2a0d8417782e51a4d27be5408cc9015a09bc4f793d51ad12aa61b9837115852a066678d15043e2aac69382ef15520dc41b98ac31526092468393d5150235a2555c2e306ea0a448fe8225241d2aa65c58aa919863452554c37106ea2aac5548b8b06ea0a7c1718aa695530dcc1ba8aa89717087c1b983751a4e333c68a82ef15512d5e172824c95030dc491c93cf1a860f7c6254a238b0e166a4fecc4b18be09324d1c82507ca0f8478749a1821a4cf2224c4491f2e444c229916488933e3c22f8449221925660fb81fb12b124f62c382ef0b3a1f943b48765046a00241524821841a023c3844813802e32aa406cd611bea11a42288cad1bf637223e0c047101918ce3768325100e1e0c31987808f731ee47a484511e851ee6234845321291ece2b98cbb262a30623d8ccf123e654723d7c4df269a4cd441047ab89d2208225ec6bd0d7610b423884bd0f8a1ee23ccc1f3179d061e28493bc8307061c0c1453d840a14f23cbc79706520c7c4fe479794160c845c746a38d464c1c63e4793900a52fa346c789140104961918124873f0ecc25d41038bf60e7c208400398f2000c081868c8f231b2c36491fe8307060c014469184021c4a346cde308ba3592248c40b081a1b640f084908a331a2426d44c588161034369934e8867062497d44298dfe141ca9390ae8207040c0018c791aca0f8422883e5079a11a4219438f8d1a1a442b441e58be64692081c103000637ac0f28c7886df035c20841e588c63592081c00318f2040c260838e82070794081800318f2148428e85190a3e146c5f38bf10a7212c45fa8a230c6218dc5fb8b8b254e2a04093842917e610944d080d706de10441d68b01181a395465844298206147c28e852117ce13741dc8003098a180c2f987911aca33b41f2879283cb040c28e851f08522f32081c7990852040c3cb81e50f4f029c1e4479788520e242628c790a42147428c851b03a2074c0ea8539127a2fa43d387a9082211ec3cb839f08d2114465081ad0a26489425d47a98db2101424847a78852148428e851b0a722fa40e98475082217cc5fe850f0a22109410089a283cb10a408183c30f4e11d43d481e50dc210423d4c7a708f2040c28c81e901464f923d3c0031b9a114463c442998f2000c3cc84c108511e6e00980250269168e16e822a8207000c2d981030b451e660018d648b47000c6fc442988a237321c7cdcd08a23592081c3e31ac9000e63c800307c6040c1c7842907a20fac6a28c4d013e18b42d18d528f23147428f851b17e2336c5f9462d88ea13049f2855f0871168e1f181b908aa1eca21bc27f1f5d10a600183e31abe0f9c001438f80060f8c1c783e71abd0e3e00183e31a7e000c30483d118f20f8c2b785210a360e042c2838f0f221c2c3c787ab0fca10a42cb83eb01c6)) (q (ReplayFast.packedGroup 6 0x4ba41ef80ef03ea217a078c6830a3a35bc4a3836b116212241c3838909c2108429687d701e224743f040f18c7e190446e87151bb9002e1b588b109120e1c1c4838b127e237c6cb883d09e6146c210852d01962f342f581fd26561f3c3ea929f24221f7c39183df07e209ec34080f121c6002c8774bf39122251c2448bf3038224fc4a0883d09e6105429681ff26ba1f5494f872321c1365e1c3838b0c7e19046cb4bd191223afc649894709122fcc0e0893f128207fc5e888c8838343c42708415038143c61b588b11bca53125f9c6c30bd225144a081ff082a05dc5f94c93916224a4495892721ee108426f8fc52a72224226dc3890716136c64984d2a1c30f7c9964f719f0e11447af4f5b870e3dc42288f5a9edb0e1c1c4838b1eea3df41fd8f6ca19f11a477381b51ee9432e09a8f86a16b114477e509f8b964c2a841c5c12615189e1c4838b0c4d41868b4911908a245e26d7c41b1b5d416e41b841d084e244c700891a90c70e1c1c48862a03320a475f8854909b15942aa85610aba0e1c1c5863f0c82215c435884c9fdf1bac93391f329b937961c3838b0c7e19046f2484f87120e2c4274e278aaa15841c485df1c4d3f161c3838b11e621ac4914ddd870e0e2c6ee4f998c820bd4153866491bb0e1c1c588d710d62372436c387071618fc320886c9b2f24cc43588f6930b26143e84ca5870e0e2420d9047122524d6652845d088a433a48ec5e30815218e06b8412892b17a42f589291ade2382244c489092a1224431849910a5218e24b886309263e82244c9350926365c2448f991e9e2464253891c9f330e1c1d7885292730a3c41f49359f3224d424985650aaa15842ae8857094a24e448a8fa19fd6374a7ccc5650aaa15842ae8f9890c712644314495892a126442f4f998946215a245c423235d122624984890d920e1c1c5945f09153e3e7ea905b04d23b2a681c0b11a053dfe0ef86e290230c547b288109bff3cfc00e8015070e37fa7b2c64b0619175e70085d69bdf00546f74f0d87123c3488a4f55a1060b2c86b48c18046009c00e801511823d3e1c383ae9e871bac7e24f3faa662262786cf0d07b244f2792c389071643c422891348b131624a954ee387163e2488a8ed39f32114c8b3494b89ba13f4271894a9d7f0e1c1c490468a330e241c585189cab124c7d04e27a97a1f22700c3870712357a6fcc41b253d37d62838cfe9bdf008c0604deb85fe090a6f3c5db0f91213e42d8433109d379647c886b12692dce1c48b729bc7172c9db4ddd906a21ac41d4dd3a4ae54ca6e6c4f709be252e4158d651079251e6e689470dea252a6e6c6ef0de225126e4c3891262250c9d1894890db21b4435887299ff0e241c58cfe9b5f17a4a9e4da7a69602fa6cdc4af1b2f19242444d938aaa15842ef86169b0314246b24d758c9212b42444d6f8bfe0e1c1c480e1082535ae22a8f649ad3458c888845122e935960bf93549ac313fc27389429abf17cc2054d5d81c246a26acc2a904f9354e2578d829aa35054a094d45a032451a6a1c6e3099630f269fc6b10d561b8a694cf552152114c8654d27a896291268dc2a90679345e2c7865527dd345635683bc8f3305cc27d80b70f31344687e915508d23dfa684d1051a0f3e1c229914c99e3163c32493ee99df130c34b4ce38be6292a66dc4f3114d1cfe79f873e99a308148c44ccf86460c6456245af8b5e16c43714c05980a3c941f48ed299970c9c55a4cc9937e2a7c54b8a3b15462a94253944a841b46ac1064cc387c60f447ec4cb1964219745914caf823a46fa656c3d7216932ae38192548aeb55d42ba8fe50ada3f8a06cc37501b2029c0f443398c92195419c4ca5a146111c8564ca19ed611647b24c9f8b1e19241d54c9587d63a72590cb211e262c8464a8ef8991b0f8c6464c9596420f8c76b4c8d87a243d25d8c4191761322e20c8b0298f3035c06883c6854f18741534c73a1820f947634c6f9d0e0f947e64c0587c23012634c7011b0648341d54c579fd601fa62ac5f32a292f9e06b81e495031c0c256939e916f1874163893c8f1f1954a45473f95023f9a349c39506dd15368708be71d9510c63498356841b22dc944400b80ae16141c2802d0ada083404785a70a9a1cfc3c7800b08624f32626c3f107d642224bcd46312f1312e2dd84c70791310605485bf04c530f6801843e866b0cd43a54c2d8e160e42614c4c1087d309e16092f0903713c440d4c218416379c6108de506e2118c6ee86b708d2099c6524c238d320d8a610c3e31b5d306e293931e8f8f188c15f47a5816e340a0e0c3bb0d0605dc98084bf0f8e07043d28400981b0a149044c0b890e0eaa604c349057d2ff6102809f081e1b2c37085fb28d64e7a5fbc395076128be5ce8a349443010ca5640f384fe327c1df40ed81da07040794a1f944228bc20b8a1e944310545104bf58dda05d42788d0297e713841dd84be8a67193c1888313055a0cf225fc533266a12fa5f8c6e928a92fa605b85cf04ed2f9e136905a979f097c0509508979b17ac37a8cf1084e389a5c7c4c308712e2e7ab845321552de67368f4e8c73511c31c83270c622b02591cb231e2e3b6c1f18efc96ef550c0fb87290f0628025b9c8b90f912dc61f483e71db12ca60859490964f2c9c93b8fee964f0f4c1f28fd896472c8c1f283f122c12c8e89083eb2209) (q (ReplayFast.packedGroup 6 0x124600581c10246380426d84910a1a183c2f683bb10ea14b4464460f8a1a52f22f6c1c11c02143443888c70a5b02dc1cf44db920a0eec480449183824ecc1bd8027004600549a580bf0d3e0d6c09d849108a235aa1bdc00b09ba139c28083db19fe24141ae88748247048c26e868119fe0f6a091c00b07120e2c0918433120e0dec1c583890866002c8c6886f03e614640b688b10de2122429687d10e620e2c1c4843310de22ec05b819686f722c4005838b0712048c21989070de2122426d890b0cf218c41bd91048923446c1ec8f10824707040058e01024621541dd884e824722c40e08e0109161bc4244852d0fa620140918491077651347e2449191620e1c1c588f710d624cc3078890891724fc1dd8928824722c419086410382180c0058489070e0e2c378852d287a50743e981230ee220147cc946f0cca1d9c2b7845508d21c344f690e68383002c4588389071607044848433128217b44a3894509162ce42738489070e0e241c58491125610541dd90ed0a5a49bc1c3838b10d623ec320848910c2050419094a30cc9122e45881c1001624241c5848b0d8a443c45881c10016242424586270d8b18c41ae894c8c4f0e241c59139079a45322f6c48b07160e2400581c1121210cc45885ed16724a9c4a688b90c6245bc8a683e3221d17b60e085ed0c4e24aa2f6c1c107160e2400589090866250424483bb0d8a2ce42f68f2522791b1624581c107160e2400589090866250427388b1226e43bc2869129129a22e41f186312289122e0118015018a07041c583890016242421989410d8a24ac1dd848b128a21e438a80b7118217b459c90ef07ca44a238ac1c107160e24005890908662504362892b07760e1c7738ecd08a2468a362c1c107160e24005890908663afc43c8023002a0e241c580bf108202cc3138b391da23b9c1e68ef28c4f0e1c1c4838b092117b6255891a891707041c5838900162424219894110f205d427388b10912008c00a852b0de249b428887cf0f4217b4471931d12563afc05f88410d3e02cc76a8453091517b61c58389086625046b793a3125507060e085550ac20e246f345d787b244121cfc38b07bd07060118015018a07042eb8def01f63cfc1c3850d073d175e45883891172175c31885c9228a44841e691608baf07040058023002a0e1c1c4838b121610cc28a894316e606d42eb8931208e03022ebc38907160eec20b91331ee6115489441c19162070445c83db0bae189c2e688d287b7140427f85ed10f507062aa85610bb607041c483db0d1b0d74a5e41c199fe002c48284e703821a341c4838b226e44241eb91688d1b002c67f890509ce10b4481868d0b9a22ea346c3890d1a44fa34fc389071644dc88483d91dfd1a361c3838907160eec24889008d0313cc273893e8c4f0e2c83045d78c6254622aed1171dae0f7487a449582ea13bc3d2437b89f20f341eb89852951002e2ae88b109fe0dec00588910d02379437384890d0252ac47c8815063e1e4a005c8b1001615741bd8e271b02125427f86310dce19fc1c38389071618fc3208d9711ea05dc2eb90eb09223f1224ac4ff0dce1224a558815100a2144a5f437b8aba13fc4588631004e00541c5862706f6359409a903686f71a343138387071621ac2ae84ff116218c4373867f06f6002c1b584890046005434f8d8110e6147c36287df092a031478644958bc614dc24a8d9310f11a7e1c3838b10d6157445886310016145c25a84891e1a06d4771468d8c4e1574458863106f621b46c0868d1bc9175e1c485d7259e1f0c407913307c61a7a2ebc5550ac20eec1eb83cd1f8a175c8b046278aba13fc45886310aaa002c2b083890c4e450488d83d70bbe45e2313c387071621ac2ae88b10016145431381b916e5189e700862711491b1631886e7298d189e27f86310dce1b1449193010f86189a362c4ff0cfe0e241c5842d0f56443c89c87c307ae203c34f4345837a0d12346d35310991a0633f81ff103d189e40794aa8c1f07fc37883291b3117b626e8d651ac1157600588b486f70634005833f06c909ee255893a801709ec0058df51162122445486f10f32220213dc00b07164634434416583ee5472078c389071643cc89b84531eed002e078800b0dfe0e1c1c492a704f6150495681d3081a0594438882b09ce0eec20c912c82cb224427788b1091215942aa85610aba0dec0b288570c4e21520b2c6f30652059213dc27b0015146e34687ca86f722440f888b10de605dc1c3838b10d623f41bd87870e6e1df40ca9301024e215213dd2a7071252f413d4495870e0e242f185e9081621c21efcecf216a3bca13dc6b70f9103c60058023002a0e2495380f1018a1f22078c0f1038315542b085da81e3002c45888c907124a9c43a8173297a14043e486b711224ecc3798d031079002e458800b01e224fc378848909e6070441e842303fa14d43ed88910f12499a0e0c38727fe249c4488415256903c600581c11122137c244925d0f9e1f0c9808e011162122487b80f08383002c44888b10de6139c7008929260207043e585ed0f1223849338938828b10b40a240f19f8a0c7c94e400b97a222c41c3838907162fcc649800b128a250487b8491126d002e5f98c931ade251c1b588b10016147434180f11bca238424a883f0d8a1f8c27380cb084a1c8c3fa87c50c1e) (ReplayFast.packedGroup 6 0x5406780230016226425888eb09b6100c198889111f207dc9ca8144827707dc9ca89f2804f37fc005802710be12c44294027819e009c80c841b0a1a2242013c0e303fa009c4484081819e08ac2864027819e008c244929d0f620ffa00ecfcf21aa09ac82a4015802a020442f848900460074a148890802b00741608027002a04e41c54081801602042588fa08103005401382c1027200741c58852803b002c00e801502763cfc0b48cd11ba602020b4c16902763d3a0b4c0cf0456246209dc0cf001604ec0b484b1084a20da0b4c2970276033c301838702d224a46b78294852f04ec067822b084e0f6c1ff8296870f033c414842710bd04ee06784130276106c0b4885e8277104c1c38389208e244c49483db052e137426f813b124d05a61608027002a04e409581691eda0fec7ad4413870e0e2482382c10016009c00a8d750962245442989130272134c0958413122d0e2e095838b1ee23df2269c4b30582033c3018027002a37d409c8853124222e409585c9293d0a5e067841b084e406414b84c592463afc41d4297819e1bd4011848903f2050c09591928457329482d413b87160e2426986c726aa073c2a08cff1aca0e1c26284330582033c0138015027608ac14b841b10e24704498429785820054013813b1292470443b422b8aca0b042aa8015004e04ec15e822b187505a61c4838b1eea3d742288f7a828b008c2449328819f22640b484db115a222c14b836d0046002c244838727fe0a3c44e88850a42033c44c83db1fd6228442388a90286190c9c781f90e4e1ca43db87110fa605140b69481114a146445a450d80461224a1444db80de52cc44c449180de52ca237c4f3104d10b6380866c882710b47b641699132002c201889106620e1c1c5886b004612247a784b102d2217ca6d929d10ca137426f8cff10b505a61c383b303ee008c244806f08261e0c394816702d2050c09588e88827008c1bb440388060a5c44c440380460e2444c94b301f621fa1ffc4dd1b990deeaa88e4e852f0e1c92b83b281e302d40774023908e002c01180f1052e0ffc79f838707160dec43584b287ff007400a8085052f008c18a800b1fd6224414b88a90c960e7c9bd88b48047495c01143db9b36002a011c0231e7d0e7e37d866e8047226400584b1095e008c2448891111a228445490330f5e21a44528d6509ba497a1bdc891052f0c7444542899c0e352a13dc7750e89032e38082968047224418e888b11220c8c44380cb0046224400583151ab204fc1ad838b06d20e242198489114a20bc45a86ed04f622a49ab835910d109ee00580f19fd62262065c00b11220c8c07180cb110e0d6c92b88b51e7e03c445484b1113103c62448fee81972244191833f019603c444340cb9ade2272011c891064607dc18e80231ade032c066889c8197224418e888b11220c740fb8323004635bc065835b113a22d441786ed051e0e1c1c5886b11420e2421988a506b622d445688990bd219f40e481c7001612247f588a909c6106c25f842d07fe100c23740cb91220c8c443402387120c541c3827b00460a241ad88d51066033c82388e68047032400580230ac20e1c1c480cb019a235446d8d590552104a144c27b062a0a2413d80c9062a002c0118561070e0e241bd83db106220cc6ac82a9073e104e0ec84130da64b821edc00b1d7e0e7c4708feb11b10e7e37681c707160e2421980cf124e3f14274842d0a3649e2144c00b004623944768843019e3564154893103b20a247b2437b86f60e7a144c8630da60a241ab439f8912252c92f437b838e0e2c1c4843309120dec46f88dd09c649743e787c325450dee067838b071210cc2448ebf124e138c92f427b870e0e2446b80cb019e20d482388f2838b192c18841c18e221cbc0c841238dd614c2078d283111a0aa440840bf885a11c40e292788017002c4588027002a0e1c1c4838b0382048c70080f106f602fc2198d811216240431890eb079a189c22981351ef502fe0e0812301e20f6c1bd80bf0e0a22c41c4838b0a2a49541cf827b07ca136c89c84911de1136e1c4838b08a2433a13dc389071643bc87c8631128610b413d8920873f03c40e081230aaa38044588561079a0f4426d86310bbe448205fc023002a0e244fd839f27664d2c1e680bf1da90dee07883db0382048c700800b11620e241c5850d0866143c6e4839f0c620f3488d40f18382048c700800b07120e2c078837b0a1a10cc1ae85108a1b241c20a890089170f94296437b82460e241c5837b09160f942868ee70a5b1144778450d8c1e03c2245c38906f60e2c87792a7004e005487c8455026a3d721bdc123254e03c4013801507160f341e9860f1da23b6c22a81351ced03c61bd81230382008c00a838913f603c495393b3017e3bac1e68ed481e3048c1c489fb06f60704700800b0916105448080f1079a1a3476a40f18382048c700848b082a002c480837b004e0054078448b8382380467f837b0016009c00a8907091603c6078835d0269124622981b51ef50e7e1c4838b21e644dc22891408247048c1c4913307120e2c87684512251048e00588b1004e00541c4838b02460e7c2198df51b02242c3189105229a114c865439f8246070470088b10922136c318839f0046005428693b31b4d14361c58515036a34221cfc5d7073d136e4a183bb1261)))) (q (q (ReplayFast.packedGroup 6 0x28cc7018d4f19ae00fc366cc5327ed149e36d81d703be149c6128d4719a615f45198e0310e2418c36691de8db7149429492188a4f28cc0eb8527079a3332293c3cd0ae6380c0ef8c1d0a4e418c366c7450e1a10942cd452783ae077c60e8ccd10e2477a1d8c5270d9a356c6d88c2b03ae337c0ef857d07620e3467c956101d21b6c63346df8e8a1c344f646cd83ae337c61586cd14651b6e2928529079a3612366c1df0a4614a4701887120c615cc8ef874501c61c342cd860310f1149e2938886888f492c2238d73197e11146fd8dda888f492c22e84472442323a293c6cd0db619b20f3c03127ed078e0188c5c83af075c291852703c6300425a8a25194e21dc6f48c2b005e28cc2b78d3b248235fc22a8dfd1b89078e0eb86cd0db619ba0ebcbfb1bda1b7c0f386cd03ae185c080829a83bf078c16092db03c6077c16086df03ce1b340eb861705360894a27810083c70b041ea880d252a078c4398c4905aa498a439c87319d6115463f467196d2303a03ac03100aa01d20f1c42b1bf621ca0efc6db0d9a19bc338852703ce078c29181d703be289425a8d30910b003490446718ce21a7416282d31802149c2928d251bee498a338c3150db61b34337924f062a1b6c36688850ce2221e2918527144922166f482d119bd220e16f91d891030bbc594487b93920c8c570487783ce078c0eb81df10ed21d65978b3109c62cca439c5250a4e21cc6fb8875194521e64cd8db090ef34c46158159194d04e6007801f02711b560fb86d490eb376c16a8cdc90e721cc65f8c7f0596321a439ccc51a4a0b24675486d8abe154c2ed43d590da21cc1e783d51a9d21b66dc886c90e7351c1f08d9090e3015402b8c428c5718ac2b4486f801a31c2436c5250a5248644368d6d07e6313a436c3ed07de31d2434d0830c2d20661b885230dfe1a2c2c548158a0e4ab205fc8190efa20543dd80be90cb105c46146198c2a1862431c52b270d218643084a109462752430c9d1094a2c52044c1af0111217e3a1955490b7108c262485785aa3cf236ac1430da9215624f92fe90a701a49b541ef89e207ba428c6f525911c860bc81ba877703340fd80b5260a0eec35fc0ef0d7e4c84390484fa4be2b92426c5e929bd211e06f80289087138c57a48418dda173ca3b483f9f5e46aca41409b8136540a2d0c6e90b924d8a2cfc12b064612640a1947f06ed15162d085450b3d20f60178ce48b17162c988400b801628821c7c00b071d060e00581829077002c90a4179801605e241cc00b285920de0059298906b002c97e48338016260a418c00b266120be00593b8905b002c95f482b80164e62414c00b23dd207e0058b869023002c9a347e180164a323ebc00b24e11f3e0059224818f002c06347cb8016463a0a4c00b029100a600580288ad3002c2b447c582861ede24f87aa8f631b249cf471b820a187438d47afa03a09a475147ab83ee3a423d2ce1f1f491e863c7833a8f3319242578d7a8f2707747bf445983e63d0a040c45901010e4e2b98392856306041584791866235623bac58f18151dc63128b8e8e4f046460445798afa15e238ac5731a811c460ff89588547148c151422f828e08ba37cc64525e91bc637c8bc08d8b02749b240038006326a354c0031a991a9e0018db48d3f000c62d468d800636ea340c0031b1d19f60018daa8ccb000c6e04643801609e4064928686370c6c47746278bea4792307d56306dd04960fb81248bdb16e48e645d781ae46922b2c217042605040a188890f1e227a237c42308dd15862a081d106250d1633f86ed276e0d149854555819209e4148452d89464a72290c1f12615146e13c91c889a71e3c25a441d9e520b147e340c99106032429084d30a36107441644d389a60a3c44d841b1155148606488830a4220b414780d50f7a21f444788ab0bc607fca6f4521911e220c064851b019a1be4982887c8a37134c44d40c98192229a28cd43506c1137e376926682e303340b844c589ea4ad2200c1ff1bf10bc6069836084571e3c25b40f1842e08540e781d306ae1b4c3de40c99106134c10982150456137c2fa828d0192076c416856300420f1c28c80f122fe084410a82f1117a02d477283bb121e42bc26242f18ac600841e381fb10fa02d499180ef11661c8439190af0f421e1445183bb24ce1afc20040f1842e084c10a8839118a24340fd80b501e20da499187210e4624bc3bc8785215e50d449288ff0a3a05dc34192670e760d0c379837705e224b418a8f6511e1146644d841910591436381854089bf08ac26985630aae176c8bf802109b70f1c3e4422b8ac6134c01083c70aae0a3c06a87bd0bb61b4c26d92a925b24a9c2b18021078e22ac44d88a3045644c226dc5630aae379a269c0e10bfe1ef2262c9ef1e2912460ff92ae891319fc985444388f60ea2209c6e90b961a82201c6e91bc50ffe2fc828c87b710b4339864b06650e2e35486bb0d4d0ac61588356871317fca89438788ea361a14bc27f05250a565ef8a7709e22f5211dc5870ae61672115c8ab0b9222ca0b4c6d90d9619b20a2c6470b29033e7c48acf1caa3b4a040c45d088e4422013c45908ae110c88740238f22483200ac94f06ed002e00584910029002e0058081112100564488027001607e406780230912143411d80810f62106c3c183db23d61312005c0271bfe) (ReplayFast.packedGroup 6 0xae42af931899a70d9c66983649a6302941324d278402068c05d88731215349618985330da21f8463a4d0995b619fc58b4d0399d60d9a67fc30d101519de1b8835b0ced33e622d8f9c8137011c04d4cf782b23e12675c2a906c932be16b82e5023d2e1e65791c68a530dc42928529170d33963478356927f24fc4504cdfa6e225049ea80d103d13376850865f2209335e41c866c8c9b018437e864d0a49334e16b8356907702e44f7883a999b0f3477545eda7aa17b449b4cc5a51e19bc3258244997f02e441d4c878b7a321a65bc6952891329e3ba847f075d329644680c4994706040f4811506ad17b69b885ed128b005c4a24c9d9282529c6438c9b83d2324e1808524991f075c1d5464d8b160ea432687e0990f0d3c1304c7f9116491263ac35706c925664b08d15074d19de1b3836112b2174c3278676890f121c20381e898e347c42a794d298cf075c1d44c5d840206ea62dc6d106960c4a517c6af145d314e2fa827901920dd4627c5d30dfa31262ea86ad1887193c2924c3f8da20d2c1874c3d866219ba61cc06304850bc6178836498673f547df82cd1e3530ae05d890a982330441d94c2586220c4c16b833c983b2b8457e8d2715ed2526112943b23e20d644a44c1b95c250a457b494b9fa6252c7ab4c11876e12bca8a4c0f8df621da48cd199044e003448c496992d22542605c5f504f203241ba8701107214924b4c31d12d1302618e8ad09803124ca584bf38dc6090a5efc5250dc6193c1214bd585fe14925e8c20706760bf40f44bcf8c6225ca5e6ce45215251148104997a59a265a5e0c46511812e764608469206d2e3e368866c970f1a3c2b44651983619442b441ef8dce07ba5b9c4bb28fa12ca5b7ca25218d2da664188ab019d2d6e2fa827901920dd42ea869c92af07e44ab42b5856a0d5c34a843896730dd42c5921e9667458432f915c922b2454710815d1cdd2cbe25986fb28f92b3e08f814914492a564608e1b02b22de2546c45308d23c12544c88b14ef218c9224a339cee3a142288e7c945f1ad42924a219d86197476349ff836214e410349f38b9e4e0a4d0c9a113e327c42328467215927c6853846921b926868d98f4b1337118c7a94985951a13d4544498388d2119c888445b88be118422d911a92c3162c1d3495986c20d9c35988e52869193e329864f0ad1253e0cf88a4929b11ec94445bb8b7614924a5c2c9210925262a89318928f195c2924945803e0542005c00b11e1059e252812b02cd250e23f852492830d3405292d2927f0d340f4493b83b60784321957f243d24e635686b30a4924de334866b0a4924ce47981e8926311ec32b492f81a6532a243c069090d24b6019857128e524ae41c866e925302dc05a8960924f521476048b78cbe15bc45b49258b5e22a42ef4923876611f41db4921a36e1f2248ec6d1073d246e325866e9233153c12149178b2237aa48ac16102b23e5a489c1591c35243e116821f0c460c142d78568921b0ca45dd490b848605e43e581e892131b44363866e920f11fc1848150920b19dc8f4850e920723bc791490182a207a247fc393262a151234ec8390d3923f602a858713e123ee44680c091f305e40f448f781fa03d40f448f586ce516c17548f3822a0542478d3e305d523be16782d3200123b65ce89ff145d23ae38284b891d315ec6e548e78b6a524a472c6230575238e47188e51dc209a483248e584d609bc75444cf899e1e4a471ce8b1fda09b47d948e19f763a4c136900e91bf13f42718a7491bb06140c08028890f121c99f48dba14205747af48d990e653fa46bc82d02012356100887091a7190c14648c984fe3102440c2c71101231e033806303d123162b7919491870b34a0248c19182230c7c884631ec1230e225844d1ed523067c58f9c917b038491748bb814a07a245cc8b516b617245af48b58b9a173c5f146758c9212bc33a485390a605840ad8f1a90a738a40ae8e1483af075c42948b183ae4d122c5c1d70b1518660eb861881b3075c06c45af83ae16ba456c1d71a8522ae0eb8c3c9153075c69f48a583ae2a52451c1d7269122860eb8bce8f8f075c3e3489d83ae268214fc1d7053d22660eb95409123075c999488d83ae53a2445c1d72005221e0eb932690f3075c7e0487783ae521a439c1d726a119de0eb86768c47075c311476d83ae1db2438c1d726f920a60eb882890c7075c9c2481183ae2042127c1d7049d20360eb92348f9f075c8e746e383ae492236dc1d716dd1a760eb87ce8a53075c8f6410d83ae0432087c1d7021d14960eb86e283d3075c0f44523a536128c712444783ae06748dc43d5a3564d021d8c1d710a60e9a0efc703095a32da0ebc1d716d2075c1d881df07aa30e47068c67249e1964519869d1c06543c61f43d583ae0f5440685230a4a35f462441d78762075c1f183e5088e31d41e686db1b49111e29485251b6e0ec40eb8469079a36a20ebc4471b620ec40eb88631b59075e927865903ae28cc7208d790762077c3f38cd708a61a72431cdfb1b8611a464e46cd90c630421d8c3b107aa36844064671808203ec293d22901810ec66a783b11a8e0f446b643b19a9e36e436d8d6d07d6313a0ebc1d70762333429381d7076230fc67b8b68876319c401883b103be28cc70186cc8ce3307443885270ce121c62348c328a4f0ec429381d703be)) (q (ReplayFast.packedGroup 6 0x37ac789405987023bec7ff915d208608242b98037292601644f690910fca1fac3b487090e9a162415087cc885f283c2178ee11b964492217ca0f051e0df430b85f10db210bc6e983150cde3772217c381141e0a3c1be86171d1a17bc9ff86030aea35d478a8a41043616145b586590b2e1f94385876907ca0f3474b8ea31d663bbc104805923c6123c9a183c3049613043ee842f1e052dae6ba8a0f148215d4147837d0c2e1b643018d911d1a034c19e8f1504362dec40582ed07ca2ffc7514a0f941e0df430b8d751aa22dac78a4d75851e37226a8d44f2a75336e6ba826b04de3ac2507c28f06fa185c2f88a0f289e1b646e48cdb23fa365c6c98d5104da378a6a8c3e51d49336e6ed91fc941f180c1478a0f1b863542507c28f06fa283c30b4b7d8926223c4538cdb24bd283e06991fd1b8a35421bed3ff051e180c36486fd0e021c145be80fb06fa380c50791249c0738347014c6b87f2477c7cf82c118d538360718df717f6038c70c85a51c19386688e8c891f3e11a48bd4df7876637dc11291f10a9e154470a8d5925d624b48554e15a2ba44741e69207228537de2ba8df7202638364968fe49bef015c6fb90df23be2bec703c32515c1380e7348a0f8766552a2d2c5731bed0df65be80fb0e0a1c0437e86cf0d924ffc14786030b4a0df41d98a0f17f647c42b5854f076608940718d591beb4bac11f90b1213a408c6f7c03311f9283e0248e5b17f6283c723437d87660df47f483e31fad36d61e88e2e9b370f4471e471ba0d609ac7fe45a58c060a3c9ff86c90d8e1b3c37e87010e0a2df407d819b17f6180c14786c90d9e1bf4380870516fa03ec9ff86c71bea066c1d98d9b0aea0df46f783d1112a0e046448dfd11ee068c6fd8da906ce0d94160833f1b6a161490c85a51fea3f0c38d8f209b6b3f8c7f890151b6a118c8064dfd83b2334c05c80bb1b6137be0718dfe86fb09ac1be4d9b97f631c66d083e31b3530060d988cf821a233a0cdcdf51bde31c41d988951802066cabe88f6833747c4024822503b237f40cd80b918eb0b7463a419b8292066c25c90c69bfb47c42a782251ab24baa600c3b301c637bc6ff8c0111ee37f4700c3e32a9d37f66fe92ea9803038c6ff83b31802553c4968fd098034bac0a78c0109720f8c7ef4dff9ffa24b47ed4a0f912a4bac6ff87cb029e027c60084b9141d31c61d98e01044a0b741748c7125d6391472884691c3138066d083e31c5537fe47b8dfd861e37ee0d1834906c937be1358dee9bf3091c1be4df7806251ca6fac2471bdf0ecc1be4aaf806223f21becaf1155e2b8457b837d15f937ae1e9914294c7298c7344de78ae64f84a394de585be31d26d3c2e51b4e37941348f1708c23a0a6f2d07f08c23cea6d3cf2908c2405a6c6cd8d1b4d375e46e836496fb0a3c9ff86c90dfa1c043018dc316fa36446f395371bca375c3e44de5876637949758ee89bd335344424de781c63f948098fed125a38ca6c8cd911e82153c6ee8dd3a89e40fa6c8cdc31fca3a5c1f28ffe96fb0a3c9ff86c90e02180c6e9953707661f246208b7d1b22379c6f48dd71d7937a61368dd720a136463e48c41076654dc0718de91bce375c6c88ec7125a3aea6f4cc41076654dc0718de71bd2375e6f88dd7001e15441e34de984da38dc82b802d0ada51ca6f3c31525d63796188830f05ba221611391990a9e22125bec28f0e021c146e987c918820ecca9b8d8509762df26e9c603051e1bf438086c91b86374c6a891fd1e82153c6ee8de3a89e0ba47658ebb08d239d26eed1fd062a376e6a7880a9ba70a3c364870107d6374a1becf3924260df26e9c7c918823c548fe8f41289e0b742a794d31016364a6e6c8e31b9331043e44dc39b8a370c6e48ee11b970f948744dc9a8ca55d459085850b361fac3a68221184e2c8a6e1c2191e2a370c8814dc5843237143e48c4107c6086a6e2c26f04323c547678dc39882480a6e0d511067936ee1f692b483ff07fc95e4db99cbe395a6dac09f09920f126d8c7cb067536b616b84d29b5703f447b81d70ee936a61b3836505ae32da6d3d4390f9630926d2cfcd04d6414a6d0ce3f04d638c26cdce3904d638aa6ccce2d04d638ea444c31d1111365e8558ebb04da413a6c9d0531d8209b48614d919c6e393c1368e0a9b1f105444d4b7d8ff62df460086551f5e30926c2c80b06762dea6c0c655096935fe4e389d124fe26aa531ce1307a6398a466c8cd14c535f67e68ec104de430a6bdcae10f5627226bccae125722bda6b0c7010cda1b746b04d759d2a09b47de4d7395ee272424e8af29adf3c04802826920e13586380866d1b0635826b6c655029e0c4416c878e9ad70b7465b4d65a0aa43541368ec29ac31b444434c9b8ff613645be426184c20dcc643834d1935228618081e886ab0dcc0a7865503d20d5429245bd96fa3004a41878e84c30dcc13088a10b7a324a6adc9c1138e0c944ea4ac19582275c1938b1c96f73a646ad826d16f5356e743826b1d49352e6a5834d076135665fd8d4f85ba534a6a6c2dd05c60c3a6a5c26104be1564a754bff93da1d3c2c440c78ba617540638c4297d71ab42d885de94531c0435685d5126e335a481cc0717d62ffc5de85cf145123be48188ef05a23e1a6a3cdd52385350e327830e9a830d94a8383669a7f441496b8f5e9a770294a1042b9868e) (q (ReplayFast.packedGroup 6 0x1854309808500c201749ff8cb505120dcc6c68533101a194c32a87e10bde16f6a9085bc8d9f272c5718b070f8a2bfa2dec5bd0972552c83e45ef8caa0dcca20834905be0d940bf952116d10a2607d833b101621fa131c8330052218c417405985121c0430b85f10da64834150826301fa03ec02c854d034617bca7f8c108bdf53fc4b0454d83ae30441d8437b836637941b34295852a237c27b8a7c85431b3c370861685130a8419e833b062a0a2413185a5051e01647d79511184a01a462a86170d8e1bf43828dfd144a223c45394db11650a8613180fb0b4a0a3c02c8faf0c06038c1508211044a47c4024854f0ad61534405837b0e1115367db8311106a01a404f8be707550dee1bd854d0bde0ba438d88fd07c600bc7a5471ba0423cb4234902c8a9b43041f190a886f739241f18e4485430a2413180fb0b4a0a3c02c8faf0c06038c38d837b10163edc188806918aa185c37e8705144a15343d284b520160a8482447a5a026412c02a857518d5153625a8e6e86f70dec7e9854d0f491c6e14780591f5e169438d880b1f6e0c4403485cf18aa185c37e8aef163a0ca44eb471b851238046d24709a056437c7278def215517be8508def2049153686f82a18ae62aba144c26301fa03d41478059279e0a24034893e85130a3c13193cf01f602741448c970ab203d49a080590756248c07e893e8513098c1478c97279e156407a809d268203f46a5805884c701641508701241a185c2f782a10e02185c906865904c6169414780591f5e180c071871b051219bc2a687088513290414485450fd21c7446680550f5e3eb2466d48900e600c474b471baa16005c384cc11272117be0308ce31aa65452150c2a10bde189e171833c8bdf0a8413185a5051e01647d7903f10160c4418695370b2f0b748fe42a184c6169414780591f5e0a8419d833d0b2e35d42f780611b4e31543fd8617075a23aa2f7d5371849165e150833d0b4a0a3c02c8faf2a210a862d2828f00b23ebc1508fb7062254dc0348c550c2e1c146ba8597075a3a9a2cbc4b919350a861478d85101631044668d7c84c7169402c82a104c61c0490686170be219bc33685970a9a0eaa2cbc4af074e15360068df084c7098ca9b82a10b4a0a3c02c8faf0b2e15322d2c6c91a55165e188831305b20cf22a6c33b10163ad2131c2a10422016407f80f700c23d04022854f0aa2153462a83ab0c2e2f9c367826303d216360c187a684c70164030854d18aa185c36482a11e82153c0228c81075a31a413180f701fe0a3c2c6944f1a9e47f22c6c1d900b2315430b86cf2762084419d880b128a23cc0a888a51aca1db4567454d85423d042a7805900c2011464083ad18d2098c8fe828f1f5e35b419d880b0a9a359422e8d9684c73d042a8854f23fa016403080f701fe0a3c7d78c4127b2098c5f38371014a50241d581e9075a35b46a984830676202c49a90c6885f15641d542a19aea0a8410d438186ca0d9c1bec2a906ad0a866ba83e31e2909267db880a83370c4468d831280b30a3c30180e306fa185c2f8805901f603d407e819b0492449c72e83811fda08948f883b30ad60a821c0c6e101c600c42b988fd2076084cab9800d002e019c6938ca48493016407d819b06fa185c14785ef27fe180c071838104922fec36c953b1bed0e0602c80fb03360df430b85ef27fe180c07182491c2a16947ff94251fc909269038db883370df430b828f00b203ec2f8860301c6092411291f1076615ac0cd838105431b6415043818db22fec6ac8e472a764baa0cdc603051e4ffc1be861700b203ec124822501a6517437086d30db22feca9d819b254a55f463a42a197f63564a9d8df484930df430b828f00b203f437082492ae60034a1388c684930df430b828f00b251741248a470ada03ec6cc80fd01ea1b8430180e305423ea447e802f18023c7a150c56d04d600c447e901a8493038c301805901f60df430b828f28ba0a849ff85f101ea17bc12495730b1a052c00b86e101fa231c1c0842f240e1694661442f81c616946ff438184261b846d08d2705e206249c983811b690a86301828f27fe0df430b805901f6092437080fd2ae6231c00b858d0296517407a85f10e360a8410986e1085e349c9c9818905e10a8613582a0870309ac6cd4249870215b4a2e80e30766165c2d2862711fa24b4a228af1005e3f6c7d8824907f63c7456a8fd9013e4e4c4418cb68c4f038c2d2892d1f4d165ea2e8c70885f0f447f84381a8ba1c6c150826b07c63f8a150c3e320bd01661be86170db20a3c30180e3085e54dc1c080590542449c7708e5d21d200b42b888fd0b2e40ea150c0e316420a8476c892d1c250a8615086270ae215bc8904627805a51ca150ce6907ca395a02cc42f07020df430b828f0c06038c02c91271dc239747f688e3005a15cca8588fd002e55cc81d4059885e0e046bb953706fa185c2f786e10da60a3c30180e300b21634ab9801710e6542c1448a411bce3a5c01682f106ae0aa415983670c4e15aca394059854201641448de71d2e3eb401688fd0ade405a02cc2a11882542c531808b1bce016474b83d31fe50a868ae8a4118820a821c0c42f06fa185c2f793ff051e180c1c045979bd216321c0c3811b9235dc36987c918f2544c080800f040246640698c74870337340718dc90512336c4968b4c8543) (ReplayFast.packedGroup 6 0x226e02c800b0e0250e4309887719e24ffc433ccb50bdb3ccc43f4025901a2402009c867015a016435685d50ba6002c38085ed0c26303c44f8d5300261b7444d866e8027149441c80130036009438d815111ed227e02c86ad0016184c6078867015a1adc9d985d50ba61c0444f866f1136186244fc6470c9220e400d83a91cb21c2244dcb570665219e02c86b727661ab42ea85d300161c042f68613241e14943248839111e219c72c88a700f2363c95c45ed80b2002c35685ed06be226c02c86b7276617542e9800b0e020ccc1ed8b7d125517b602c800b0d5a17b444dc3730c9618622f6c0590d6e4ecc2ea800b0d5a174c6058701113e354c30980ff10ce335c495833305ca17b4514820b049a226c686826919c1219e44788a710ce396493f489f80b2175400586ad0ba61adc3808bdd125620e419982e50c320a2610582890499226e2328d0e912b386c793955f1f3520ee27b84f514a520ce9ea837b04991fa683482691ff51f16279850114991e96006871b03ad1c269ff85bdaa9635e2010cb1d13ae2bbc58683291551002e00585bd06e60084102828f00b24ecc35b83bd0e7e1c24a4783b30f4a4dcc0dc94ff0a2a0eac5f38da90f891c26010805927661adc384473fa412003438d88c6804316f4005873f07660edc010828f1f5e1ee46d6833c8f7301641de89ef051e3ebc7db87b70f720eac06b8be70f8a080434880b9017615723e2c36706ca0aa465b830b19da54da3dcc373001a052c38d830b10e6340a3dbd23b26e2005c1d5402180b20084243437d86ce0d9461f837c8e7f01642de8895090e1cfa2f0c505149916f602c85e1188a0ef400586130c2a16f49d982050e12523c32b87af0372483c3d283b28f5f0d948f485148f4b08146bb8b01191d1c262e084dd13922b8457d8afd0c6247d22dec80b0676002c30180e30e12002c40585e106761cfc1db85bd096918e631c81d7114916f602c800b076e0ecc147892308f611d41ce8619190e1e942de80f501fa23dc41d835106c916f623585bc8f4b145c0db8b788e7f24445708afd15ee13e492f45e180b21adc9d985e1004322bc453888f00422114a78807910cd1786005833b1016180c07185e10e13087c60b8cc71a6a34e4018857b11f9178600580590d5a1adc9d9833b0c261bf42f085d50ba6202c30180e30c32194451284b50e111c6ea138d768e130ed472590d721a63f3c5c9856f006223f48134639813635da2f0c91113922b8457d8d7915ee552ca78807914890a261f783e51b65002e02c8615051e002c9dd92e30a9e2fac371403d807a39c2133d05f04d23b5a010c88f108a226c4579433114d002e005807d00f603dc07f80590c2a184c037828906e61784243855d004202a405381e9029e18e41d693ff1b6e1c2409ec373098e324c1b984c70a4a0c1c1ab8267027918e602c80a9077a01ec07d93b1075e0eac1e0850f144a301483a90091e0d178610b888f06aa1e3c4228565115e1edc44f455d86e6121c01487cb0dc207a21aac88f108a0ca4457402185120dcc005807d00f603dc07d80ff00b21854309828f0042121c33b85b5193a21fc00f805901f603dc005807b00fa008414484870cee16d469d828f190e1854986861301fe0d54679855317ce52941b98c9d2926178431c93b30aba1c6c4818b0727462c4238dc65f19ba27ec76d46398a2a06dc1ac873f157e526c6ad45e181f617bc0058be700f601641448021090e0ef430a828f01ee01f433b930d0c2603fc1aa83ab075e33cc2a983730b6a3274a498247003e170422085e10c721c269d984b48c73137428a81b706b22b041c587b9101e0b0c9088aa71e722ae22f0c63906b217822f7cb2716090a2600580590c260cec40585ef051216cc2ef8709196a1a4c9ff83ad27622dba384c0fb01fe002c03d853310160cec02c85ef051216cc2ef8f8f0b7a1c241d6845d218d1c2614480a701f603fc005807b0a66202c19d80590bde16cc2ef85530b7a03dc30a861327fe0ebc6db8c6f08d6131c384894503d2311c1348d048e13007ca478517036e1c2409e8371057d11ae23590bf07ca3b12384c94310451b860bc818106c919de0558179030a0d92299c28f190e14ca2f7c80b0676002c03e807b01ee03ec07f80590c261adc35693b30a6616f42f7869327fe0eb4512846b21a117be19d86150c2617bc326ccb510fd17be35b85d5003e00842f78db7014e4a0432687210cee23c41b0464d9a260d7c99e45ef8042007c05581dd02f206141b087c70bc3375417545bda09e3aec1348fca8a67016430a8613051e48ec9ea8cdf26e21494653894480170164a1c8bdd01f614cc00680430016121c1de85e1067a0b5c3c793ef27fe32d42de45e180b22f74299800d0086002c2438373164a03dc07f86150c263edc32685ef0c3230941a581d906ca1784a9087710976033a2f7c3730c460c1c2f781e88c9b0164a1c8bdd0a660034021800b090e0ef47db93ef27fe32d407d85bc890f0dcc30a86130ba63122005c059051e50e49b88b2501fe1854309833b0016121c9ff8cb50511121e02c83bd28122f9c2d983c90bbe154c09e82bf0e4e0dc424391e8827b0bac65b83628017202c19d805928722f7407d86130ba61adc356887f196a0f249ff80790c9a07741b8813d00160d82299c05928722f7459280fb01fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec172828f27620ebc7d7878f0f2a2c8c4f08e7f08d2444a02cc7010662354c15086170b02098c417894510462262009c00b10fa0a3c309801327a20d9c1b1820102fa01641db83b31f5e075c19e82010cd224dc199834b062607843dc953680b3004c1b1836704021854309800b10fa0a3c07d80f700f601f419e887106660be42ae826110ee32dc02c8676827b1eac4f240598c2a36dc5c783ad27fd004e147805907663ebc1db82d71bda0ef409e824d0f6e08f400680690e36082c00988d8841701a41478faf001621f490788730415093623d9510847b0ecc6f68613001621f414787b707562f9c11e80fd002652ec6768da902fe02ec6d88bf8847b0a3c7d7800b10fa35dca9b86910417349419d413d80b20edc249831500163fac54f8a9709e64a7202cc2e50c2a184c03e807b01ee03ec07f944f051e002c4f78059075a4ffc105833b06e6157413086770b6636dc2c68da9104604f462e420b85ca01f403d944f1fd612bc1058937047a2faa105c20b049a0f94466423d8662124c4f782e500de0c5449b85ef06a200940f48863027e135454b4059851e0ef49718c4513de0b5c17286150c2601f403d80f701f603fc1d7805906761574130878f003e19dc3f683c10882033a02cc9ef05ca01f403d80f701fe10b46a983310dba327c5f385b30b1a23c2005c059047a002c2bf82272486012c10882e305661adc243880b134108f602c800b1ba24a5ca9b828f0afe089c921800d0bda482411e85911a9917b602c800b252e15fc11382e31ba254dc15982dd0616202c2ef85b310fd0ace0058059248600346e892972a6e15fc11382e305660a3c30a8211125633140e285b30bd91c2687f89fb1da90ace00580591ba20edc94b920f0c2a15fc113861304220b8c15985d30d6e1ab436b93b30e121862159c00b00b215fc11382e31ba24a5ca9b828f07663ebc16e830b001601646e883b3076e4a5c9078615248600342bf83bd188a177c2d985af17ce327c49842af855e0acc1994833840a0402416c1d901561f2a3dcc0b9017618e23d2c3292aa51cfea5d83aa8e2713e42f047098ca212d236bc5d50ba6185449546978d2a529231cc3730f9600a40f48119062517be2d98cb50b1a25140f445bd898e1a5a299cb270bde3a22265c3cd1dd90ec63258c3c81a31bac93940779aee3172009c0ad03ba1b5c419400b80b201dc005870101a202b400983bd0762124c26580fd0a6619bc31c864b27fe2b1c79989c90b7a050495292ed148918e6337947d0dba1e941d4453381a2132c009800b07661ee41d884af00ee03d407e87010cde1b743d286390a65132e00583b10cd201dc009870100b2184c26593b3254a1eba265c05900ee03441d884cb00260ef40568c89049a002c334861917d60d4447b94430e25132e0058669076612bc0058701051e3ebc03b80ad00b2004c1de80e30c2603f4644824d0c321e945f583ab0ad62f9ca5d8ced189647a426583630582561470d43b1801619cc005805900260ef406883b700ee03f40568c89049a0ec49d88d831ac235cc38443b1a7fe1e946c183a881a303ec03bc077040208140e7889501a21cfc38983b08e7f4ffc0058701051e004c6fc8cd3171e1c4e249870881a3002c38080d128fa03441d88077040a2254259411793a22ba418e8aca81a3002c03b8013040201641478205039e22540688493062a3072068c701171e358491d8cd280ef01dc44a811700b2004c1de800b051e483ca9b81010e261cfc0e280d110cd0ec6339800a80ef002c03b86690926225402c81170c26004c1de89ef0e020a3c90795371aee0404389873f076224dc44d833305ca01344168caf113a12b4384489d892622743b893b2913b2254384489b987a316c1b14077a762225402c811700260ef4005953702021c4ca8680770a464ec4384489580b2045c0098c45077a002c071828f1fd60ecc6bb83b71f5e124c25787b7113608041b383650a2e22546bf890906ae0b7c21e8a94912b0d9c16085171b524b5421c88952af6386a44dcd77241e1c4c647411781ee03fc02c801311d6227408b93d511bd045e02c800b0e02004c4f7861301fe03dc44d88eb113a01f403d8feb022e0d9c1b183330e42192c48241179136002c6a980590e02004c07f80f711d6227418a8feb00de0cc448086d117d619b41a88493075a07a401293ff027e251408b8cb509aa240c4e38aef16562ba2481cae3082a2ba226ac7ab1206137462e84d513690f3e1f483cf07c23b32481c7ab253a2742480c89b00f603fc475800b0662354c02c801313de184c07b889d00fa24dc30c83af193e2f9c47880a711e71b8401448f183d2009408b80ce913b0b949e8889c91d7226c03e807b01ee03fc00587010f3223ac29948df91be082a299c00b0f3201640098c450e0219bc48486dd0c9614cc39382eb27d91c9e393893291d719bc36e864b129e238e0868134913703dc07f80590026002c380806f11361b4436b8beb0cde19b418a849306a207a409f8d7a91673b3c134905c86a30d441b2817f2465226e02c828f28724dc4009889b0c324f4410588b305ca237e12683e51a1609a466a48cd9b7e11a464c48b3801622be380866e9137002c38080590c2621dc147943926e22c9407b80ff0026311436e8649004a1c9c9f6889b05ca19a444fd245019d) (ReplayFast.packedGroup 6 0x175a499cd5b126624d619494d49267332c5764931981e0cca497c87717e524b636c85d7193d24ae21d80ce920f4bd42ee48f191e23102475c03f11d51b0e361930a920b0dcc6214903a6f22482480c3d91df120d641a8e9f07b240f247cc0d3115123cea898c4b0a4919de33b8aee91e34de48db48ef99d60baa01ec039007923ae01b803b1ced237e36886c70cd92366225916691ab272c564831d15c517662a985d8919b0044928484d81a624e2033c067120d0eee20c83ba9083105c42644e989da210205fc4e9017d21ee0fb887a913b11844c1489b8ba62d6a0b3c32702cd2256005892e8b4313b42d048158dfe205243ec2dd068e154c2a88bbf04c908b62ea85d3001615542b44079845a01e2245c3cd091521ee24b939a880317a4200482ba99220aa433d4b7070121568d58fae906b40c481783d31d3920be85b90a4900b31cc85447ed93c2444c78583e522a51b8e37183e319591b8e85c83cd2185115e22b87ec88b71b8c22d8ca08dc7444488a84671ec50f9e1f386e28fdb117467c47e191de4ed23dbcf4d08d243123cacd4304260c2a3bac519225a3bdc1ec90fe8a330f3c28c43ed889e2f0488743e787da0f841f390aa8e8f2ba458a832913a11c6e6378fca8e2721ec55b47098c5251a48fc46a38dce1a8a36ad4c910690fb686190a107da42fa1f4c46b0daa0fa475d46e3a1b6429c1f190be823304640f446e195a62b0c18f8ade8dab11ac85346779812275a333c117162e274457494d914991946997816a8abb13e42ae4635a06e2e7493d88c08bdf052423a806c8b3f218c455455d8dd649a4a5445198e1227ec66644a793b227a4a6a8b4e8937399c0ac8f80878b194429242bf85d60d6c15f431b814e0f12159c8c724110a3e05c80bb005109361a582d7112108f61b388d506c504c61b3836327da0be4438412f840203dc03d807d11f104a609781310051004e0a181f92526049c35e91c48017002c1268a91152e004c30180e3137e07dc19183770f061dfc908828f047a2a8c37984a7063604a4159428f80160a3c24d8a8e82531bcc19181f706ee1e0c40287bb0daa4e2ca0f866710aa04a431a9472894f002c24984a727622a7a26cc51906cd126e1168faf1a664ffc54d42b3953a3edc549424d856609342ae823d00260a3c0058aa3154a167c54f849b09ea55a224dc4930936136454e459fa7620814a47859e8abb002c43e86fd0ab9167e0058aa3152e124c2cf45ed952e2a8c2cfc9bf065217b2126c2b3047a202c12684930016167c102948f0bdb2a5c55189bf15522a722cfc24d0926002c54f956909f213ec552835f14750a260bc8dd684c30edc54c424da76208f4009824d0dfa034c1af86170d6e1ab413083b700162d0c5ae8b5913be53c452b42618dfa185c2ea85d3001621f42f686190ca203ec405826108d64292126d3b1047a004c12682890c2603ec50c424da76208f41268289876e002c4058b5f16862d745ac953529b5093607d823d0026286411e80130016185462283bd0bda167c12693b100162444144424d86ca03dc07f93b1001621f41d7807b00fa202c12681e9235a17bc29445ed99ea2a8a2cfcdd10c2a03dc07f93b1001621f440585ed0b3e14945f585efa75e431a2cfc59f0cad17b61ac9439164a1f1c175819f1021167e1d7807b00fa0e543ba88f88a9b010c65e452f8e8e088a216ca97137e0c74549423d847a3fac1594289953e2a5c55289bf15261c4c18e929c847b004c339800b09262a7c54b84f324bd087e9d4843d196d01e610f86e2802710b4249807900261bf418a800b10fa0a241b08333067a1a2c24386b909ba08f42569284847b004c37e842d001621f41448333090e01e41b0868b0d72137419e920d09260c5411e89df16862cb41058b54847b002c7f5823d253a2d1c4ee8a55168a050c20a852e8513004c37e800b10fa034c144854d06750a2617182e50026034c37e800b10fa185c35b82890b1b184c2e98a28885b004c37e800b10fa10b419e833b0abb034c2a6c4870c2d10b6005887d0a9a0ccc06986fd25ea1be430b86470fc101e6009835f067a1574009835f0666002c43e8487092653b403c8315234e47ec26e842d256e12bc11e455d80260d7c199854d8c964bd226ac1a311ed11062c58c66827b4a7409e89e502822cf2216d499287d004e00982b380162a6202cc1e9037604fc26e805885430ef430b42618016124c9d88794849b0614479423d969627945b28b31041707dc2cf4059847a04f45a586eb16a1004e02c833d00b20d9c1b1817d06e208040098701241a185c2f8820b0a9a0eca105c01300b20ccc1b191a706ce05f41b88201051e03ec07b81e905f237249f6405980260b8c16b80590416002c43e828f0b4a469c1db83b31f5e09347d7833b184a0784a9b814b1bfa325c04e855926820eaa105c00b10fa0a3c3808d53241a185c1508581076630444178017003201a421d950b1b5205fc4394059801621f400982e305ae03fc07b807b00fa016410583ad04c1098e053802884c30cec1b980f701f603fc005887d051e098497182fd0ab207a449f86e10b1a19dc0144261a7fe0b8c2c082d7001621f43c787c9096a4ecc3828617105e1304465423d827a2d2c5a289dd082a3cda09ed29d0279082e009800b10fa0b8c16b80ff01ee01ec03e80590676)) (q (ReplayFast.packedGroup 6 0x1b4c1b7463981520a5c31c426386ae0ac4131405992fe01f403d80ff01ee03ac18a89e9067601649ac84ab029e18d42b281e910c6098a02cc9e906760b944bf83d500fa01ec07f80f701f6002c075831500de0a4c13c9379019227848db89a503d204fc17e828d0d961b4c06988cb19a64b0c02c87251e292786005829304f2032419d807d00f603fc07b8493236e26940f482fd051a1b2c4f049e992fe03ac4f484af075d27ee32480d30df64e0429249e980160a4c9bc833100fa01ec07f80f704f203248db89a5114607a44a283c6936f034c51749a583060c6a3d5c4af26b115960378213042e223c422878f0aca39643d5499f9ffa3be4137915c932712944e6497f81f60f543e448a38ab249341ff434f869e0d8a1eac3d500f601f4005829304f203240bc80ff01ee03ec4bf88a31a5e17724bfc3d500160d7c2ee492ba20a0b2c84447bd9fee114480043d580fa03fc07b800b01d60a4c1ea82830f7a0ebc49b86ad069e0d923dec94103d209e4064833b1b62081c12c836487ab002c149807d00f603fc07b83af0f7a0cec19e82d707aa09e4064836505120d5c0f489078da60bf414647bd801619a43de884d0bb91ef6199836706c224e435695710f7916ee00585dc84bb0a44960829a825f002c14940eb8b7603ac1d68d37053603ac1d688df02d209741998c0f00c203dc03e93fb120e04bc17e897f0f95241e1d680eb11be05a412e8333181e0d9a3ded4cd0df30be41a481e884bb0eb407585bb1a6e0a6c075833117260eb446f81690b76160469b806101ee03fc03e8293051a1ef417282d70df20a240f4890709060524324839b04ba18aa483c3ad02d201842c0828d120e1be697a86f90c8e4964496490780c20eb403e81690f7a0a24483876d019d241e00f8945104624aa265c3e5099516ee07583ad00c216ec00589070525264624180ce92ff002c1498363047a09640a789630519241e00585dd120e1b6449689170c9616cc513923906b60cca2ddc061053603ac2aa858d24ca23341d68c451aa6227a294d4510b7503ae030833b01d60a4c14d80f701fe01f429483ad055614f49cf86c90d8e1b2c37f8279019225fc1b28cd303d209643e5498d8bfe54524bfca2f05111b9e08491aa8a5314a4075829b00fa03dc07d8293067a0cec1d6806105ae1b9c3c78963051a25fc1ad92390f9125fe14d80f705260a3419d833d05ae1e3c13c80c901fe03ec14481e90f9602a45128a5a92c72d04a8a472597761eac50f46e78a5203ac149827901920a6c03e80ff01ee03ec19d83ad00c20bf40f481830e4a0e543734725944a1fb2373c31b0f9114a60758293053603fc07b833d067617741eac0d3040f24e418082ff03d2250414640eb875a03ac2a182030e0a5284030800b24ca23342aa833d06760a442fa861705ae121c62282070f1e227a103c00b052217d430b833b0aaa121c48b87ae81d7002c14885f501d6018403f8041040e185c37e83d50a2e20921eac2070b4a0cf416b800b052217d4075806100fe0104409833b06b21b9c294831303c20f52217d1ab085d14a614282fd0a511b9e148814f0f1e0a14294c9ef1049081e00582910bea204c2aa833b075a185424383bd0dce081c1b2852913f6487c8f48189114114a619d800b0aaa121c1b28615067a0b5c14885f50caa1e3c30c8529050a0d445e846e78676002c2aa8487077a0cf416b82910bea03ac030807f008249944668813075a0d6496986e729c2487c8d5828d122e27a2373c35925a609e41ca814f0f1e32d414289ef0e4a1b9a4afc3ef1c091c967958d108dcf3bdc7fd8f81225a41a44db915a83df4d9414640eb933e0184005926506760c541d6854304061c1400588cd0aaa01bc14885f50c2e121c6228365113e1c142fa86170b82150c0f594a109ba080c00583950caa0a8c8f4867912be03ac0f7897708322d120f7c0b70dce10645db8baf03de2ed2373c98d1322264c373881a81d7005498587870e6e1c940758b63083225fa075c0b7032e071c0ba80eb1349257e4b1895f0832299a4b1d30b14b22a1c53f83bb12c528664a180ce941f46ac94449fb95560ef48d594e0933f002c148806100fe0104466833b075a283c4cf89fb144a1fb42fa800b0aaa121c1b28517077a311490f94e1248a0a348d593a90211283e00582910bea0184409833d133e27ec50781e106b20f56146923907aa10bc1324a0f867a0cec16b8c2506b24e942d2921f13fb4b4c93a49fb867619546e0499f80160a442fa806100fe010493288cd06760eb448b899f251228948d587ed13d3185445680ce933f0184005807f00820eb41ca91bf13d21fb4658899e93df06c40d381e893d3002c14885f5119a204c30a8cb50c3222ac26185188bef10341b785f7263527968b68c1a8f3706cc3cd49e1a73e2892293c0410a4d18e6325863891f3045c566841b11a923060d781a303d108361068fae82330dcc9af8115822a046231ad1bf075a21aa2f8c00b11f217721c7c38f0a4916562f8859487db18d4460846707d926d619e83330e0619b6325866c862f270c18b89c69343381c55b4145847205124c1c573262e46124b0cb8928522e02267c4cf0b3d253e2db83c88b773f6c4fe8e8e8b6f16dc2dd4943898210ea1eececf07ba43b249fd42f137d24068808901225d17ee6ce93ef0bf6) (ReplayFast.packedGroup 6 0xa6c07a828c8c5706cca7b45fb840204022ecc0471a8e04d407a80fd02190d4e1a9818a8b1b0274062454d922a4e5a299c8552511149e339886089b72884765410f81ea043a266c545262a418a099c3b702650c5e6678316891f0274246c2832a15120e82990c304d63f32235d0c505963f3222bc8310bad109e13c812e826719cc1ff8911218e392c86b82271f9e2a6409990d5084e002c85e8ab712da0b547aa80e91ea2220c7614427a18e089c7e790d718422adc16a8f551ea204444418ec304d241546b388e7068e1acc14188908267244454c90c7044e3f3c1378ec3084e04cc7a882d5156d109e00590bd21a6182457c43ff8ce6268457d43e98e020a6a1c7c11505790d3649f8a9085331734a05429387d211ac85042918b6e0f1c266840903d10936418840a840f2c54213897283df513c02c419ba6f20a6202cc059027b0dd4097c12f052104c622b845a820748e48d5405982620cf419d8059010e03fc07b80fb164a50e408180d3027a12a448887ed00b2021c19e80d30676002c14980ff01ee081a09ec4bb096e1bfc40a92a70caa053c29281e90d16062a081c13106760164043800b052603fc07b813d1a2e120c08181ef029e12340f4819b099e46ac38384cd0556145429e41ef80c202140218b2527de156c44f410380b204f403080850086120c098833b1a2e021c07b84b708fa11d4126819b02062f7404380f7097616041f689ef071d066e2418d17010e002c14980f728725024a418559033646f209ec1310676016404380fb049a04f49ac8a170fd904f602c8087001604c419d84b70caa04f414b8dc0827b0164043800b01f603dc07f813105264de409e824d067612dc0a7865503de16045ee834d050e08e41c78266869b23441ff41ef83d2485c3e4413d80b2021c098833b01f612ec48893590fda0cf419d808700160a4c07b8b2528722f740759245019e010c16d91cb0a9a36c41ac89fc826304c402c80870e063344256813d0666002c14980f728720d342418d8703de21da1a6c059010e04c41a68703255a04f4199864b00160a4c07d943926f223cc3e4434d826201640438703255a1adc126413180b22c9409e933d0666021c005829301f650e45ee834d0262123c2418c0f0d0a1a1c34582bd04ca48c42c0869c891f4de45b3864b181e28bc342868907b710fc1f64131869a0164592813d267a0ccc043800b052603fc07b80fb287204c424183db06ce08f49b2814f275a24dc50c85fa87b70ccc14682fd047904c6481823d120e04c21a6c13d0666192c02c808700160a4c07f80f7069a0f6c49c84839682292a1edc6fb0c964bd4259814f10d607a438484cf050e0c4a1eac68b181d0d3602c824d8b76021a09ec059010e03fc07b8b25066204f46688703095a19a49568025136e069c1b281890a2904f61988059010e002c14980f7287204f406986fb049a33c45c981ef0a49093609e8059010e034c126800b052603dc07d8b2512061bec1728331051a017c48b86db145e1a2445583ec827b093416b833100b2021c005829301fe03dc592943917ba0f541b2848f19e22e4c1ed91ab027a4d941a6825b004a07a42c08103090618aa1edc48f049a0f541b282e500b2021c07f80f701f650e46ce8a4b07b64d941a68937132207a2247c24d07aa0164043800b052603ec48183db9b52144c13343d586620164043800b052603dc1ac83db17264b9ca1c940927120f521edc059010e002c14980fb26f2240c1eac08701ee03eca1c88a309b509361988059010e002c14980f72872177406986fb06b61ab496986db051904f61468da9273903ae2af85d880b3016409e833d01d60f54380825c81d703ac09e833d06661eac02c83d507b612c419e83331b2a192c30c86130e02233440985550b1a09349b28363196e10ec1e7c50f07d904f602c80eb027a0f3c19d86350a66149c148937910261f2466c8267904a123c1334533879e0cec02c813d0caa233440983d50c26186414893650a66010462c88d28a6704f41e7833b0caa0f5430c863500b2233430a8613115622b426183dc8a170f3477843cf827a01646a9829a827b016409e829087870f0c211841513150f0e5d8898e84cf2dc488c83eb1da904f61ea813d234e16941518266827b0f5402c88cd1026184c148813d008231649b48643051a0d64a11413d80b20a4407583af0926016409e83d50c2a184c301833b058223344098555062a4de465a82670786121c622924507ba142c29988eb1e5e0f3c69f89010af2122a1e7c06f079e00843678419179e43aa1e1d25307864d2a2b2caad2ad5142e17f828505fa27bc3d7448b8b0e476a1eec5190eea257c1ee438f8a6e0e3c28a43ff903e0a321e7c3cd07ca2a3473c4267827a03ac25a83ae827b03ac1ff80590aaa0f54380813d0b1a097209ec3d50e020cc432c8059119a204c0758315052209741de8c4526f217d465a83af249a491449b849305ca0a4429382c1119a204c0379365051a190c015853304ce0f3c09e4267920254c441a413d9e5e54c409e8267091635ba09ec13d12ee108c5a543ff89620eba1eac05905350f0e02181ad034222c202cc0eb062a002c07b80ff00f601f41ea897f00b20cf41998feb0aca18e41499379134a07a417e82f9051a0ffc1e186d311960d8c1b0850b23f50f0e65b82630786))) (q (q (ReplayFast.packedGroup 6 0x111422588ba91cf222c92348d9a9ca507a040c50109fe294a013c027010122ee7ee8fe6916313fc2808a7c888b40445088fe0871337541e44027804e11142318388888b009c46c9114810335a4040911b088a45aa456c4e70a022a0a452d14922b6114487f413b959627445898ae9028204ea269c4d30675225e08d8d3c8897118c2259006807300e474748938da21b6436e83c48f4f16cc3d34867a6f22e4c41a4389889a441a06cc5b3144e03641c4485597260eba402cad722163e342288f668453004400f8cb304511d465198a8d19fa3b6a39fd0a108a242ea38dd33b25f1137e1b282df196d121e82e906720dd028605088ba84970444448413382661c1424384df049619bc3258f328c5f1924a3044df89620eda243c24b258a002c125905910aa1c2405a8933101608bc7db801d09261cfc2e08133090e4f14953934b087600840db862f138e273c0fd937e890f04cc1d9838d0016092c82c8709016a24cc405801d0e7e1c142aa84df0a82074418582a9090e0d9226fc22f1f6e124c2e084dd0d6e3114010851506ca49142198695055216cc433830b061a177c123813f0c7a15fc13a82eb0eba1d843af81210f761cdc3c2847302d6137c534470786920c2a317c9131465092e42a8603100a1cfc149887f114a15bc383871b00162a644b68893112e02d47058e9b288a161c13c859b18821f9475286b7049618bc57e471b8e7e201409983b709620a4c35b887f0b6622942ef8c270afe1c6c3a887cc914b431476583e521592156099800b018650649a5479d925225e239fc8b102651bae156864e8b5f0f948a584531f090fd623b88ac82671bac09983f5062d10be9228b7882670fd4217870100161554301896b0c2604cc09e86d7025e09e448a854d26f21c948d585af015215ac5e683e1120e4a543168b7887eb0fd4375c42f0e02246a1fac13d085e1c04452947d0016155439f896b0dae19dc08b895f10b6108c1fa8ae48a6b54ec30b43f5822e4ae4562800b12be07f437585350fa61eec97c838d022e13e44af81fd0dd614d43e8879d085a04bc42a83f507723572452c96b085e1c04301800b0aaa54eca3e86730dae04bc13c88e7122a0a4c2a689ff10fe1c949bc80e1128233cc91c81d70afe22940cc48e7818633041ac81b30f8e0bac4a488e692e327ac59f8b5090ab10b408b895f0dd602d442a496f95de50a458b485591aa21544af496b885e25a6a9d8dc692bf25a44b548f393e23d2c4cd8f58905b02c4237c9af14be26c41908a6e885f10bc25d846e8c670784416442f876e12d41248633085e0ecc1db800b0c0621fc14988050b661adc2ef856b0afe1c6c3a887070f9a0b0494a87e127ba1532383c7450e1a166c2c39021204a0f9474d45af99e6177c5f5828d0b5e11ec59c46338016030c0d18981085e50641d986150c26170439f85550c0604f4097929703ae09e438389070c661ab42e985d506ba162c98c83c50e4a0eaa319c8f309f218ca483d0a721b2393448390288e0f002c06181b319821854309835928460a3438387c705d518ce58a89d115d22c5c55d920b0c65245686090a1204a3924483c571288923ce4ba8b1715de108ca1447af920e1ebc4798a0c8f5f0c9c1918bbc885f10bc48a800b0f5e0eca217c42f1dd124562178ee90b4a24543e4495d8d160d824a8c2e9252924fe6b583668f5f0974097880b0d961eba48ad239068e33fa483cabf17060ca44fa48f3864a28c2217c8d10d921b2c09783b311e624cc4058fb70e0e0c34612828d055210ba479c00b28320f9a217d239029610bc98c48e78092234a468c00b04b9209654b92b9153d1dd65c590cc8e7f124c00e46e39eca0c5a2e4c88b08710c5e18b8ab28a9b25bc645897086fb1b8c8558b6d214109865c98239029e1cfc3e5418b8032062a00ec01d04c10cbe55085c915490076339801c84f70cbc13d8220803b0074237854d025e1dd41bd829b0e0a528492a91bb0d6e073c0e8837d101611bc00e812f06f62344412477588de1534097801d04fe0a041db883305361c14a50925523761adc1b281d1068e0c2c405877511a30edc4e484a515f512162428a768a9b0074237812f11560a6c1bdc20529dd0076237801d1bbe1c3c14d401d88de04bc455829b273e12a429e86c728b206e41b2801d05ba0124a1380c5013a0d5a00ec46f025e22ac14d853d03724e7c36384a901ea081409e94ff003a026c414837a803b11bc09788ab053614f40dc84a906ca0edc237812f11560a6c9cf86c909522344962801d0a9a2722468c29b01c604bc13c8297068e0c3440582991d5918e6062809d0c71232e14d88b1825e22ae38292c091470334991489fa9420a6a235c46b210121ae1c08b9290ab4cb48c894dc873b08dc097406d873a01b2429c0a926c9133e26781e88c87190c7a58461215911be339846e903f02dc05a895c8a4f02d4a07446f8a4e11bc40f83b713c920d62ff8724906325b42118af688df19cc2374825876e1dd240fc3b725891ebe383828c8eeb392c85e8ec301d225b2237c00b076e4b144b68af708de2b82392c0e105191c264a88973065225aa383cfb703c2487c32983108db709fc097454d8a9a27e413588528d9f14942c586568317005c0c588c68d3b0034628464f8c9e0c32342c12f05360354146464388ba117c7ac4639825e) (ReplayFast.packedGroup 6 0x246048808f14be423a229c45314ba089475c4a5f9192413252eca8307d6426a3c5d3eb2099114e541909b14ba114c0058a832136297c84380fb2132390c849860913a605643c5445385360ba47a48a871b9e30c452f91f10a9e154c845922d0266090c22991c7248a4252543c2e91e9206e484b846521152a0e53492971d7129fea0c8a798d6e16ea534d09314cf0f948454a6388ea14ca52fc2e325b6426c5fd8a5d989a3ae21f5c3eb2125296e1ad833c94b301544cb4a5792662444a8d4a55a90604ca529c47b0881292e98c8d3b037522ce45981e88af715ec1688b750441291e24281e8948349140134a33867a21c63368332862721c41894a3182ea4a82514c1b5119d021e00580869443288437a8e3494432c4c3778b14821f06d40874a1984de3f32508d031192a40d24fcd36513f11f4e5bd93ae8dc71b8c49941639ce63a0c1358e70807b23ac01e412383f2058c39487d30a62048c37a8b1a90bf1da442f4a0f9152260209dc11702752836043801c933b00dc8c2499780624f5a4cac2cd280d252667d8949048926264f08a7c930f26544c38989132e26724ffc2ff047d0cbe278930a85330a6419746c1952e2a8c4df86c1153d27ce039923f1831278628284ed14e9264e34984b4903320644b0498fa08639a4ab08ffe92c30e9c25583aa92af2eac53c8bd717ea2f8a49dd00122c209bc77e490f801627ca480c18f1e110c4e1c7831291cb12d4a8b84ba916711e453b42358b0e08d2450cc2f0b3921ee137904282e729140b98ad48a7f1bfc29f47938b160ea2272c4e514a11b363668bee89a3029c26887928207040c43348658aa234ea1e5ca4515e22be457083cb1531214e8ab8e67224641dc7fd4711842601ac014468f90ce04ba335d1251cd23ffc83b915c8c0b2eac95c8bda8b5b15fc2ed44d189a20f2212bc28717a9025e04b85ad04ad17b616986048637132418d44fd9b0e0a3441a938c899704f465243539606219458940a5814a0d4a245cc3b12c111b608080d5025d0f3e7fe915d04d641aa1b9c37314750f2e0f8884087371ca43dd92df2756507a0e7c711039d0a8e38882a303ea263a1b9caa509fa2a7a15bc58f07550a8e38881cf141907f6225848a839f07f44ab41a7856e239200ac015034e0ccc14d8c53025d00560f781a7039e04e41998015076e19ac33484af07664efc14d812f0c32184c1b19365069647a491889e11331073e0d38015076e19ac9df8669096212bc14d86190c260d8c34a85c9079d069e14d81ef034e00541db8669027a184c49c41a78536005419881ef076e0ecc257813d0c2624dc309812f039e0ef40d341cf90ce214c8d541a78756266400b9364802b005414d411f827a0f1200ac613027a00542aa8c4f067500560f78014809b22cc7ed4015867a0b940d3801526960edc1b983b2802b0b940d3833b076e124c1d9838d062a17046f682d706ca0a8c3c784d30e0a150426581cf03a218f43688357048e030c026842b0bda207c13a875d0ebe1eec3c2846d002a2b92026c04d0aaa047c1e583dc85470d940d3833b076e0ecc17f8faf0bea0dcc38284ab054647a4347843907d90dce25a847507d9069e19d8373076e0ecc6f682e505ae27fca0c804d1142069c1ac81d7073612ac9e283bd025e21ec1d582ff0dcd0e6e19d8373076e0ecc25a84d30736248c7d7893b13dd22861db89ff06760ecc28b851509561c141b283731b5206242da81d718aa47a494588a090f71854309861924662492068c67f01a1122e2b2880509163cba41dc88b0d9d0f4e1e989008bc320ec2f08b168c5f192c4db456193262afa265c33b0ac2134a1e9c4cb07a508762b9821d0b39111e3bb832c818f0dcc06341dd83ba111a098c493026105162fe8144856b10f415a4625865221ea2d8c5b10c4916e6381862e851716e4145490b840230aa3dcc213121517be00685ee8dbb08043dc40c78dfa031a24ec217121d111e0e784468027127400946978dba36aa2f3c1890d2d0ad608d82b48bcb17942f387dc89cb2c442728b14930b0e644c249fd9d023c4422a8efe93f3123429243cba47202a462093a9079600a41cc937893eb461c85649e9a38e12d24dbc633061d17fe08485fe8dcf1b9c41a472592b610e421f878f050a218a145c28b294d17fe6db8aab0bfe1c9239fc73f21891c964db872493c32aac8d549b7802e090a449c6c9112526be3d7842312a526961d783b700c24992330d1512a521984331915e93433374880499394ba0ca44d64497892e2c2c24c89d4892f125c4c9499b896232aa4ccd21f25120a324c8c17b015525ae8d58faf12d5262e4c5803500763a3a4c5cf23006e39ea2bcc1ab033e2032225c44b0af23f9c2b78fe2899f11e423b84ce930b036c208492b92563f6a15bc371056d260637f92ac92ff261427b8503180d10968c18425084226624bcca0f076525de355802692eb2c5c5778b1d0d82275a34ec1ad0d3922b627988ac92d7103420580df2ae5257e23a843c908f11d4944434983b20d2418940a3814632d2271c9d7139e138c4e840db81b6211a4a4c0630821250620880db155524a69898db6922b12b419e41ad835a06840f446258d56189467749138af62dd4111422b84560cea1e9d0f507a63b5a483c37f070a43ea45dd14f22aa118c87e444b8af215ec2b9911e888b)) (q (ReplayFast.packedGroup 6 0x175a091c67f0dde4bcc3f8880f0c1a197c35040d1801602aca7186ef00fa0c544058933045e01ec1aa802901423edc07d832913ae273431f812f20b2172c06886850122091c05489c5068a13741ee40d19f6e273428f83690db2178c186829d0552271433f92f30fc61dfc3bd92dd037a0d0a050c0ab1266002c06980a1042a1a12050c0ab1266202c18a80a10abe154c37540a1815624cc069800b0d0a02ac49980d300fa0c54405822f00f600a405485d727f203ec07f80f701a20284175835f11c5028607f807d062a02ac4058933045e01ec01493f901420c1c07d80a901a6175c7db9245043a06140918524830b02ac49980d300fa0c54405822f00f600a405485d701f6061210ec0ab1266034c2eb93f901f612d45078920830b25dc4904123862a202c499822f1f6e491437f84b512421ac401340d19ba22482055c233027a0c5407f80f700f601f4091957105b20344055829f005102ae0918233025e01ec09e80fb01fe55c416c80d100160a5c03e831501ee08740c2824f0156242413142d9862a1bec48e892e843b0c5416c807d00f6315c06887ab0a4608cc09793790c96007c0058123052e0c5407d80ff121219bc37282f5248a0bdc10c8dd1233e0a246a0872109ba0e44412848707be09b4881916108a208721c8c00b1a022eec92f89d116262c5c68481f7213d0bde18a836300160a5c07d80ff2ae204bc09e80f700de0a241c081e9049e04fc1758121036e135c13385c105ee138c4e3925f13a10bde5bb822885eb0c54484864b003e002c14b823301f603ac1b182ad2a4a18bc4a1826682470c5409182d9875a19ca091c315025e048c52f80fb001654ec34285bb120508a65758ae915c607e46d74123846604f418a80ff01ee01ec18b80d1073e27ec11486450e4d03460058acd00fa01ec62b8117085a04bc33b85cb09ea03444e3840124be23546ab852281a30c5c03e807b18ae045c33b84f500162b3421685cb00de07e425182d9158a050409180d1024e2b4c1ac8a42845304f407f80f700f601f400580d313f61a140fa8029021a0bac1ad822885b3128c18e927f147e4dec1af8ad084670c541098217108a223c7b28888843b452c6e88ff683eb251405041e78da21b2403c89fe83ab19a425b4153828607b42758a31024e1cb2087d2372aba24ba073c0e71b06272424c8af281cf285c38291bb03aa002c2aa80e70baa174c35586130789039e38292550a2a1c1492a800b0f3a030c50b91bb03d613740738be514362eb453d92dd024e1942073c00b0f3a043c26080e6821f46fc975833b09b5039e1e9865d1dfa142c76d40e5928236da04bc111042e235c0d591968123007c007825911a5023616c82f71231000638a815923ba000203ad093012e01d42ec8f4880eb114c7e49099011a407c2c380e51c8602442b980e700ea1c6438f87690fd631dc28d859a81cf023480f80e51c86114c7e49093213204ac02a857307f2161c83181e303ce1d0c3a2815b0ed21c349b3859b05ea1904305876e81cb29a475c80412126024461b908f079a422a04bca671d71024684580e3011a407c84c84531f9215cc8498d21012e390c048956107ca0b0475c83e1021e425a04bd09301f60f9475c409188a63f247a4803b01c6023480f90990b0e390c02a80730e321da42138232811b4264046908708a63f240728e430ae604bc13f904d04f2024413585a719761d0c3aa878b04a63ae400385d907f23d22048c12f04fe41342298fc901ca390c0469087012209a475c85d91e920bac0ac82cf13810246097827f209a114c7e480e51c860234843857304f2348c68f8cbb0e861d143aa870d0f46423c04b8a9105d6317c75c809101cd025e0728e43025e09fc826827908a63f2465d87430eaa1e8c84787450e1a1d2c38e808d210e15cc6918d1f059e3d2462f8eb90122094c2a485ab0b5216742cd86ef0cb60c9c99280e9000102360728e43025e09fc8268287050a09e42298fc91a42023475c815304d6426c0fa908d0b2601aca158917118224e41b38da906ca0b04676833f20c6423c04b874283eb424c1c693791826423c1fd83b315e1054e04684531f92039472180310ae604bc13f904d04f232ec3a1874b0e8a1d54385871d0e1a1e8c0a9908d0dbe519c5418391182a07d499c415388a63f240728e43025e09fc826827919761d0c3aa87a3211e2a640468eb9013e15cc1428d211a46347c2c9942b043a426c2d38253000e025404989972982038c0fa87cf1e92054c39d83e3211508766908ced2116005484988f707c2132484b408d88a63f240728e430ae604bc13f904d050e09e46908d231a3e0244134899d0e861d143aa870d0f16094c84d85490b36180c04685dd211a2e4c17f893881cb08741f580e4843b114c7e48573025e09fc826827903de421c10e82c118b23ae40488269133a1d0c3a287550e1a094c2a489d90b390876097827f209a07bc2298fc9210e15cc13c8d231a3e316475c809104d226743a187450eaa1c34073c2530a9216ac2d4859b043a1bbc32d8a672649039662c8eb8811b32ec3a1870b0062082402b94670f662a0c1c893cd01ce0394377863f093e050c04687f9189a107a046c7bf039a023423846df8ae61b7c65d4a838ae6015c4cb4a5f8c960e7a2ecc1b31a42176252ec33104f91e2e13c827f0f15) (q (ReplayFast.packedGroup 6 0x50e49694123804a02943398ce90afe4f5403d821501fe50e459288110332295a052c025003a16d494581230202080401283b7025e0a0c05292390bae0f2a052c5dd014a296a091c5dd004a508c00e8a5b004a00742ee9423014b1bec1ad8a32804b1704249812f0506177401280a50272296c91c85d7024504e60978025014a07bc40485dd04fe0a0c06a8375027207d409d833b141e0bec115413b840a0ecc08094ff12c102962ee812f050603541ba8139027608cc10281f5022a0bd403d8a0f102a0ecc08080a50d2d0bd601284b7025e0a0c2ee823303ea009413f837502723edc1a94233804a12ec09780250506124c2e084b50d26048a09dc025025e09fc09d8fb7096a04bc13f813b04663edc40480250bba0a0c0fa83ab05ea12da09dc0250bba04bc1418375027204ec0fa835390da202450786d106a60f2a0fac40f102a042209dc02509261704091812f004a202c43688090bba0a0c1ba84931272195c34989e4824728f40bc4025878a1774097827f050603541ba8139092616d42e0880910da297c0fa80250dce205409186b706b627c409b8f5309e604ea091c35b062d009652f86fb236e51f4091807b01fe2c9469d8024824751f424983cb09620ecc09183ab0032179a091c8ad0b92048a0fac5dd078a16d452f89090df651f41cf886d025e09fc1ba84931a6248e49698017003e07d4a52820501fe1b9c4968a3d076635e21e2c5dd025e0a0c1ba866912710e464278b0886d7224c41c84b88273177409c835d261904e62ee93d5254e0dac09c86ab050622a46078d808273177410085b506be0d74969813914950dae2ee80d527aa08042da8d3b06ba07a496981f508fe0a0c49c412382460dac09d81171cd90dae94e8acd080223521aac07b01090d4e37f84ab128d01f6374807c868b1fa477b4343806200ec70e432f865e3ff42b88fda865f15cc2be9100860f1c1430b89250a810bde02080fb186d0bd603d83b285b3010461b42ab9f0e3dac1f28e8507c20f8c7ce8a7f1f450a7e1618074852701e44a4428ba38e12747db426383c20c3c61c40659b0e20d403284fc841f083c3b14259a5120c32119c14b061508be2a79208845308a44fa90dc845308a48648451214d08a68c3844d2145087632c823a83f30a6c09785f50519072e09e88108387070c4be841512f5070e20c842316c1061627084ed162d060e205828b081905e6005812325721d1c1a94123801608a44e340d18e8e1084a71409785be025a055c2ff067501ee0f7807b01a202aa07bd1ab025d034603d80fb0016319414940bf80162a82055c0fb1dd1024676183e5214901f62f585cb039501ee03e807b01ee03fc07d80ab012208741aa89330016538c40593f9062a02fc4e380d1139a19548e3814f10560a740f4882302da05e44e789ab0d064b1c9ba834281a3002c05594e3017e275437789c700fa01ec07b80ff01f6024410e835510164fe428f863f025e09fc11c905901a200a43e587b92566054c4d540d1938e275406889ab13220ee40bb89d70b96048c2f489cb07824a444e7417786be24ca068c9d50dde271c0f880d1139646ac1e08153892a273a068c841138d02fe0559059025e02ac0688aed00fa01ec07b80ff01f6024410e800b29c602fc0e181f903da1d1c52192a705562bbc1d684ab0b964de45728ae30c7e17a409140bf81560344576880b0306053c572863f093e147c048800b052e0d5403e80fb0c660ee43e5807b01ee03fc10e94e300de173405f8ae707822b8c11485e9102a048c57740bf95da127c37781770d06054c52180bf0e8e108427084be817f2bb431f92a715de02fc2d041538d062bb424f8152830702ac1aa807b00fa03fc07b93f903d2060c499880b062a41ec09781850e4a18d20c2c07d00f603dc07f80fb0156024410e80d106aa4fe40f4818315ce1a0c0bc8a4300de2b9424b815281a301f403d80f701fe03ec0558091043a0dac1aa800b29c6202c18a83290dee03440b681d9030605e45888a510a3a1a0c96387830efe1eec3bc8343053a471c1878b0b0c7a194c0a187df25c617a45839379071a125c23940d18156002ca7180d10b9a4162068c0ab00fa01ec0489059101603fc07b93f903d2053c181830906aa1f2c0fb800b29c61bdc19480fb043a24cc18a8297140226dc3c383b90efa061458e822f09ba26041af80d0845f0ca49b78b11102a28943d240d18e8e139406883c1160d061600594e30dee07dc50087810ffe1e0c394880b01fe03dc9fc81e9029e04fc037867f26160614209421d843a2b7c5698329138908761aa89330016538c40593f9062a0aa446e81e906b60c2482c8297196e26dc1ab83b90cf20d64117823315da2bbc573821d148508ce1948be1163a2c4452885cb065d08be4e389d7139e26ac2e584f10a41087637785cb09e21fda068c5e908361242050c4ff17e10246055880b126601f418a822f00f60d5401480910142034458e821d15bd0246048812e843b275457681f7062a202c7db8b0b0286002ca7186e900de19fc50087830f021ca43ff90590826100c0c2c49708ce550a068c07d062a02ac4058933045e01ec1aa802901420344577831510163edc572863f0a3e24cc00594e3025e41642e581850122048c56940918122096415486d90da653320c2c00b0bc617a43428ae30152) (ReplayFast.packedGroup 6 0x26ec4d883251359097e140825e88b70c142c88243003215c220fc685036204ba17ac0f505e90f1e00585550fad066e1b7819a82ab01ec14d400380060552180c0030e79073600181cc84af000c40e41cba17e436c30490d88363095c19d41318262116c20f84991f25033e24986731221028e0058c450146033c0d883af03960e544668a40839716cc00583c71026028a0d8c0a30b66002c0d88813078d06c630980a3075a039400580cf078210440ed81d30c2a155446681cb06ea0fb2067c0a3019e0eb40058813097e32d2067c301036e06c42a1850f0982033a180c5b3001600542ef857f0c260d9c4d2812f11ea23bc42a8a268147002c00a85b30bbe0ef4622861307660edc099806b0c2a122c1c480a32636111c180859b098e48cc28a81b706b22de42538953016a1d42180c13308f6253432b8407060207a431785390a2d0e2648486168147002c2d983b3002a184c62285df0c2a0edc2bf80a307124d2c255836706ca0bac477834b0c790e261db88e507da028e1d98c45076e4f242648389269606ac25a8923072a028c0f443898b660d949d48388899316cc8c587a71a760d4a245c3b3076e0ea4609872127b9047e309848b097e175400585550b661ab408f86b7078e24a400f86348917002c2aa86ad0caa162c24585ff025d122e35b86ad0baa002c2aa85b30c1a20e408f86550cde24a49d48103025d11162ec81328753184c380800b10de0ea430b8d150cca002c1d4812f050a030ca158618875319940058015062a0ea42458331025e345444d800b018629fc362934b088a1322245c3a911be124c332800b002a0c54061854b252e04bc68a889b14fe3224362934b106a122a1d4c6650016005418a886f0186184c2cd85af0c8a191c3248cab045a0ea4264c12f26f237842644665801621bc30987010cc9152e3098701001621bc2a586659212185c33881328a97002c66086130e02142c16b81a7057a0d2c43b448b9bc2122a001c54b00061a341f886a887b3044c9ed40038d52000c1ec854b8e4a1a7a001c6810cca1aa400184630d6e1a9a001c4630d4e311423484510006152c33e47258d521994231845108d21a9c33e8d1900051c860058ced278a030a348c0d705ea1a42180c309060204ca1ebc3d714211c3e1cf85dc8e170c0c3174707840211b237cc6d3189646921d2c1d707491bae27c843e85f30be42d046e592ba1ae2227c82d12a907060b1826d04de3c6206ec01726ca037203acc3303820aac164807483830b2c42b40a59e4e0294134826f03810cd683180310669070679d9079089e41ca0aac15502b2070236fcaed28522c5203fc04324a615e403f43d787ae0f941f8904287af3a8c1f18e9e827b04f41eb4401827a1002091c13d02451b3e09e88e2860f04f418346b1827a28a22bcc13d0af11aae09e8a468d4304f45294313827a0c4a087c13d021d1a7609e89f88d2f04f43c94693827a1be2341c13d119d095e09e8256856704f4159466f827a20ea32ac13d189d133e09e84ce8ca704f44734641827a1a720d6c13d03590dd609e8374849704f412545c9827a172231fc13d11f507d609e81f4852304f4148463d827a1b3a31ac13d18fd0e3e09e838e831704f40c54633827a253a08ac13d022918be09e89ee8c5b04f44fd42f5827a0bd2311c13d14ed186609e88c08b6f04f42db45f1827a17c230bc13d125d167e09e859e8c1b04f449c460b827a2132220c13d0881135609e84d48bef04f451745ef827a319a2f3c13d12b10f1609e83c48bb304f45f945af827a24da2d5c13d118d16a609e87b88b4304f447b41d7827a075a2c5c13d0b15166e09e86188ae304f43e34549827a22622a0c13d1121149609e888c8a4304f4445451f827a221a28ec13d10f1146e09e88728a1704f431144fd827a1db227cc13d10c513d609e880c821b04f408644ed827a14920f4c13d03d113961438e8c89c704f454444e1827a2f7a26fc13d11651266232849889b70b44155418589e6061458744c9a8f22bf427c8af682cf269c395816688bf117422f82aa897f4de40974183a6f231040c1449d80de007224cc463055512564d980b713bd12460ec8706890f015401985710b0e2282242c701258111fe02a883d0cba48fc46244718016274a223c475088d114e024858c8213130408444479286007c3164445972604bc0fc88672a19107e22d889d026211948ba4415808a01846f9841380f601fa206c96d08322bc202bc05713e5102e2c285871ede2e4c79a44038066173447e4401901a52e21fcc04901890d0e1a18f23005e38c21ebc0b9033a1f2c47b41c39a02002c0e143d187f20f5c1e8910087f70bb4223424585da09121fccc8d225d0e16487800b13cd08ce00b8232841f0e1410743f589d628c21b8c371194508ae00d822a83eb07440fa43eb80f60eda0eec1db03b90f4e03d8bf6854704f4414406380c630320e7c2a30a56073a1e5c5b525150096005802485231b64148426184260982010c49700410f16109890a86eb0fd463f435389be0d9a17dc3f10b5d0bd61008cbe8467006c2f7422b801a26120fac1e1090904ee0ed85f682731c0c102952c8167207c51d80b312c9048e2b28a29088902964fe80a50556113c78240a5889a119c73e4025814a009438740a5814a07bc05285b5027234ec091413980f6))))) (q (q (q (ReplayFast.packedGroup 6 0x7d20cdc2e90555066624f839a80d301a4130418d81720f120b8c6c90d41055618a86e28287133c271407f8c421aaa03ac14300fe01d206cc4d5114901d60c68143075a05546e8812f117a1854309807b03de01bc40988cd00ea234c0c6814300f637440aa806f03de184c30a83ad025e22f440988cd00ea07e40f081d30c0600ac02080d902e2079431a8b7912660b040fe4171896a09240e340d9917a155432c86750962242436b863501b2153426a8c850fc2066a03ac5b504ca066403a8675121221dc31a831716f101d60cc80a1126601d455c8967156a1bcc20c8170838f23cc0588b78831b05546e881430c2a184c097807b0aaa07bc02f8389050a071c62c818c838f05540a181ef075a04bc45e807b10263164326418d9266202c17582390caa23bc15683030c5e08b41ee40ef86ce03bc1b2415582aa050a058c6150c26148421f80b10c69050e043829b0286058663289810bb9050e8b684931af103be1a582ea80ff01ec03f405b80b648f2076c5b307b902c626184770b3502be36192ae81432bec0508a5113aa049c05880af014210244ea8a51024e2bb458c92c70f0e1cdc1ad8adf0a0249f2050caed015e2c6437b81f3162a4a9c4ea8b1d03ee28043c087ff01da0d640508ade81db07cc58a89d515da2afc499833d0256082c12f8b0b252a1eb2057c1f3162a02bc52892a7163a2bb4005897303f62a8c2e7937f278a2c42057c0af154502c6499833d07c902be0c6800b12e62bb40f98b15016202bc58e80c30a022bec4ea94970e661cbc39887bb0f861e0493386bb0d7a03b420c8b071b3e2c2c24b814307ea11cc588838d080903b60fd85010162525c398878106ee499c39a872303e62c541038ef701de03b45838507038e07240b08d9f162212f45854207816207cc58a83bb07a2489c58883b915be141c96540af801625cc0fd92dd0f021ffc3ad87870f3e1cdc0588bf50b9e17fc2828be926160e2c90080af11d219ec20c874308d21e341c183f683e72a8c1c08a5109ee106c58c838114a207cc295840712e6081c058917d0fa21f54398872301de27540e38192880f14ac20d8a2116320e0452881f308861f6c42884070a61110e3c492c715d9106e00589730702294421184fb256a2bb21c0c41b1632002c4b9842308362c64005897315da0e0442d8b1c8837180c14d8aed0836110c2628b1c8887106c1c044318506099434384ec8837002c2108b18870314ac0bb88610dbd0c2e1c0830a88132bec58e8a510862102458e8aed14a250043c3873713aa01ec1028b1d14a2140c20d443196322bb46c589728837525c056846c88132c6458e8aed14a22c544bf92f712e6497c95a840789262444512841b07a62c1a157c2af19c90a86ab982a12411066e7fd9157033651d489144058a0e51ea0f2c4ab03c9007e00f809d11a50f26818858921c90c965c2893513ee0c9451a435d8c8e0e7a191c9bb064629ba134cf0f04d241e2187c431196e0f2217bc7031235092e3688c3f061e0b7c125429f8c860242148c29f08d500e601c803f006e3b3a06dc6470b2900e601c8fda814f036c01480a72349066e7fd80371ded00f601e88eb1d1200d478e406794fe317c09880670e420bdc24583a90975019e17b819b07660bdc0cd83b70bba317c6098407080a0e5430682911982030c1ae861900ce4fa2148c6b314fe03f427183ec8337317c53f81310bba1ab44368809182633b453f84430336102414881d903a2137c26b4291982610243598ced013e186406180fd102a0a443d484b28887304c3f99443080a186430694ff088513d62d985df0112176a053c0a703d10e9e1d384af0755109632586d481f310946af8de0817b005c00680f901f602f427a463f8976024231ecaf710862bf211ac585130500263b2876905de488c00482348827012c209456385a2197ca3a441385c64f1a042c41301090d56022925b00be0d522abc5630aae176a00dc00d00360064a7f88d68b7b04dca29825e893b01ec1ca83b287cb04dc12f42d9818a251426541ab8df21102048d0a5012242f424e8e4b105e0f9416c8ec2812342f424e8e4b01f602420cfc19f035607a21e8c1fb019a1afc5e341c187a23e7a0b1c1c102c63ca41348f3a8a8702e43e586188237046ca57454189da0d2c2a0405d882e017226ac4f309fe2c5a0d7c4d5035e18fa277c54309de26222a1c9e117b10f8e2fb851687c30b7ca0d438f92620cf214fc2d1053d07961c786b70bba150c10183650146074c0f286130e0a0ef41d794e10a2a10cc24091e8871f0fac44f40c7818e226c19d42bd8ed21d94673936685730d2c2de418b8316090a12fcf4d1e960f9473a825f07c63d5a12fc3e114fe3d4a0a3c84b0f2901d61a380748113185408f4011868e4c6404e82b90abe097c15e9441071e00440a385a1011117fe282865128010e0636d83808bb3164c03585a88b1f011c0868710845b08b40514259a38e0eac2c7825882ef05dc18a8a5f06be0c5a2c8c1a5017602e43e585a0873b003400b839d0da911162c88701266e04bc45e88af0ce61b4432583ad0889164600580151bb10bf619e83330c960bf4306823c80bb2b8c58389cb0c4a2bfa02dc05b00ba19022b8c00b14c226e418e8a6c8a972a442e68abc8a1f08b435c44db85ae1e82264c2cf09b5131e2d087fa8503) (ReplayFast.packedGroup 6 0xbf618e8a6485f310747e942ab859e0b0c7a340c1806213243e687450e1a1514060865f01d20004155428193da51cc3f284191859081e2b08281064e0c8a0efc90d0d99077600b800f010907561be809f1dd106c62bb852e82d302840d889ab138e05a456c8ca883630ca40ac8ae715ca290c8f08ad282d326ac27589ce82cf33dc73440e79ca605647af40db81b6440a06ec5eb0dde184206dce531fb640c4844803105de0b0c42f83c88087035c10286b10d9e010c58040c788f60752059c4ab0a79019e22f8d1080b344048188c771ca500560b480590e0a00540338613025e031c8d5937901c2047c1de80b30db62e4ca1582ff03ba06c2059c059025e031c8d5870503de047c9bc838d002a019c373883525860f041b3869d01b619a429d80e70165036e18a84db01422b844e482b115e5031e00a80670aaa04bc30980db018e09a206dc0dd02ce184c0338555077a036c32a833a81bb016400a8705040e059c0ef85e70746037428f41df83be136c48a426995322b844b68afd15e210344514167840e005402c8705025e184c03386db050a059c5f586ad0a9e0d44a1581b183d2080c6d481b0840f005402c870503de019c92a853b01ce26d435b82d706ca02cc36d8cb7036102ce38291bb03a614ec92a8ddf025e09e430181f9016634747508e111e1215aca2241e79b1229d20d8ca4515ea2b8457e879d17e9016602c816882cf13b42d781b103cd01661038059002a124c18a8c1a80b3059c17c80590cb20b041348ded0c06081c0108e671ff613348ab42f9840e09a443088ba82cf0cf40b3861510e1059e17e83a9040e005417c859b0926019c13486130c2a37b42aa8167069e0d8c41291e90c7a0d1217ec01509750be633483390971037606e812e84d3005410384dd062a51e210fc0610d2d081e00a834a82d30a6c033c169004a002c03382070172080405d81a3101204bc0f98684840f019c53f80250016081c0758da906ce0b9407e80f50dd60fb2103c06702d207bc012800b0d661ab407e801b040d019e0058c6500fe07bc23681d302d2002c012868505fa0b9410281eb062a17041f680670262124c1c3831b0c0a0dbc2f48ba725722f120b4c07f03de009400583150b82178c369821f04d20bc40978b411aee11b41bd8cd303d6296c0b484932a960c6a134c21f03de1c1a10fc00b043e02ec2ee855701ea150c1af8332843f29fc00586d905e2087c097828706920ccc06982e501d651a41f6421f85e21b4c0128cd306ae034c17c833280cf0054033954a840f1a1430b841e80cf00540978279019203540f78025168246ac9bc883500ca01ac90e869100ce09a410382e5043d0d2e418800b22d90c6e302837917510c4e6ab812e84af181c34d8256860724fc1b242bd85de0af43da42e99d6e313484841d19f6e0ba418884b3096e074428642e98c9612da163c07f1905059e2ea85d310721832095c29b15d611c41748b13058e0284a718303254e2c6c1898abd067a04ac0b3825f00de06cc115431386060c4c1ac8adc86270ba458982c701420c0c9538b1b0c6211c4a7181f70cfe0084351430388e20ba458982c70142129437994e329ce293a174c47109460ba493f8a4e85d311c4174817726f62c6a174c0210a5a11c2163cfeb15f10ac60fb88d918f909362a8855f0b660932156c26706361f2210fc4bb0261005603f801482f3010c042857923ed01f656d8b1700fa2ac203fc07f00f6007403f800b0bba05e437d8a5f28fa54ec404807b076600943478025133204ba0bcc00b0bba1adc4c084b5093a124c0058a3d0b8205e203fc5bb0d5a1acc012800b00fe034c20f85bb00fe034c356807b0b5e0eda03fc07f1a5a16ec35b86ad0d66009419e833306c219b415884af043e10ec1f6407f8b7601ec012800b040204bc06a835f0d661ab435b833d066628cc2d7864b00fe2d04608429182921682134cd7709b109862ee8266849311ac14894308417082c1d7421b900a1594a988f2e841701d41d9414f83ca058c232821a8103184c072407f825e052c11b868506261d4c98440218102008495384f309ce2ba4587868902fe4634124800b04022c4c4e88a9f025e17340fb80d503d201fc0a786fb09da178c5a08a3d255d053e4e88ae9014221843128b0908f2053c10542499f724634953824902ee098446681ef053604bc37e85f50c6a0dd43cc88610121098695389d102ee3ee48c68689053604bc37e85f506be2aec1c7812b04be0074089837484934a9c57b40218102135401084dd26960a6a010c4d50102137412484ff15fa4ef425580208493020410084dd0a19020604082398a0213cc26e8a4d04724db4522423989e6293437f84dd0142291429d89ab095629243128a42817f2a7c11c8423084202fc4b24239953e137495a8a96845b01ec115c20508d9082e405833b0121081e14d8b9306620bf20fdc52720890796470826904d609bc75741af94560c745ca40c1963e3b7a04cd297001601240608099013e200c437822505c607ec0f288d10e0a47c409781f90a9e090c409801d03fa053c0d741fd92f212e20fdc701075214d20fac39d105507ce14285ab0b51079600580c280130b1c004414d8d92116a036c14d00d905c6368817083bb16dc268401f801e007a00cc0190455072602381dc80b30b8c02c41c78c42)) (q (ReplayFast.packedGroup 6 0x1964882867305a200c47af87150e921ddc02280350006440c00a90a1220200bc7ed80311ebe1c543a1876500961964882845521f600ec8f390890c3a26542bd833f184500d60019103002a00bc88280311ebe115487d82eb023a18a402682bf006901360019103002a4284880802f1fb600c47af87150e921ddc88282d1009619cc32c804585da0cb403a80e6806b000c8818015005e012c88280311ebe115487d82eb0c52047401a947d248900d60019103002a00c401782eb009644147af845521f64f8c1ac87010e0648145358045249a000c8818015214244040178fdb00623d7c38a87450e1a012c32c832f220a0b443a1803b0ce6124c10480e704f64ae45cd803510ba179495740458006440c00a804b2a76091c34240318096000c88180150062022c359808e806343ec0258003220601c40178fdb0cb2091c882844d21fe29fc026808d00620bb494a8045172640c2038c02f0c5600e2018c00322060054850802f1fb64414168804b0cb20cbc01886990d66297c1cf808b0c8a43ec1f082271f6a555a018c04b0006440c8828659005e3f6c03882df2112023c87d8045021640c42a3803100723164729408f802a19cc249808b0e021c0c0759247095e35e2045d53b28fa194a038c04b0006440c00a8909048e4fb4025800322060054339953b0cb200bc7ed82470222022c0388c7b12be00e4026808c81170aec0d3870101d501c60019103002a42840178fdb220a0b4402589092a76091c43b836718f64a5438193c1009a21d487f404b8006440c00a89a10141011688085870006440c00a90a1005e3f6c168832f08aa3d7c16f9089001202a417787730fca0cac1968599089a07dc0574035805e440419791b48007000c7298045006a00bc7ed804b1d9e2dfc3aa874323a60b040bc404b8c560112001c045006a169c0178fdb04d615dc6a4803100963b3c04790a1230a1d0c3a587550e3a0954003808b012602540d991c31476038c0018070811f012c767804500ef0b9463d404b805e3f6c01a826b16fe1d543a18cbb2201011688080451ca600bc7ed826b197600d42d387430eaa109c128404583de00bc7ed8f5f007600d42d3826b0aee428416782230e861d545bf82551d9e022c07d8555008200bc7ed8f5f0076428416782230e861d948828097132a43ec844811d017a00a201ac02f1fb609ac19f80351d9e012c0478045012e43ec9f182ed005e3f6c8828f5f0fb21d243bb87430ed2428416889a1065a236c073807721fa03ec64883ad0791025e88284551ebd023e02580351d9e32e47af910500960cfc22a90fb05ae47e203bcc5901cd012e0178fdb211201147af803b04d615dc16482230e861d9401a8ecf067e441430e8467118643fc17681b9009642841b2869927ce244a025c31505d60d82022c0350c563b3a01ad105008a422401a8f5f07e635c487f4045806a3d7c047802f1fb600dc2d3826b0aee0824165861d044620043a1874d04f21d941f990ff26064284022890721f61d0410788811652160c0278245206101160178fdb059600d47af83f321fe06dc0228113100209e41a0829d015a0cfc2e090a1009606540f587c90982225c61489430a2a14442ad91c70d6a46ec28e8da3088e036a025c03704d60b2c400861d015a169c2e087350fea012c34c93df0f91012e2bb82230e921fbc0d8863b0cbe0372022c02f1fb609ac51d4035805e3f6c16a8427100100be082804b21120114071807721424414017903105de230c3b587670e3a466c6368e53082a0f22017c0772142012c84482c5005e3b3c01a812106aa039c4e08045005e0d54a9b8e53220a012c0718077220226842b780a100ae29745c990e48097011401780770b2e0b74a9b910100963d7c0538097110a24641428a5f0479025e16e9101005e01142cb804b1ebe029c729919d2a6e038c7678077214240c402a8c6d0e3207148f393c3120e43ec1a3810710424172025c04b012d04168cf8f5e814f0b7403b90a10bda4412022c045053500be022829b044a03d407e80fb1ca6440403b90a1220a300c7af845521f613e44d0802f0ade039c92090e505a6012410882dd2112041423082bd21fa40c403591f1045e090403480a7108d02a630e80090ff901de1719199001e0894767910505ce3d7ca278e53002a440c022812f00ee0a6c06a905d2a6e08f49b2848d071d011604c8ecf008a005488180a904da07ec82e40a9808a4414a278e5305ce3d7c88080a9206211fc18a800b064650fa054c04505ce3d7c882944f1ca6005488180991d9e1b6c03b905c808b01143098615248637444d0800d02660e24050404581321f2488190a101323b3c005823504da417491c80a90db604cc8fe80450b4a22bc1ac81f5089d08d685085a5115e4162113d1050c364224495810b0549057e1d9896c811b439411a91008007057c001407780ee01bc097827900b21d5c9f54077824201bc056808d21120b34082861d0eb20cfc1718015025e24641b18361050e0bfc9bb85f700ee0a6a0fdc12f04f20b8c8cc800f044e154417383390db621f4132833f03f60ba47af8f830a4e3cc2174c06f015a0ba4166834485d3005417441fba2be07ec8824345820a0a9c3b3919b08d2016219cc339289e0b9c7298e1d08d239aa19cc01503de0c6a191c01511950c6e718826f1cd1) (q (ReplayFast.packedGroup 6 0x3bd47678e0f00660204747857d01063b040ac8e7b1df202246b88efd01263adc124861d127a0f7c74f844714c502267678ef708c63bf2041cecf010639ec2348efc81070054981826681033bf404080831cf6104c1ef408388d23b3a040ce0f1d82056473d8efd1d9e118c1ef804b87b23bda013cefd08ba3b3a00bc017004e082a00bc08f004e12fc04480810016030c0258613002e10a462283650e0a4b2c0c491e9086614e423b84df01620f2c15a401781121c1400a80810016030c0258cb5002e020c099802711e2005408f835306ce0ef418188ef0485012e0468db70096146435b8514811b009c2f980e51abd02060448705004e4b0c04080892696009c6af81b7011202349a5807514fe0054044804b00164a9c01383bd188a080c38292c30c06170404a857f078e4b6c03183590b3e261c70d80e90ea102561018095023610e44ad84df08ee098a04ac03d0896386c5bc88050aca0a040604089804e012caa58089077a17cc20881d303b64de4159808d802a0252044c04b004e552c2f9800b01f203942aa824d0baa1bf4344836b09d9012e30a80890096009c6af85f301ca023401393790016155412685f30baa1a244828292811b012c01385f30c2a022420880df26f20a82044c015011237440994089804e012c6af80890096025c00a80270be6104406f800b011a04cc1059360812f17cc005801500c204ca046c015011a04cc03a8660811b262c046804b004e17cc6af80e5098200543f0821a811b262c02580271abe17cc00a841103a6076c00581bb0126028c3ce404b80960054046804b004e0eba025c0750095024e7608edd1df23a3c2b18efc8097009c1d9800b02be2bc40668a990016155400a80b504d22b8436b80a10de62f1a013c04b004e005404b83ad0266211c054873f002a024c0258097004e0eb409983bd00d625841d380a9129a166c33c84930b8225d42ae87468153012c04b8093077a009c00a83ad026601ac4b0800b01520f0c0e784dd129a124c30986150b3619e4434925f135210645f640a98126025c00a802700960ef41d6813300d62584005854d0126025c00a802700960ef41d6813300d6258442380d8812f00540259483012e04ca025c02700ea02a42f98027002a185405e85931b0e2e4ca21847b0b36092c6c38593002a18545c9828b0afe471c285802708f6166c41f80930b660ae4077800b2696012a05ec015026502a604980a301ed029e175812906c9024e0058555002a175437e85d3012617cc04b813300d62164270409780ea009a049c027002a024c04ac0750265024e01385d5129a21642cd4061a9765032013c0270016005403080a31419018601383bd0126005400e8061001603dc1d58fb7002a19cc409880b23a221fa049c6150c26005400e8061004e002c2c9924d141a028c106896b0a66024c12c8481170e1502049c593002a00749268061041a25ac29982590902523416f859b0b6204c2013c6fd0d5a162c35b850f0c261484013408f80160054506408d80162832045c46908a23df2038cfb7087a3d92032c1ef160101662e5812a809b0d6c1c7404581aa08f201dc6b70a7d00d6a738a7280534f2c01a8201025e11b406a8028806b06cc9e5829b007604bc01a8045033d012e25984bb07d251f2022c285026500ee097829b05ca00540024035806a11f425993cb2a6e0a6c23e813325124f2ca9b829b006a111401d402984f203240d4819d008e04340eb81e900520a3c151847d013e07e44bc8064807711f425a4035a79604bc13c80c9008a266c01a80d5106e0a1414d833d026500d6101803b03ae04bc13c80c9021a012c0da828f0069012e1018045036e0162022c2030076075c0228963025e4f2c1d2817100ca17bc07082a30a9e2c04183829a808b00ec09782790192080c9e584ab095a11f40f48837067a012a01dc12f04f20324101817b034205f40ce8059009a12b401d891506760b6c09482370f1d00ee0bd817d040606840ce8059009a12b4022803a80b308b401a404d825e019491c848d04ca15648d8403b84064f2c255847d009600ec0f4404b825e03540708a55053500ee10181a1039200ea022c12f04f2032410193cb106e12dc23e81e9035a067401dcd77006b4c3c14d40318672383a017c56d1ffd0016242833c8007001401a87c9000a440c0178fdb006a3b3c60f87430ed2000c82e8c41247200c41a39089007607bc850403b800a440c0178fdb006a3b3c60f87430ed24404001905d1882232413c90310b0e08c2018c0030062417201ac00320ba00bc7ed80350582004484482c905863d7c03b90a0806b000c82e803b005e3f6c8808e5320c61d0c3b480350b7e01142af85510ab244140dc800320ba02742479101042a00bc7ed94190f8253fc07184571ebe41dc23090e521fa0eac4b0847b07c50116001905d013a43fc3e08f5f08ce441201ac00320ba325c1df80348077000c82e80fb013a503201ac27900b1001600a89a1000900c613c827f00b100160508015006224240024031802a54ea002d101005e3f6c00a90a1000641741e58025000a032c9b99371188213b401c8017234a327c8728563220900168828015214200bc7ed82d10006417413f90310cb24404a98800320ba09fc8188279005e0cbc00291008007000c8818015214200bc7ed91010096) (ReplayFast.packedGroup 6 0x16b494b86b701d90266008808b0b9a416452f842c812f177404ac29900dd01ee0478321090d019e05b92bc806f01ec008800b012e05dc01b8007092a01fc001800b000e0fc404a8266806f00440bb807b000603d407e80491806132c01b8067038e11e41cf84b5102a152204bc07b070a002c2ee8003012a09848ac8c03093102564a88f85010f11a48b0407b804a00742498087012a275c4d589bf0116271c03d86f7102a054a04ac087135626fc04585cb138e07c428180ae812700942364087804a08042368025137e022c008817713ae172c07185bb22ba39a47ff8021000245640da8f8480f7271c95c89d080eb05dc1c2406f804a059a008c01100fe009400e83b306fa0f9c223873e80232a6403a806f002229fc01090be80eb01bc8608a990906430c36d90250116171c0128e4901c6100c001406f8006467c3db4031a0b22a5c0058a991542028436089bf03ee05943c189bf004a0edc0cc803080bf0094115405ba58a0bdc799403d8eea1824694402583de009403d806f001645b40044025807603ec012803d1dd1009601282050a1a01ec07d803b082a100409d82ac807b0094102803b00f6002c286805b00ea077407d85b90e061964037803d00be002459087c907ae14a47048c4b0b0e4fdc10f82cf0306058a02fc1dd01f60814286870300be139430b8c4b0f9101d603d8a988077002c0b040398bee2602012c0fb004a00e47744025804a01d401d85ba807301ec962402580f64b1431f807b122100260048025011600e403f8e69010e39242e6842c810f0c540048025007201fc734808b00160cec1998feb0b9a0a64a1f862d0a4500e6004802501162a6401c80150b9a39a201cc009004a3ccc7244025801601ec07f80fb03de001c54c8f33002237447a0840110ca021a008c00b000e00e4012884880130024008800b00f603ec003800301162a644e480b70b9a0fbc522835906be2b8456a8afd03ee1222008c0090022024c724801d1532008473380bf09624162049c011066202843608a99137e2a5c25286251cca00c62558a9c8023022c00585cd1cd2005403f85dd1c92182c32592c48013024c04b8ab715321c4c7248015006200240088094812f025c1a68e49067a3fac6318824812f01fc734812f01aa00240468095002217ec516409580160a5c0aa8e49006231ec5fd81be811b002c2a540099cd238fc046826d044a0022049c07b03de47f40bc87e1156d023e6aa8c34811b3684734408b801604aa044c0e3131d021e71190c2810702ec2a14061810602040058061000a26bc04440838e020232030c089010601847db80871015022600b800b03aa50347744061810e020400584b5144a00142a68017001617cc03087ec810f005c4b4408381060d540058c59010e04bc14286db09ca020400b83ad000a25a4208808916f6070a044c70908461d1a041c00b18b20d5409782850db6017c932801701060bac045880b0e160222045c08318b20d5436d8081002e1f4c0484089829e4162041c05f0e02043a040c7050119012e3828041802e483201bc08b1a0d00b601b802d1c6100160258041000a01dc8af800308d23e0a020c0890102012c00b899f011e0224040804b002e16941e790c1091e371c099800b0082020a047c0890102012c00b86db079d0236005801704b9012e0258089802e04bc2fa937711562a5c54f84c51549012e001812f0096005c2fa93771156173c58b8dbb15dd020e499880b102607d2025c081002e012c7ff408181320012025c003009600fc00b860322c22ccc47f404b800a005c861916108d201dc7c2402f8ae600ba013c87b1f5500160978017004e012c17180048097005c001800907e23ba45998017090a0282013c089002e22ac0408009004e00e404140278102416404680170102002478a899f0142198c013804b002e0eb4481408d802e22ac04080890d823c5413f8132811317d400b93771156020418a80a10106267c044865d1275022600b80a1062a25bc318893a8107028454f84a1287d020600b84848097005c24288ab00962bdc18a8ae1122250a2025c01715323c5436d8087026500e650c90c2804f454c1378ff880130024003801700963be478a86db1d3e161c77d86031d9e3a3c2be820906fe288c90182670b8a1f9491c81090fba0d1c779861f1d6d001e003812e801302044df4007800e009c77a40078106001c32c80890012383c0258e8f1d823bf4168804b1d1e3b3c2be80390102078c1108e9f0e920fec5c9400983de3b040258e8f00123be2044c0070cb23b7413c8ef9011209fc2c28ecf00963a3c2be8039010249044c18e0f00ea3c52044cef900963a3c74f8d630e9e08ea003c2790112001c04089c8800f04ac0508007002a249a003c04b1d1e0eb47078ef91d9e15f40408efb011a32ec52c89970e863a7c00385c30eaa10dc1298eaa811b173477d408981120ecc0f7804b0072024a044c08900ea2a6402589031e2902267678ef91dba012c747857d007202047079241066a18dc77e404b9dfa3b3c1ef846908c6012c73d40818102249c040865923423bf476784691cf5020604081ef1df23b3c77e8081004e3bd476080091d1e0d5474f88b71d6e11a473d811105c24cf2004cecf1dfa00fc16883930fce1d0c76e83ad07be0e1c23a8e9f001210f475b4081804e)))) (q (q (ReplayFast.packedGroup 6 0x2e4029804901ea08442a18031004a0042016c0fd01ea0124018800300160864108802d03720d642a186e10a1a00dc5d28421174500de02d80ad001600dc18e80551669016e001800b173e10845d0405583ee0c7437692bd0b962e3201bc0ad001601d45048a05140e276c37481fe805b02b40188051001608641b2807303b200b401b805b08a60c0c6a080550cf2242423788ed0dd2172c13b875f102e1e14352940109e2282a02dc00b142625c451b89bd14064b1c18f878114721d6c48494d704e100de039802d006201a433b402d83b201240188051004a08443e5858d1a821b443698909061a52ec01b802d0766016a034c06908a60c0a034c031001601a4036857102ea2ee418e8b9680db01a40de80ad04321ba40378127147601b4521406f80d201cc0ec83650582300c0188051005e066c037816f02ea1e5c03b85cb16920c7459d40779f3e3d1c2b782a70ece1c34205859c80df01dc51d406980e607641b28c0301fa02b40188051005e0864034819b00de28ec2b8807788de172c4848f9f1e8e0d5c36d88b71e6901ce07e8049099501be00581ed03221cd4398875f0f0250040378b371722172c13b406f83da064439a875f0e5e1f0c39c87310006002c1b68141060201bc4768bb92a764b441dc83fd0bae2eca037c6e900de09dc40d8b4880df1ba41b682570c120bcc7a2406980d2049c17e8a7080d308640348127148501a60ae8157063a0ca43768069147615c4036c5cb257901a63768a010f0e1cdc5fa819708b213740d7850d1731015651d89e313ba2fd44f54031806201461718045804a08940979537008900c6018802f1dd1013e16e85a306ce08f42a98543282100c68f88553233e03d40248025042203f401880510766013c05c81b90346014e27e83ec809f009407e825f003a013c1b2802503020a24036842e80a300bc071812f04f200940188ead001622e2027c4df1cd900c609780fd23e2153c0248025042200dc1d980310172068c0f94037825e0a1c035806905121682018c6db06060d94097828723e2154c8cf802f01ea02b4005895700620a5428981ca806303f412f8025003a00c4363853706e20f6a018c02501fa00740a18e6c805f002c2ee80150d6e2604359807f005e00c40678b7307fe0242018c57f112a13d42eb402f8d6e260403f954b000500b6001800b03be287a013c47b056d00461d98f32801b0094097837b003a24cc16e89e880130024774857f09ea21fa004c2e3000f189c8cc800d004a11b4100812f06f60ccc325801500060d9c37d86e50bee2d04608954a8007001c01280270022000c03b83428007009c09782790006001c004802d1f5500260018025004e38c40048659002200540718ffd005e015c7f48b93066201ba016c003004a38c407180550061001e012846d04020094013800b000e00b46bb80031c62002432c8011002a038c0978ffd005e015c7f480371f5609fc5c9921d0662136201bc003004a009c718805504f2002c003802d01c600c603987190ed231dc7fe40278012004418a802517f60b8ca9b9199001a04bc236833301aa0dec100864b047a0d8497a868b009a124c5a08c11183500260018011002a022c31380310b9a3ffa001c08b0006173401b82c101c6014400480030aee477c027812f04f203240138011062a00c454b8feb287e2a7ca0b88270c5a0bd41b94051801200dc16080030aee004418a808b0016038c5708a991392477c1b481f702ca22d402880530f0e0d7c0e6835b02e501be07a8213002204bc1998083067a0a1c1b383d506c100de0138c7b0432004407a80fd006e30ec19982170d26020c1b04037811a000e0138011002a000c3158f848007004400a80870005009e012800b000e08640088015006e0c6c78a86db004e01544cf857304de00b40718089011e522416082ed0e3e0cdc3f5821c806f000c00580070022005401280e30afa00dc7348e611c2e099c89293030f92099c7c2815b05f6111c3f6403780160fc40034033808e043409e8134802300cc0378025003a025c001800b002201fc1d98029086e00dc01f80071e2a0fc405f89a2807f3ebc06a824101fa011c2c780690a4900dea7b822c802300cc012801d0926004401b8d87258a2a046bc403781162a642e68021004a007404b801101c61c4c16088530cd600ec16385f08067002403d9041000600cc2be803f00de009400e80370022022c00580e300aa55846de807305820c642e68719026e1da40bb80290b121774892407b800600cc2be803f00de009400e80e300f6028402b8487207200a400180330afa01bc012801d012e002ca7b8137000e0b041f8808900760b1c387407b800600cc2be80370022038c193865f2ac24112019c097006e000c008802501c638c40198ffd012a01ec7d54095804a0074037809500522e4c2c980a32792157c2a994f72a6e051a051c0970f7a000a04cc27d0969025604b8ffd065e000c0128e310066007407183b31fd2015c45f8c6080df00dc008808b004a02540bb80991532173403786b70472126a04cc099002202540bb8025006e028c51d834d0a02034c24d86af181e10b2051c011006e01fc03785cd0115026601b8011011641642e692c500fe01ba04ac00b0bba00dc008800b0129025e01b80110016467c04b919f006e0044005809900de) (ReplayFast.packedGroup 6 0x2c045784009805600440188205096e0024961850902fe1b1c26b80f5086a137a004c0ad15c253f40048001062a26cca5a8a1a805700440188001002a14f49cf81870d9600ac021840f09821122015c0310022061c001841715c2000418a800b179252d4aa2400980020c54a8e87870e6e0024522401180060034008802115c2000418a8417142a2f0c0fb84e916a5008620b8bca80230034005802111720042010c031001a008400080650c1e0e340568ae1062a247c50e8bd917ca0594158878717a61cdc1d082f509de29f40ba819280430004032860f17fa035c10287031502143409c81a50355004627f8031000201943078bfd015a035c57082050022008405d85d90dce04ba010d4fd03cd00465fa8af4801b00c4000801500064a9c37f84a913022054006806501ae010c5fe860f0df2031c276863301a6514c0e086091ed20f347bc400d8006105c01892a70952124c0008315142a2e9c37b8034800300cc03f802b005e27440068a4d03da2a7c000800b025600940718ae90dee4b1c3c38737016e00842e680671d923c4c008816a806700ac018caf7005f002c0958421000500b64e889ab139a270c37a871b24d9000607e802b00060d2c01283b3001628f41ca807f001a00b4007809f29760b644b586d9061a220c003800103a900b60128003001600ac51e834b07660e5403f800d0ba204ac1fc80c5008e00b4000842100922a7a000c02b00060d2c006800b0256009400e802b0006108454f8a4d0b9a000425a89d100fe00940718659024e3cd471084871f3d00b6006802b00060d2c01283b3001628f41ca839729fe007412180f312d600b40178305006100be0158025003a00bc1848031873e12d2017c02b004a026400e402d8056000c1a5807f001a002c095836506ce0aa428b830f196e07640c2879101a2072a006c00d0006002c01580d714790036100800b0256009400e802b000604041a58a3d00fe0ecc1cc8029005e0a3c0168115000e108454f85cd00422a7c0068abb06b20d7c081807c805f1084453402b800e00aa016c0f5010500ae102802508da00b4017803b005624cc01892a70b7900c6a2c83e680570b0401d802f005a00ac102812f050e00cc175803113020d6c0a685f6806304bc14386db0582002c07a8dfb049e2e4c4058030806700bc01d802d001600ac01f860113024b14018c8b9004a038c86f8e4f1fa641dc859400180fe0094071911d1ed2395c0008fe4805f009400e802b025e002c14b84ab01ea084c102802f0a92188c21e8815196e156c1d9897900d6027c0c680a706cd00be012801d005612ac07a80ad092600b4018802f172601ac2c9803f126620140c688ef1c36028432d881506b605a2018c003001604bc9bc802f00ba538a017c037045100b6102850d0056084c012802d00c620cc017823f2412164400d402f8e0600ac0168063040a2a0414384e30a1a00944198a790d623fac001800b025600f479983b10e2500b60158a811fd6361c102850d0e06000c012800b06ba01e49028771025e0dec0a28601006204aa015c025045600ac03f8039005a081407a8575008a00bc07a879b006501167db8623087a157c2a985670c9d00be01280e30246386c79784c92ac100ae012802d005e54dc0a581e103b23edc10280030016038c00e812b096e074432c87031eca192c53c8601042e1b742ba8e0917fa1be454c89c9148a109422081270b9a00ac7b78e2100ae3e7a01cc02d008a0094017953703c23edc01c84b703a201c401b4045805a081402f807f01ea04647db800b02560114024c37d07ce173430089430ee901167f580a1005a3edc4df8a9d0c4a2a5a017cfb7038a0c4425b87b0805b0094115802f101600b201cc2050a7a1ac414f40378c022de2016c02d00fe000c012800b003a0ecc09583e706fa111c300803c805b00ec0168003001604bc41a8e08805b00bc01684b7042a081407a80a124d600dc12f800b0256000c01289c9007a13e41198127051e291201bc0f5013a0854023868301360a8c0a4851a805f0814012802f08d900c6799803c805f08142868a811fd61c0c001800b1c12035c5fe86f9005e14240d284410c1d00be012801b0ba2054434b813b0b4100b6012801c80230004709400d92960aac17c40098a06525a003c00901fa2fec0038011004a002c11291f1003a034c1ad835f0a9e154498c86851726062c1d98815165e12ea004c007004a00345c983b31e660022006c00d000e0c5c004400d800e0044017800b01a60d6c097810312421a12003c00d05c62fec003400d80220094108800d009203d407e854314be00b4112812f003a0b7406991c707f20094292809f061200e40fe402d801a03d410880490a860044005802d01a618e2016c011001a297c01780f5042201242a180ad0006002c10c8361092216843e5809f06fa081c19284a7255610843b0875f0f5e1cdc3c28981258e1374096816a801b004452f800d001100460128051002254dc6bb804505ba00b4080820106ca00c461f830a80630094008802d020207ac419803100a2002c10c803709ba04bc00e842d0cee045c24986f10a621f443ad804f10ce091c02c8272809f000c00588f8806f00440178266805b009400881d308d90046108804901ea013c0228211009203d407e8c03005a0cfc1b281b90346)) (q (ReplayFast.packedGroup 5 0x34001851704cd0036023801706ce06dc133400b802e37648d04003800604a2000c0010a9900260018288800f000414d40038aaa000600480010402009400180bb036602e40dc81a301ea04bc13c80c900a60eca001c0010402024a000c00d0f8a0004005812b000e02b4006800308422ba44e88a4d162e1bdc092954915760d6c56d4001801a1a642f0800d14d60044123800b0256001c0568001062a000c210869915d22a7c38b92bb100d004634c8007015a0034000831514d600bc5748a4d100e1e1c39b922b032e2b6c0b68175161e1a546694007800e0094a9b800d00020c54005801f05ae005452e8011071a006c0108009095e04ac2f08667072200b494e80131485006e01284930035005600f80270db600041718007001a005418a8da91992351428981e4804f00240008025003e0b5c00684d3076d007e003836680370edc00440078036001c097923923560034001800b1479001e000812f00360d8417280d505e2001c00680150006002c146801f06760bfc2fb802b004e00241e9803115424ebc51d80330c1245c44808f9480673e5c785818f22e500c60128d772a6e000400a8a25098d00ae000800705ca003425d800d1326009e0008015029e0034001800b1a01007e000812f01aa006c178828d06c20b94003800d002a000c00586fb0662040c5c980090c5a007c33485af0bee1a242e480a51a01007e01283b4803700946bb80010d1604bc23680f1009a0a0c2fe85f9055e15a40038001002a1602006c025001a08aa008c02507660022006c0091fd600340128205003600045fd86ff002a16041d980110156090442c84ec8023009425483b30956205425486ff001604bc4b186e70d0a007c40c8027086100361028093001200ac102850d0a7a00341b383ed085617441b280ad092602cc922843b20da062412385a1027e00c451d80110b9a09d43ae80a1149253444d5403180020c5400592ed138e275c09594b5014100ae012800900be0ecc0008feb0676001c10280150a2a008429b84ab0b0204bc1b2801b255236a44c6869504b62412010c3eb00130024045401180020c540058a8b137229b40fb88070f021d6c55085cf09d209d454282471b510036696800080130034005801111720022008c01115c200340188001062a000c50e802102ca01945fe87870e6e00ac5f28a1d123e18945e9803302fe02ec1484033815a29f44589496805702b450e82050e06143496184dd292e29f2004c01115c200c410280010006105c004870319a2143496184930056019406b8bfd0df22d042d7402b80020c54001800b142a5364aa240098006105c01880250012) (q (ReplayFast.packedGroup 2 0x17cc9bb80031bb20edc1d78061082a0034048800f20b2018400b88f50ff5003ea5d9402801b005ca4e8dd90012008c512400b801207bc1db4009802e52746ec83130969000e2f980190006021400185f30032010437e800900161b1c00e83b302661b6c014886a800701042f98019008e003c37e8705002e) (ReplayFast.packedGroup 0 0x7000a0004001804b0695000600280810001000e0058009002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33078 : (runProg 6 (evenMask 217) (s33078,get4 s33078 0) p33078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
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
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h38 h42 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R (R Z7277 u104 104) u122 122),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R Z4989 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2001,Z5866,Z2001,Z2001⟩,⟨Z2855,(R Z6711 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4192 u20 20) u84 84) u86 86),(R Z7571 u104 104),(R Z189 u76 76)⟩,⟨(R u88 Z1158 88),Z5178,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2229,Z6106,Z2229,Z2229⟩,⟨(R u63 Z3137 63),Z6897,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4484,(R (R (R Z7751 u98 98) u104 104) u116 116),(R Z401 u104 104)⟩,⟨Z1377,(R (R Z5287 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u42 (R u38 Z2366 38) 42),(R Z6292 u122 122),(R u42 (R u38 Z2366 38) 42),(R u42 (R u38 Z2366 38) 42)⟩,⟨(R u127 Z3295 127),(R Z7024 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4815 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5532 u36 36) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),Z6586,(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3615,(R Z7154 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R Z7333 u98 98),(R u65 Z29 65)⟩,⟨(R Z888 u20 20),(R Z5033 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u38 Z2044 38),Z5998,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2952 113),Z6746,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4232 u20 20) u84 84),(R (R Z7645 u98 98) u104 104),(R u65 Z232 65)⟩,⟨Z1238,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1238,Z1238⟩,⟨(R u42 Z2254 42),Z6147,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3199 u30 30),Z6927,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z459,(R Z4588 u36 36),(R (R Z7768 u98 98) u122 122),Z459⟩,⟨Z1404,(R Z5314 u86 86),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6446 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,Z7045,Z3392,Z3392⟩⟩,⟨⟨Z704,Z4889,Z704,Z704⟩,⟨Z1809,(R Z5660 u96 96),Z1809,Z1809⟩,⟨(R (R Z2673 u20 20) u36 36),Z6622,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3680,(R (R Z7171 u116 116) u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4040,(R (R Z7380 u104 104) u116 116),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R (R Z5061 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2135,Z6038,Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6791,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4274 u36 36) u86 86),(R (R Z7670 u104 104) u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1288,(R (R Z5234 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2326,Z6174,Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R Z6975 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4700,(R Z7814 u122 122),(R u15 Z518 15)⟩,⟨Z1464,(R (R Z5352 u86 86) u96 96),Z1464,Z1464⟩,⟨(R Z2504 u104 104),(R Z6536 u98 98),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3465,(R Z7100 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,(R Z5751 u96 96),Z1912,Z1912⟩,⟨Z2753,(R (R Z6651 u104 104) u122 122),Z2753,Z2753⟩,⟨Z3730,(R Z7217 u98 98),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4112 u76 76),(R Z7451 u98 98),(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),Z5124,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2152 42),Z6080,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3087,Z6858,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z346 79),Z4356,(R Z7687 u122 122),(R u79 Z346 79)⟩,⟨Z1322,(R (R (R (R Z5258 u20 20) u36 36) u84 84) u96 96),Z1322,Z1322⟩,⟨(R u38 Z2350 38),Z6218,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3261 127),Z7007,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z585,(R Z4758 u36 36),(R (R Z7832 u104 104) u122 122),Z585⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z5393 u86 86),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u113 Z2535 113),(R Z6556 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3533,(R Z7131 u98 98),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4946 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1935 38),(R Z5786 u36 36),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6678 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3773,(R Z7253 u98 98),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3863,Z7283,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4999 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2019,Z5872,Z2019,Z2019⟩,⟨Z2871,Z6716,Z2871,Z2871⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4202 u20 20) u84 84),(R (R Z7590 u98 98) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨Z1168,Z5188,Z1168,Z1168⟩,⟨Z2236,Z6124,Z2236,Z2236⟩,⟨(R u127 Z3153 127),(R Z6907 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4504,(R Z7755 u98 98),(R u1 Z424 1)⟩,⟨Z1387,(R (R Z5299 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2378,(R Z6311 u98 98),Z2378,Z2378⟩,⟨Z3317,(R Z7028 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4849 u36 36) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5547 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6594,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,Z7158,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3976 u76 76),Z7339,(R u65 Z34 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5046 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2055 u36 36),Z6007,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2958 113),Z6752,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4240 u20 20) u84 84),(R (R Z7649 u98 98) u116 116),(R u65 Z239 65)⟩,⟨Z1262,(R (R Z5209 u20 20) u84 84),Z1262,Z1262⟩,⟨(R Z2267 u36 36),Z6154,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R Z3203 u30 30),Z6937,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z473,Z4636,(R Z7797 u104 104),Z473⟩,⟨Z1413,(R Z5328 u86 86),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6455 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3434,Z7051,Z3434,Z3434⟩⟩,⟨⟨Z708,Z4900,Z708,Z708⟩,⟨Z1815,(R (R Z5713 u36 36) u96 96),Z1815,Z1815⟩,⟨(R u49 Z2713 49),(R Z6628 u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3690,Z7179,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4058 u76 76) u86 86),Z7390,(R u65 Z67 65)⟩,⟨Z1025,(R (R Z5067 u20 20) u84 84),Z1025,Z1025⟩,⟨(R u42 Z2140 42),Z6056,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3050 127),(R Z6822 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,(R Z4296 u86 86),Z7674,Z300⟩,⟨Z1296,(R (R Z5239 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2330,(R Z6194 u98 98),Z2330,Z2330⟩,⟨(R u127 Z3249 127),Z6980,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4720,(R Z7819 u104 104),(R u79 Z551 79)⟩,⟨(R u94 Z1479 94),(R (R Z5368 u86 86) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2514 49),(R (R Z6541 u98 98) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3493,(R Z7106 u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1922 u102 102),(R Z5766 u36 36),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2767 38),Z6660,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3739,(R Z7226 u122 122),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4124 u20 20) u84 84),(R Z7470 u104 104),(R u65 Z129 65)⟩,⟨Z1082,(R Z5142 u96 96),Z1082,Z1082⟩,⟨(R u42 Z2156 42),Z6087,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3107,(R Z6867 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z366,Z4400,(R Z7739 u98 98),Z366⟩,⟨(R u94 Z1331 94),(R (R (R Z5264 u20 20) u84 84) u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u42 Z2354 42),(R Z6230 u122 122),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3266 63),Z7011,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z590,(R (R Z4771 u20 20) u84 84),Z7838,Z590⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5410 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6562 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3557,(R Z7135 u98 98),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4950 u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1939 38),Z5828,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2814 63),(R Z6688 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3799,(R Z7258 u104 104),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R Z7289 u122 122),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5010 u76 76) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2028 u104 104),Z5962,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2884 u24 24),Z6726,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4212 u20 20) u84 84) u96 96),(R Z7616 u104 104),(R u1 Z201 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R Z5194 u20 20) u84 84) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2241,Z6134,Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6912,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4548 u96 96),(R Z7759 u98 98),(R u65 Z440 65)⟩,⟨Z1392,(R (R Z5305 u20 20) u84 84),Z1392,Z1392⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6346 u122 122),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3325,(R Z7033 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R Z692 u30 30),(R Z4857 u96 96),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1788 u36 36),(R Z5605 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6604 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3645,(R Z7162 u122 122),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R (R Z7355 u98 98) u104 104),(R u1 Z38 1)⟩,⟨(R Z939 u20 20),(R Z5052 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u42 Z2087 42),(R Z6026 u122 122),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u42 Z2977 42),(R Z6757 u104 104),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z261,(R (R Z4248 u20 20) u84 84),(R Z7657 u116 116),Z261⟩,⟨Z1273,(R (R Z5218 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2285,(R Z6159 u116 116),Z2285,Z2285⟩,⟨Z3217,(R Z6943 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z502,Z4648,(R Z7801 u104 104),Z502⟩,⟨Z1424,(R Z5336 u86 86),Z1424,Z1424⟩,⟨Z2477,Z6474,Z2477,Z2477⟩,⟨Z3452,(R Z7061 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4910 u76 76) u96 96),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5728 u96 96),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2731 113),(R Z6636 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3697,(R Z7192 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4080 u76 76) u96 96),Z7425,(R u1 Z89 1)⟩,⟨Z1045,(R (R Z5071 u20 20) u84 84),Z1045,Z1045⟩,⟨(R u42 Z2144 42),Z6067,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3061 127),(R Z6828 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4308 u86 86),Z7678,(R u79 Z328 79)⟩,⟨Z1303,(R (R Z5246 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2341,Z6203,Z2341,Z2341⟩,⟨(R u127 Z3253 127),(R Z6995 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4734 u20 20) u76 76) u84 84),(R (R Z7824 u104 104) u116 116),(R Z562 u76 76)⟩,⟨(R u94 Z1483 94),(R (R Z5372 u86 86) u96 96),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2526 113),(R Z6546 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3500,Z7113,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1927 38),(R Z5777 u36 36),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2775,Z6666,Z2775,Z2775⟩,⟨Z3759,(R Z7235 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4160,(R Z7476 u116 116),(R Z162 u20 20)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5147 u96 96),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2212,Z6094,Z2212,Z2212⟩,⟨(R Z3120 u122 122),Z6884,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z378 u24 24),Z4438,(R Z7743 u98 98),(R Z378 u24 24)⟩,⟨Z1344,(R (R (R Z5269 u20 20) u36 36) u84 84),Z1344,Z1344⟩,⟨Z2358,(R Z6256 u98 98),Z2358,Z2358⟩,⟨(R u63 Z3270 63),(R Z7015 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4780 u20 20) u84 84),(R Z7843 u116 116),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5415 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z6567 u98 98) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3575,(R Z7144 u122 122),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z761 15),(R Z4966 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1943 38),Z5853,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2837 127),(R Z6698 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3826,(R Z7269 u116 116),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,Z7295,(R u65 Z25 65)⟩,⟨Z864,(R (R Z5017 u36 36) u76 76),Z864,Z864⟩,⟨(R u38 Z2034 38),(R Z5990 u98 98),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2912,Z6736,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4216 u20 20) u36 36) u84 84),(R (R Z7631 u116 116) u122 122),(R u65 Z221 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u42 Z2246 42),(R Z6142 u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3177,Z6917,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),(R Z4576 u36 36),(R Z7764 u98 98),(R u65 Z449 65)⟩,⟨Z1397,(R (R Z5310 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2401,Z6414,Z2401,Z2401⟩,⟨Z3351,Z7038,Z3351,Z3351⟩⟩,⟨⟨(R Z696 u30 30),(R Z4864 u36 36),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1798,Z5645,Z1798,Z1798⟩,⟨(R Z2669 u20 20),Z6612,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3661,(R Z7166 u122 122),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4018,(R Z7363 u104 104),(R u1 Z42 1)⟩,⟨Z961,(R Z5056 u76 76),Z961,Z961⟩,⟨(R Z2130 u106 106),Z6032,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u42 Z2984 42),(R Z6783 u98 98),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z275,(R Z4267 u86 86),Z7665,Z275⟩,⟨Z1283,(R (R Z5227 u20 20) u84 84),Z1283,Z1283⟩,⟨(R Z2293 u76 76),Z6164,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3224 u122 122),(R Z6970 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4688,(R Z7807 u122 122),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5346 u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2493,(R Z6490 u122 122),Z2493,Z2493⟩,⟨Z3458,Z7070,Z3458,Z3458⟩⟩,⟨⟨(R u94 Z717 94),(R Z4918 u76 76),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1871,(R Z5744 u96 96),Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z6646 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3718,Z7197,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4100 u76 76),Z7432,(R u1 Z104 1)⟩,⟨Z1063,(R Z5087 u86 86),Z1063,Z1063⟩,⟨(R u42 Z2148 42),Z6072,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3071,(R (R Z6847 u98 98) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R Z4332 u36 36),(R Z7682 u116 116),(R u79 Z340 79)⟩,⟨Z1316,(R (R Z5253 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2345,Z6210,Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R Z6999 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,(R Z4747 u76 76),(R Z7828 u104 104),Z579⟩,⟨(R u94 Z1532 94),(R (R Z5378 u36 36) u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2530 113),(R Z6551 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3521,(R Z7117 u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4938 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1931 38),(R Z5782 u36 36),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2801 u86 86),(R Z6671 u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3763,(R Z7249 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4180,Z7484,(R (R Z167 u20 20) u36 36)⟩,⟨Z1129,(R Z5154 u36 36),Z1129,Z1129⟩,⟨Z2219,(R Z6099 u122 122),Z2219,Z2219⟩,⟨Z3124,Z6893,Z3124,Z3124⟩⟩,⟨⟨Z390,Z4456,(R (R Z7747 u98 98) u122 122),Z390⟩,⟨Z1370,(R (R (R Z5274 u20 20) u36 36) u84 84),Z1370,Z1370⟩,⟨(R u38 Z2362 38),Z6276,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3274 63),(R (R Z7019 u104 104) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4789 u36 36) u86 86),(R Z7851 u122 122),(R u79 Z645 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5439,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),(R Z6576 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3589,Z7150,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z765 15),(R Z4977 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,Z5858,Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z6703 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3831,(R Z7273 u104 104),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,Z7279,(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z4990 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2002,Z5868,Z2002,Z2002⟩,⟨Z2859,(R Z6712 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4194 u20 20) u84 84),Z7573,(R Z190 u84 84)⟩,⟨(R u88 Z1159 88),Z5183,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2230,Z6110,Z2230,Z2230⟩,⟨(R u63 Z3140 63),Z6899,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,Z4492,(R (R Z7752 u98 98) u104 104),Z406⟩,⟨Z1381,(R (R Z5288 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u42 Z2367 42),Z6298,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3296 127),Z7025,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4827 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5538 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z6587,Z2594,Z2594⟩,⟨Z3616,(R (R Z7155 u104 104) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,Z7334,(R u65 Z30 65)⟩,⟨Z889,(R Z5042 u76 76),Z889,Z889⟩,⟨(R u38 Z2045 38),Z5999,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2953 113),(R Z6747 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4234 u20 20) u84 84),(R Z7646 u98 98),(R u65 Z233 65)⟩,⟨Z1247,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1247,Z1247⟩,⟨(R u42 Z2255 42),Z6148,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3200 u30 30),Z6930,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u42 Z463 42),Z4628,(R Z7778 u104 104),(R u42 Z463 42)⟩,⟨Z1406,(R Z5315 u86 86),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6447 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3395,(R Z7046 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u94 Z705 94),Z4894,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1812,Z5704,Z1812,Z1812⟩,⟨Z2700,Z6623,Z2700,Z2700⟩,⟨Z3683,(R Z7172 u122 122),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R Z7381 u104 104),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5062 u20 20) u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2137 42),Z6040,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3037 63),(R Z6817 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4276 u36 36) u86 86),(R Z7671 u104 104),(R (R Z297 u86 86) u102 102)⟩,⟨Z1290,(R (R Z5235 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2327,Z6182,Z2327,Z2327⟩,⟨(R u63 Z3238 63),Z6977,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4708,(R Z7815 u116 116),(R u15 Z519 15)⟩,⟨(R Z1470 u30 30),(R (R (R Z5363 u36 36) u86 86) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2505 u104 104),(R Z6538 u98 98),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3488,Z7101,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1918 u102 102),(R Z5763 u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2756 38),(R (R Z6652 u104 104) u122 122),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3733,Z7219,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4116 u76 76),(R Z7458 u116 116),(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),Z5125,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2153 42),Z6082,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3091,Z6861,Z3091,Z3091⟩⟩,⟨⟨Z353,Z4360,(R Z7733 u98 98),Z353⟩,⟨(R u94 Z1325 94),(R (R (R Z5260 u20 20) u84 84) u96 96),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2351,Z6219,Z2351,Z2351⟩,⟨(R u127 Z3263 127),(R Z7008 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z587,Z4767,Z7833,Z587⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5396 u86 86),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2536 113),(R (R Z6558 u98 98) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,(R Z7132 u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4947 u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1936 38),(R Z5787 u36 36),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2806,(R Z6679 u116 116),Z2806,Z2806⟩,⟨Z3774,(R (R Z7254 u98 98) u116 116),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7285,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5007 u76 76) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2024 u104 104),(R Z5915 u98 98),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2876,Z6719,Z2876,Z2876⟩⟩,⟨⟨Z194,(R (R Z4204 u20 20) u84 84),(R (R Z7596 u98 98) u122 122),Z194⟩,⟨Z1171,Z5191,Z1171,Z1171⟩,⟨Z2237,(R Z6130 u98 98),Z2237,Z2237⟩,⟨(R u127 Z3154 127),Z6908,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4512,(R (R Z7756 u98 98) u116 116),(R u1 Z426 1)⟩,⟨Z1388,(R (R Z5301 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2384,(R Z6322 u104 104),Z2384,Z2384⟩,⟨Z3318,Z7029,Z3318,Z3318⟩⟩,⟨⟨Z669,(R Z4851 u96 96),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5572,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6598 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,Z7159,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3980,Z7341,Z35⟩,⟨(R Z915 u86 86),(R Z5047 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2083,Z6012,Z2083,Z2083⟩,⟨(R Z2961 u122 122),(R Z6754 u98 98),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z244,(R (R Z4242 u20 20) u84 84),(R Z7650 u98 98),Z244⟩,⟨Z1264,(R (R Z5210 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2273,Z6155,Z2273,Z2273⟩,⟨Z3211,(R Z6939 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u42 Z475 42),Z4640,(R Z7798 u104 104),(R u42 Z475 42)⟩,⟨(R Z1416 u20 20),(R (R Z5329 u86 86) u96 96),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2454,Z6458,Z2454,Z2454⟩,⟨Z3437,(R Z7052 u122 122),Z3437,Z3437⟩⟩,⟨⟨(R u94 Z709 94),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1817,(R (R Z5714 u36 36) u96 96),Z1817,Z1817⟩,⟨(R u49 Z2718 49),(R Z6631 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3691,(R Z7181 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4060 u76 76) u86 86),(R Z7395 u116 116),(R u65 Z69 65)⟩,⟨Z1027,(R (R Z5068 u20 20) u84 84),Z1027,Z1027⟩,⟨(R u42 Z2141 42),(R Z6062 u98 98),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3051 127),Z6824,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4298 u86 86),(R Z7675 u116 116),(R u15 Z308 15)⟩,⟨Z1297,(R (R Z5243 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2338,(R Z6195 u98 98),Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R Z6981 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4724,(R Z7821 u104 104),(R u79 Z555 79)⟩,⟨(R u94 Z1480 94),(R (R Z5369 u86 86) u96 96),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2515 49),(R (R Z6542 u98 98) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R Z7108 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1923,(R Z5767 u36 36),Z1923,Z1923⟩,⟨Z2768,(R Z6662 u116 116),Z2768,Z2768⟩,⟨Z3741,(R Z7228 u98 98),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4127 u86 86),(R (R Z7471 u104 104) u116 116),(R u65 Z130 65)⟩,⟨Z1083,(R Z5144 u96 96),Z1083,Z1083⟩,⟨Z2189,Z6088,Z2189,Z2189⟩,⟨Z3116,(R (R Z6868 u104 104) u122 122),Z3116,Z3116⟩⟩,⟨⟨(R Z374 u24 24),Z4408,(R (R Z7740 u98 98) u122 122),(R Z374 u24 24)⟩,⟨(R Z1338 u122 122),(R (R (R Z5265 u20 20) u84 84) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u42 Z2355 42),(R Z6232 u122 122),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3267 63),Z7012,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z591,(R (R (R Z4773 u20 20) u84 84) u96 96),(R Z7839 u122 122),Z591⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5412 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R Z6563 u98 98),Z2541,Z2541⟩,⟨Z3560,(R (R Z7136 u98 98) u122 122),Z3560,Z3560⟩⟩,⟨⟨Z758,(R (R Z4951 u76 76) u86 86),Z758,Z758⟩,⟨(R u38 Z1940 38),Z5833,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2815 63),(R Z6691 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3800,(R Z7262 u116 116),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R Z7290 u116 116),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5011 u76 76) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z5970,Z2029,Z2029⟩,⟨(R u88 Z2889 88),Z6729,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4213 u20 20) u36 36) u84 84),(R (R Z7617 u104 104) u122 122),(R u1 Z206 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R (R Z5195 u20 20) u84 84) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2242,Z6138,Z2242,Z2242⟩,⟨(R u127 Z3165 127),Z6913,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4560 u36 36),(R Z7761 u98 98),(R u65 Z441 65)⟩,⟨Z1393,(R (R Z5307 u20 20) u84 84),Z1393,Z1393⟩,⟨(R Z2397 u106 106),Z6402,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3333,(R Z7034 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z693,(R Z4858 u96 96),Z693,Z693⟩,⟨(R Z1789 u36 36),(R Z5606 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),Z6607,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3647,Z7163,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3996,(R Z7356 u98 98),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R Z5053 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2109,(R Z6028 u122 122),Z2109,Z2109⟩,⟨Z2978,Z6762,Z2978,Z2978⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4250 u20 20) u84 84),Z7658,(R u38 Z262 38)⟩,⟨Z1274,(R (R Z5222 u20 20) u84 84),Z1274,Z1274⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6160 u116 116),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u94 Z3218 94),Z6944,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z506 u76 76),Z4676,(R (R Z7802 u104 104) u122 122),(R Z506 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5339 u86 86),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2478,Z6476,Z2478,Z2478⟩,⟨Z3454,Z7062,Z3454,Z3454⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4911 u36 36) u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5729 u96 96),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2732 113),(R Z6638 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3699,Z7193,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4084 u36 36) u76 76),(R Z7427 u104 104),(R u1 Z90 1)⟩,⟨Z1046,(R (R Z5072 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u42 Z2145 42),Z6068,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3062 127),(R (R Z6841 u98 98) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4312 u86 86),(R Z7679 u116 116),(R u79 Z331 79)⟩,⟨Z1304,(R (R (R Z5247 u20 20) u84 84) u96 96),Z1304,Z1304⟩,⟨Z2342,Z6204,Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R Z6996 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z567,(R Z4737 u76 76),(R Z7825 u104 104),Z567⟩,⟨Z1490,(R (R Z5374 u36 36) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z6547 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,Z7114,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1928 38),(R Z5778 u36 36),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2781,Z6667,Z2781,Z2781⟩,⟨Z3760,Z7236,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4168,Z7477,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5149 u36 36),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2214,Z6095,Z2214,Z2214⟩,⟨(R (R Z3121 u116 116) u122 122),Z6886,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z379 u24 24),Z4440,(R Z7744 u98 98),(R Z379 u24 24)⟩,⟨Z1345,(R (R (R Z5271 u20 20) u36 36) u84 84),Z1345,Z1345⟩,⟨(R u42 (R u38 Z2359 38) 42),Z6262,(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,⟨(R u63 Z3271 63),(R Z7016 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4782 u20 20) u84 84),Z7844,(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5417 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R (R Z6568 u98 98) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3581,(R Z7145 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4968 u76 76) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1944 38),Z5854,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2840 127),(R Z6699 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3828,Z7270,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,Z7298,(R u65 Z26 65)⟩,⟨(R Z885 u20 20),(R (R Z5019 u36 36) u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2038,(R Z5991 u98 98),Z2038,Z2038⟩,⟨(R u49 Z2920 49),(R Z6738 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4222 u20 20) u84 84),(R Z7632 u122 122),(R u65 Z225 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z5200 u20 20) u84 84) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2248,(R Z6143 u104 104),Z2248,Z2248⟩,⟨Z3182,Z6920,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z450 65),(R Z4580 u36 36),(R (R Z7765 u98 98) u122 122),(R u65 Z450 65)⟩,⟨Z1398,(R (R Z5311 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6438 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,Z7041,Z3352,Z3352⟩⟩,⟨⟨(R Z697 u30 30),(R Z4865 u36 36),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1799,Z5647,Z1799,Z1799⟩,⟨(R (R Z2670 u20 20) u36 36),Z6615,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3663,(R Z7167 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4028,Z7368,(R u1 Z43 1)⟩,⟨Z962,(R (R (R Z5057 u20 20) u84 84) u86 86),Z962,Z962⟩,⟨(R Z2131 u106 106),Z6034,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2987,Z6784,Z2987,Z2987⟩⟩,⟨⟨Z284,(R Z4268 u86 86),(R Z7667 u104 104),Z284⟩,⟨Z1285,(R (R Z5231 u20 20) u84 84),Z1285,Z1285⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6166 u122 122),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3232 63),(R Z6972 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4692,Z7810,(R Z510 u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5347 u86 86),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2501 u104 104),(R Z6492 u122 122),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3460,Z7080,Z3460,Z3460⟩⟩,⟨⟨Z719,(R Z4919 u76 76),Z719,Z719⟩,⟨(R u38 Z1873 38),(R Z5747 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2743 113),(R Z6647 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,Z7198,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4104 u76 76),(R Z7433 u122 122),(R u65 Z115 65)⟩,⟨Z1064,Z5089,Z1064,Z1064⟩,⟨(R u42 Z2149 42),(R Z6075 u104 104),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3080,(R Z6849 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z341 79),Z4340,Z7683,(R u79 Z341 79)⟩,⟨Z1317,(R (R Z5254 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2347,Z6211,Z2347,Z2347⟩,⟨(R u127 Z3258 127),(R (R Z7000 u98 98) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z580,(R Z4749 u76 76),(R (R Z7829 u104 104) u122 122),Z580⟩,⟨(R u94 Z1533 94),(R (R Z5379 u36 36) u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2531 113),(R Z6552 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3528,(R Z7128 u98 98),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4940 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1932 38),(R Z5783 u36 36),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6672 u122 122),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3764,(R (R Z7250 u98 98) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z174,Z4188,(R Z7486 u116 116),Z174⟩,⟨(R Z1153 u24 24),(R Z5155 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2223,(R Z6100 u122 122),Z2223,Z2223⟩,⟨(R u63 Z3126 63),(R Z6894 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4460,(R (R Z7748 u98 98) u104 104),(R u88 Z391 88)⟩,⟨Z1371,(R (R (R Z5275 u20 20) u36 36) u84 84),Z1371,Z1371⟩,⟨(R u38 Z2363 38),Z6278,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3291 127),(R Z7020 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4791 u86 86),(R (R Z7852 u116 116) u122 122),(R u79 Z646 79)⟩,⟨(R Z1629 u30 30),(R Z5460 u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2550 49),Z6578,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3591,(R Z7151 u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4980 u76 76) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1978,Z5860,Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R (R Z6706 u116 116) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3832,(R Z7274 u104 104),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R Z7280 u116 116),(R u1 Z6 1)⟩,⟨(R u79 Z793 79),(R (R Z4991 u76 76) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,Z5869,Z2015,Z2015⟩,⟨Z2860,Z6713,Z2860,Z2860⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4196 u20 20) u84 84),Z7576,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),Z5184,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2231,Z6118,Z2231,Z2231⟩,⟨(R u127 Z3151 127),(R Z6900 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4496,(R (R (R Z7753 u98 98) u104 104) u122 122),(R u1 Z414 1)⟩,⟨Z1382,(R (R Z5289 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u38 Z2368 38),Z6302,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3298 127),(R Z7026 u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4836,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5539 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z6588,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3617,(R Z7156 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7336 u104 104),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5043 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u38 Z2046 38),Z6000,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2955 113),Z6749,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4236 u20 20) u84 84),(R Z7647 u98 98),(R u65 Z237 65)⟩,⟨Z1259,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1259,Z1259⟩,⟨(R u42 Z2258 42),Z6150,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3201 u30 30),Z6934,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z471,Z4630,(R Z7780 u104 104),Z471⟩,⟨Z1407,(R (R Z5316 u86 86) u96 96),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6448 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,Z7047,Z3397,Z3397⟩⟩,⟨⟨Z706,Z4897,Z706,Z706⟩,⟨Z1813,Z5706,Z1813,Z1813⟩,⟨(R u49 Z2706 49),Z6624,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3684,Z7176,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4054 u20 20) u76 76) u84 84),(R (R Z7382 u104 104) u122 122),(R u65 Z64 65)⟩,⟨Z969,(R (R (R Z5063 u20 20) u36 36) u84 84),Z969,Z969⟩,⟨(R u42 Z2138 42),Z6042,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3045 127),(R Z6819 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4282 u86 86),(R (R Z7672 u104 104) u122 122),(R (R Z298 u86 86) u102 102)⟩,⟨Z1291,(R (R (R Z5236 u20 20) u84 84) u96 96),Z1291,Z1291⟩,⟨Z2328,Z6184,Z2328,Z2328⟩,⟨(R u63 Z3247 63),Z6978,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4712,(R Z7817 u122 122),(R u15 Z531 15)⟩,⟨(R Z1471 u30 30),(R (R Z5365 u86 86) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2509 49),(R Z6539 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3489,(R Z7104 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),(R Z5764 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2763 38),Z6656,(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3735,(R Z7220 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4120 u76 76),Z7459,(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),Z5126,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2154 42),Z6083,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3094,(R Z6864 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z354,Z4368,(R (R Z7734 u98 98) u104 104),Z354⟩,⟨(R u94 Z1326 94),(R (R (R Z5262 u20 20) u84 84) u96 96),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2352,(R Z6222 u116 116),Z2352,Z2352⟩,⟨Z3264,(R Z7009 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z588,(R (R (R Z4768 u20 20) u84 84) u86 86),Z7835,Z588⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5404 u86 86),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2537 113),(R (R Z6559 u98 98) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3553,(R Z7133 u98 98),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4948 u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1937 38),(R Z5788 u36 36),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2808 63),Z6682,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3793,(R Z7255 u98 98),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R Z7287 u116 116),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5008 u76 76) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2025 u104 104),(R Z5943 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2881 u24 24),(R Z6721 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4208 u20 20) u84 84),(R Z7604 u122 122),(R u1 Z199 1)⟩,⟨Z1181,Z5192,Z1181,Z1181⟩,⟨Z2238,(R Z6131 u98 98),Z2238,Z2238⟩,⟨(R u127 Z3162 127),Z6909,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4522 u96 96),(R Z7757 u98 98),(R u65 Z434 65)⟩,⟨Z1389,(R (R Z5302 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2390,Z6334,Z2390,Z2390⟩,⟨Z3320,(R Z7030 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z671,(R Z4854 u96 96),Z671,Z671⟩,⟨Z1765,Z5595,Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R Z6600 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3642,(R Z7160 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3982 u20 20) u84 84),(R Z7342 u122 122),(R u1 Z36 1)⟩,⟨Z917,(R Z5050 u76 76),Z917,Z917⟩,⟨(R u42 Z2084 42),Z6014,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u42 Z2968 42),Z6755,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z247,(R (R Z4244 u20 20) u84 84),(R (R Z7651 u98 98) u122 122),Z247⟩,⟨Z1265,(R (R (R Z5211 u20 20) u84 84) u96 96),Z1265,Z1265⟩,⟨Z2274,Z6156,Z2274,Z2274⟩,⟨(R u94 Z3212 94),Z6941,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u42 Z478 42),Z4642,(R Z7799 u104 104),(R u42 Z478 42)⟩,⟨(R Z1418 u20 20),(R (R Z5330 u36 36) u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2475,Z6464,Z2475,Z2475⟩,⟨Z3439,Z7056,Z3439,Z3439⟩⟩,⟨⟨Z710,(R Z4907 u76 76),Z710,Z710⟩,⟨Z1853,(R (R Z5715 u36 36) u96 96),Z1853,Z1853⟩,⟨(R u49 Z2719 49),(R Z6632 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3694,Z7186,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4072 u76 76),(R Z7422 u122 122),(R Z87 u98 98)⟩,⟨Z1037,(R (R Z5069 u20 20) u84 84),Z1037,Z1037⟩,⟨(R u42 Z2142 42),(R Z6063 u98 98),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3056 127),Z6825,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4300 u86 86),Z7676,(R u15 Z309 15)⟩,⟨Z1298,(R (R Z5244 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2339,(R Z6196 u98 98),Z2339,Z2339⟩,⟨(R u127 Z3251 127),(R Z6993 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4728,(R (R Z7822 u104 104) u122 122),(R u79 Z556 79)⟩,⟨(R u94 Z1481 94),(R (R Z5370 u86 86) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2524 49),(R (R Z6543 u98 98) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,(R Z7111 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1925 38),(R Z5774 u36 36),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2769 38),(R Z6663 u116 116),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3756,(R Z7231 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z139,Z4140,(R Z7472 u104 104),Z139⟩,⟨Z1086,(R Z5145 u96 96),Z1086,Z1086⟩,⟨Z2210,(R Z6090 u116 116),Z2210,Z2210⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6873 u122 122),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z376 u24 24),Z4420,(R (R Z7741 u98 98) u104 104),(R Z376 u24 24)⟩,⟨Z1341,(R (R (R Z5266 u20 20) u84 84) u96 96),Z1341,Z1341⟩,⟨(R u38 Z2356 38),(R Z6254 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3268 63),(R Z7013 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,(R (R (R Z4774 u20 20) u36 36) u84 84),(R (R Z7841 u116 116) u122 122),Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5413 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6564 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3561,Z7139,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z759 15),(R Z4953 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1941 38),Z5834,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2826 63),Z6694,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3813,Z7263,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R (R Z7291 u116 116) u122 122),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5013 u36 36) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2032 38),Z5978,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u88 Z2900 88),Z6731,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4214 u20 20) u36 36) u84 84),(R Z7622 u122 122),(R u1 Z211 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u42 Z2243 42),Z6139,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3166 127),(R Z6914 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4568 u36 36),(R (R Z7762 u98 98) u122 122),(R u65 Z446 65)⟩,⟨Z1394,(R (R Z5308 u20 20) u84 84),Z1394,Z1394⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6410 u98 98),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3335,(R (R Z7035 u116 116) u122 122),Z3335,Z3335⟩⟩,⟨⟨(R Z694 u30 30),(R Z4860 u36 36),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1796,Z5643,Z1796,Z1796⟩,⟨(R Z2645 u116 116),Z6608,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3649,(R Z7164 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4000,(R Z7360 u98 98),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R Z5054 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2121,Z6030,Z2121,Z2121⟩,⟨Z2980,(R Z6763 u122 122),Z2980,Z2980⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4252 u20 20) u84 84),(R Z7660 u104 104),(R u38 Z263 38)⟩,⟨Z1280,(R (R (R Z5224 u20 20) u84 84) u96 96),Z1280,Z1280⟩,⟨(R (R Z2291 u76 76) u106 106),Z6162,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u94 Z3219 94),(R Z6961 u98 98),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4680,Z7803,(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5340 u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2479,(R Z6482 u116 116),Z2479,Z2479⟩,⟨Z3455,Z7066,Z3455,Z3455⟩⟩,⟨⟨Z715,(R Z4916 u76 76),Z715,Z715⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5730 u96 96),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2733 113),(R Z6639 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3703,Z7194,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4092 u76 76),Z7429,(R u1 Z91 1)⟩,⟨Z1048,(R (R Z5077 u86 86) u96 96),Z1048,Z1048⟩,⟨(R u42 Z2146 42),Z6070,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3063 127),(R Z6842 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4316,Z7680,(R u79 Z334 79)⟩,⟨Z1308,(R (R (R Z5248 u20 20) u36 36) u84 84),Z1308,Z1308⟩,⟨Z2343,(R Z6206 u104 104),Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R Z6997 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z573,(R Z4738 u76 76),(R (R Z7826 u104 104) u122 122),Z573⟩,⟨Z1493,(R (R Z5376 u36 36) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2528 113),(R Z6548 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,(R Z7115 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1929 38),(R Z5779 u36 36),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2790,Z6668,Z2790,Z2790⟩,⟨Z3761,(R Z7237 u122 122),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4172,Z7479,(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5152 u36 36),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2217,Z6096,Z2217,Z2217⟩,⟨(R Z3122 u116 116),Z6889,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u88 Z382 88),Z4448,(R (R Z7745 u98 98) u116 116),(R u88 Z382 88)⟩,⟨Z1364,(R (R (R Z5272 u20 20) u36 36) u84 84),Z1364,Z1364⟩,⟨(R u42 Z2360 42),(R Z6266 u104 104),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3272 63),(R Z7017 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4783 u20 20) u84 84),(R Z7845 u122 122),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5432 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6571,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3582,Z7146,Z3582,Z3582⟩⟩,⟨⟨(R u15 Z763 15),(R Z4975 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1948 38),Z5855,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2841 127),(R Z6700 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3829,(R Z7271 u122 122),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,Z7305,(R u65 Z27 65)⟩,⟨(R Z886 u20 20),(R (R Z5020 u36 36) u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2039,(R Z5992 u98 98),Z2039,Z2039⟩,⟨(R u49 Z2921 49),(R Z6741 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4224 u20 20) u84 84),(R Z7643 u98 98),(R u65 Z226 65)⟩,⟨Z1235,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1235,Z1235⟩,⟨Z2249,(R Z6144 u104 104),Z2249,Z2249⟩,⟨Z3194,(R Z6922 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z452 65),(R Z4584 u36 36),(R (R Z7766 u98 98) u116 116),(R u65 Z452 65)⟩,⟨Z1400,(R (R Z5312 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6442,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R Z7043 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z702,(R Z4867 u36 36),Z702,Z702⟩,⟨Z1800,Z5650,Z1800,Z1800⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6618 u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3672,(R Z7169 u122 122),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4032,(R Z7370 u104 104),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R (R Z5058 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2133 u106 106),Z6035,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3018,Z6785,Z3018,Z3018⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4270 u86 86) u96 96),(R Z7668 u104 104),(R Z294 u86 86)⟩,⟨Z1286,(R (R Z5232 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2318,(R Z6167 u122 122),Z2318,Z2318⟩,⟨(R u63 Z3233 63),Z6973,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4694,(R Z7811 u122 122),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5348 u86 86),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R Z2502 u104 104),(R Z6534 u98 98),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3462,Z7095,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z726 15),(R Z4920 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1874 38),(R Z5748 u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2744 113),(R Z6648 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3721,(R Z7199 u116 116),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4107 u76 76),(R (R Z7446 u98 98) u104 104),(R u65 Z116 65)⟩,⟨Z1065,(R Z5104 u96 96),Z1065,Z1065⟩,⟨(R u42 Z2150 42),(R Z6076 u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3085,Z6854,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z343 79),Z4348,(R Z7684 u122 122),(R u79 Z343 79)⟩,⟨(R u94 Z1319 94),(R (R Z5255 u20 20) u84 84),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2348,Z6212,Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R Z7002 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z581,(R (R Z4751 u20 20) u84 84),(R (R Z7830 u104 104) u116 116),Z581⟩,⟨(R u94 Z1536 94),(R (R Z5380 u36 36) u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2532 113),(R Z6554 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3530,(R Z7129 u98 98),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1933 38),(R Z5784 u36 36),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6674,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3765,(R Z7251 u98 98),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z180,(R (R (R Z4190 u20 20) u84 84) u86 86),(R (R Z7487 u116 116) u122 122),Z180⟩,⟨(R Z1154 u24 24),(R Z5156 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2224,Z6102,Z2224,Z2224⟩,⟨(R u63 Z3127 63),Z6895,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4464,(R (R Z7749 u98 98) u104 104),(R u88 Z393 88)⟩,⟨Z1375,(R (R (R Z5276 u20 20) u36 36) u84 84),Z1375,Z1375⟩,⟨Z2364,Z6280,Z2364,Z2364⟩,⟨(R u127 Z3292 127),(R (R Z7021 u104 104) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4795 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5510 u96 96),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2551 49),Z6580,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3613,(R Z7152 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z767 15),(R Z4986 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1981,Z5863,Z1981,Z1981⟩,⟨(R u127 Z2850 127),(R (R Z6708 u116 116) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3842,(R (R Z7275 u104 104) u116 116),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R Z7282 u122 122),(R u1 Z8 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4998 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2016,Z5871,Z2016,Z2016⟩,⟨Z2862,Z6714,Z2862,Z2862⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4200 u20 20) u84 84),(R Z7577 u122 122),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),Z5186,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨(R u127 Z3152 127),Z6905,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4500,(R Z7754 u98 98),(R u1 Z415 1)⟩,⟨Z1383,(R (R Z5290 u20 20) u84 84),Z1383,Z1383⟩,⟨Z2377,(R Z6310 u98 98),Z2377,Z2377⟩,⟨(R Z3316 u96 96),Z7027,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4839 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5540 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6590 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3618,(R (R Z7157 u104 104) u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,Z7338,(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z5045 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2050,Z6006,Z2050,Z2050⟩,⟨(R u113 Z2956 113),Z6751,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4238 u20 20) u84 84),(R Z7648 u98 98),(R u65 Z238 65)⟩,⟨Z1260,(R (R Z5208 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2261,Z6152,Z2261,Z2261⟩,⟨(R Z3202 u30 30),(R Z6936 u98 98),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u42 Z472 42),Z4632,(R Z7794 u116 116),(R u42 Z472 42)⟩,⟨Z1410,(R Z5327 u86 86),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6454 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3432,Z7049,Z3432,Z3432⟩⟩,⟨⟨(R u94 Z707 94),Z4899,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1814,(R (R Z5709 u36 36) u96 96),Z1814,Z1814⟩,⟨(R u49 Z2707 49),(R Z6627 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3689,(R Z7178 u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4056 u20 20) u76 76) u84 84),(R Z7387 u122 122),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z5065 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u42 Z2139 42),Z6054,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3049 127),Z6820,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4284 u86 86),Z7673,(R (R Z299 u86 86) u102 102)⟩,⟨Z1292,(R (R (R Z5237 u20 20) u36 36) u84 84),Z1292,Z1292⟩,⟨Z2329,Z6186,Z2329,Z2329⟩,⟨(R u127 Z3248 127),(R Z6979 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4716,(R Z7818 u104 104),(R u79 Z550 79)⟩,⟨(R u94 Z1478 94),(R (R Z5367 u86 86) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2511 49),(R Z6540 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3491,Z7105,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),(R Z5765 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2766,Z6659,Z2766,Z2766⟩,⟨Z3738,Z7225,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4122 u20 20) u84 84),(R Z7468 u104 104),(R u65 Z128 65)⟩,⟨Z1075,(R Z5140 u96 96),Z1075,Z1075⟩,⟨(R u42 Z2155 42),Z6084,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3096,(R Z6865 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z364,Z4392,(R Z7735 u98 98),Z364⟩,⟨Z1328,(R (R (R Z5263 u20 20) u84 84) u96 96),Z1328,Z1328⟩,⟨(R u42 (R u38 Z2353 38) 42),Z6226,(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨(R u63 Z3265 63),Z7010,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z589,(R (R Z4770 u20 20) u84 84),(R Z7836 u122 122),Z589⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5406 u86 86),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u113 Z2538 113),(R (R Z6560 u98 98) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3555,(R (R Z7134 u98 98) u116 116),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4949 u76 76) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1938 38),Z5823,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2811 63),(R Z6686 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3794,(R (R Z7256 u98 98) u122 122),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,Z7288,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5009 u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u104 104),Z5956,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2883 u24 24),(R Z6724 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4210 u20 20) u84 84) u96 96),(R Z7611 u122 122),(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2240,(R Z6132 u98 98),Z2240,Z2240⟩,⟨(R u127 Z3163 127),(R Z6910 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4534 u96 96),(R (R Z7758 u98 98) u122 122),(R u65 Z437 65)⟩,⟨Z1390,(R (R Z5303 u20 20) u84 84),Z1390,Z1390⟩,⟨(R (R Z2395 u102 102) u106 106),Z6342,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3324,Z7032,Z3324,Z3324⟩⟩,⟨⟨Z689,(R Z4855 u96 96),Z689,Z689⟩,⟨(R Z1786 u36 36),(R Z5603 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6603 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3644,Z7161,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3984 u20 20) u84 84),(R Z7354 u98 98),(R u1 Z37 1)⟩,⟨Z934,(R Z5051 u76 76),Z934,Z934⟩,⟨(R u42 Z2086 42),Z6022,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u42 Z2971 42),Z6756,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4246 u20 20) u84 84),Z7656,(R u38 Z256 38)⟩,⟨Z1268,(R (R (R Z5212 u20 20) u36 36) u84 84),Z1268,Z1268⟩,⟨Z2276,(R Z6158 u116 116),Z2276,Z2276⟩,⟨(R u94 Z3213 94),Z6942,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z491,Z4646,(R (R Z7800 u104 104) u116 116),Z491⟩,⟨(R Z1420 u20 20),(R Z5335 u86 86),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2476,(R Z6466 u104 104),Z2476,Z2476⟩,⟨Z3451,(R Z7058 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u94 Z711 94),(R Z4908 u76 76),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z5727 u96 96),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2727 113),(R Z6634 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3696,Z7190,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,(R Z4076 u76 76),(R Z7424 u98 98),Z88⟩,⟨Z1038,(R (R Z5070 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u42 Z2143 42),(R Z6064 u98 98),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3057 127),Z6827,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4306 u86 86),(R Z7677 u122 122),(R u15 Z320 15)⟩,⟨Z1302,(R (R Z5245 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2340,Z6202,Z2340,Z2340⟩,⟨(R u127 Z3252 127),(R (R Z6994 u98 98) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4733 u76 76),(R Z7823 u104 104),(R u79 Z557 79)⟩,⟨(R u94 Z1482 94),(R (R Z5371 u86 86) u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2525 113),(R (R Z6544 u98 98) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3498,Z7112,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1926 38),(R Z5775 u36 36),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u38 Z2773 38),(R Z6664 u116 116),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3758,Z7233,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,Z4144,(R (R Z7473 u104 104) u122 122),Z141⟩,⟨Z1095,(R Z5146 u96 96),Z1095,Z1095⟩,⟨Z2211,(R Z6091 u116 116),Z2211,Z2211⟩,⟨(R (R Z3119 u116 116) u122 122),Z6876,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4428 u96 96),(R Z7742 u98 98),(R Z377 u24 24)⟩,⟨Z1343,(R (R (R Z5267 u20 20) u84 84) u96 96),Z1343,Z1343⟩,⟨(R u38 Z2357 38),(R Z6255 u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3269 63),Z7014,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4776 u20 20) u84 84),(R Z7842 u122 122),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5414 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z6566 u98 98) u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3572,Z7143,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4955 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1942 38),Z5835,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2834 127),Z6695,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3823,(R Z7265 u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R Z7292 u122 122),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5015 u36 36) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2033 38),Z5982,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6735,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4215 u20 20) u36 36) u84 84),(R Z7629 u122 122),(R u1 Z213 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R (R Z5197 u20 20) u84 84) u86 86) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u42 Z2245 42),Z6140,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3175,Z6915,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z447 65),(R Z4572 u36 36),(R (R Z7763 u98 98) u116 116),(R u65 Z447 65)⟩,⟨Z1395,(R (R Z5309 u20 20) u84 84),Z1395,Z1395⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6411 u98 98),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3341,(R Z7036 u122 122),Z3341,Z3341⟩⟩,⟨⟨(R Z695 u30 30),(R Z4863 u36 36),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1797,Z5644,Z1797,Z1797⟩,⟨(R Z2668 u36 36),Z6611,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3651,Z7165,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4012 u36 36),(R (R Z7361 u98 98) u122 122),(R u1 Z41 1)⟩,⟨Z960,(R Z5055 u76 76),Z960,Z960⟩,⟨Z2128,Z6031,Z2128,Z2128⟩,⟨(R u42 Z2981 42),Z6781,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4259 u86 86),Z7662,(R u38 Z267 38)⟩,⟨Z1282,(R (R (R Z5225 u20 20) u36 36) u84 84),Z1282,Z1282⟩,⟨(R (R Z2292 u76 76) u106 106),Z6163,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u94 Z3223 94),(R Z6964 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4684,Z7804,(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5341 u86 86) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2492,Z6486,Z2492,Z2492⟩,⟨Z3456,(R Z7067 u122 122),Z3456,Z3456⟩⟩,⟨⟨(R u94 Z716 94),(R Z4917 u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R Z5731 u96 96),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2738 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3716,(R Z7195 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4098 u76 76),(R Z7431 u116 116),(R u1 Z92 1)⟩,⟨Z1049,(R (R Z5078 u36 36) u86 86),Z1049,Z1049⟩,⟨(R u42 Z2147 42),Z6071,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3068,(R Z6846 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),Z4320,(R Z7681 u122 122),(R u79 Z335 79)⟩,⟨(R u94 Z1315 94),(R (R Z5250 u20 20) u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2344,(R Z6208 u104 104),Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R (R Z6998 u98 98) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z577,(R (R Z4740 u76 76) u96 96),(R (R Z7827 u104 104) u116 116),Z577⟩,⟨Z1499,(R (R Z5377 u36 36) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2529 113),(R Z6550 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3519,Z7116,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1930 38),(R Z5780 u36 36),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2800 u102 102),(R Z6670 u122 122),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3762,(R Z7248 u98 98),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4176,Z7481,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5153 u36 36),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2218,(R Z6098 u122 122),Z2218,Z2218⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6891 u98 98),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u88 Z385 88),Z4452,(R Z7746 u98 98),(R u88 Z385 88)⟩,⟨Z1369,(R (R (R Z5273 u20 20) u36 36) u84 84),Z1369,Z1369⟩,⟨(R u42 Z2361 42),Z6272,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3273 63),(R Z7018 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4788 u86 86) u96 96),(R Z7848 u122 122),(R u15 Z634 15)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5438,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2548 49),(R Z6574 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3585,Z7148,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z764 15),(R Z4976 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1949 38),Z5856,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u127 Z2846 127),(R Z6702 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3830,(R Z7272 u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7331 u122 122),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R Z5032 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2040,Z5994,Z2040,Z2040⟩,⟨(R u49 Z2932 49),Z6742,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4230 u20 20) u84 84),(R Z7644 u98 98),(R u65 Z227 65)⟩,⟨Z1236,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1236,Z1236⟩,⟨Z2252,Z6146,Z2252,Z2252⟩,⟨Z3198,(R Z6925 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z455,(R Z4586 u36 36),(R (R (R Z7767 u98 98) u116 116) u122 122),Z455⟩,⟨Z1401,(R Z5313 u86 86),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6445 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,Z7044,Z3359,Z3359⟩⟩,⟨⟨(R u94 Z703 94),Z4881,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1808,(R Z5659 u96 96),Z1808,Z1808⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6619 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3677,(R Z7170 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,Z7375,(R u1 Z45 1)⟩,⟨(R Z965 u84 84),(R (R Z5060 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2134 u106 106),Z6036,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6786 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4271 u86 86) u96 96),(R Z7669 u104 104),(R Z295 u102 102)⟩,⟨Z1287,(R (R Z5233 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2319,(R Z6168 u122 122),Z2319,Z2319⟩,⟨(R u63 Z3234 63),Z6974,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z512,Z4696,Z7813,Z512⟩,⟨Z1447,(R Z5351 u86 86),Z1447,Z1447⟩,⟨Z2503,(R Z6535 u98 98),Z2503,Z2503⟩,⟨Z3464,(R Z7097 u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1897,(R Z5750 u96 96),Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R (R Z6650 u104 104) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3722,Z7215,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4108 u76 76),(R (R Z7450 u98 98) u116 116),(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),(R Z5116 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2151 42),Z6079,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3086,(R Z6856 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),Z4352,(R Z7685 u116 116),(R u79 Z344 79)⟩,⟨(R u94 Z1320 94),(R (R Z5256 u20 20) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u42 Z2349 42),Z6216,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3260 127),(R Z7006 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z582,(R Z4757 u96 96),(R (R (R Z7831 u104 104) u116 116) u122 122),Z582⟩,⟨(R u94 Z1545 94),(R (R Z5381 u36 36) u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2534 113),(R Z6555 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3531,(R (R Z7130 u98 98) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4942 u36 36) u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1934 38),(R Z5785 u36 36),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6675,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3767,(R Z7252 u98 98),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4191 u20 20) u84 84) u86 86),(R Z7488 u122 122),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),Z5171,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2225,Z6104,Z2225,Z2225⟩,⟨(R u63 Z3128 63),Z6896,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4482,(R (R Z7750 u98 98) u104 104),(R u88 Z396 88)⟩,⟨Z1376,(R (R Z5286 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u42 (R u38 Z2365 38) 42),(R Z6290 u122 122),(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨(R u127 Z3293 127),Z7023,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4798 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5519,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2574 113),Z6584,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3614,(R Z7153 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z768 15),(R Z4988 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1990,Z5864,Z1990,Z1990⟩,⟨(R u127 Z2852 127),(R Z6710 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3847,(R Z7276 u104 104),Z3847,Z3847⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33078 ok33078)
