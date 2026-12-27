import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s29610 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297594512916496) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 1080956279747117080) (lf 125906229436549) (lf 125906229436549)) (node (lf 8929206034056162730178) (lf 97865930891314) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577650871) (lf 909828290804908068) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268844169) (lf 100066832859171) (lf 10268844169) (lf 10268844169)) (node (lf 4094042157) (lf 100067638165532) (lf 4094042157) (lf 4094042157)) (node (lf 1135030266232520916) (lf 1044912088491556872) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 115457138689183988937637950) (lf 114361557778480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10134659219) (lf 878304194132918326) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1135039058768003184) (lf 1499191) (lf 1499191)) (node (lf 1621361844068098150) (lf 1098968478428069924) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3162407) (lf 114362766901318) (lf 3162407) (lf 3162407))) (node (node (lf 3959644179) (lf 1080943082922541072) (lf 3959644179) (lf 3959644179)) (node (lf 21743960068) (lf 9150666020136072118318) (lf 21743960068) (lf 21743960068)) (node (lf 140753663541480) (lf 765693304540315668) (lf 140753663541480) (lf 140753663541480)) (lf 3359067))) (node (node (node (lf 1204363) (lf 1134996725959720976) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 7600842268271616311320) (lf 127005875364007) (lf 127005875364007)) (node (lf 134704470319253) (lf 945837291984273428) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130745) (lf 765703200144965670) (lf 16712130745) (lf 16712130745))) (node (node (lf 95117487743115) (lf 107214464712748) (lf 95117487743115) (lf 95117487743115)) (node (lf 96218744414351) (lf 954857690277511212) (lf 96218744414351) (lf 96218744414351)) (node (lf 1585337444088922144) (lf 909820592344350728) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657969249) (lf 127556905664560) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182981044251920580612) (lf 1135014320964337722) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107986125593821334) (lf 1116991675178090540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9150666052579048063144) (lf 13959790640) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227955) (lf 1099005865984163944) (lf 3227955) (lf 3227955))) (node (node (lf 1279055281669775380) (lf 8043555114444149587984) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 14027382921) (lf 1116994974249844794) (lf 14027382921) (lf 14027382921)) (node (lf 16577880275) (lf 1044916484390125588) (lf 16577880275) (lf 16577880275)) (lf 3342691))) (node (node (node (lf 10000375941) (lf 1008913529116033048) (lf 10000375941) (lf 10000375941)) (node (lf 828755251310133384) (lf 8855256894083166552088) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16711868629) (lf 114361155444786) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 1044946175365283878) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 107214464729134) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 1135002774884286510) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1876131) (lf 114358336585736) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 7748524321546269409330) (lf 3350935) (lf 3350935))) (node (node (lf 12282175639) (lf 1008926176385433690) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 9150539918246993887276) (lf 16711622809) (lf 16711622809)) (node (lf 1024045) (lf 127552744915004) (lf 1024045) (lf 1024045)) (lf 3277117)) (node (node (lf 1318945) (lf 981883684477681680) (lf 1318945) (lf 1318945)) (node (lf 1504262754990153742) (lf 1117015864970772576) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 136905641320629) (lf 891794094777925652) (lf 136905641320629) (lf 136905641320629)) (lf 3178869))) (node (node (node (lf 13355901063) (lf 117660831105052) (lf 13355901063) (lf 13355901063)) (node (lf 129205167055019) (lf 123156577386524) (lf 129205167055019) (lf 129205167055019)) (node (lf 1558312547588464666) (lf 14765604959) (lf 1558312547588464666) (lf 1558312547588464666)) (node (lf 8389615733) (lf 1044946175633719338) (lf 8389615733) (lf 8389615733))) (node (node (lf 1225005489071464456) (lf 102266662314042) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 8929061901273685835922) (lf 954865386858905658) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7449944167) (lf 81373256089620) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 1098992670636671032) (lf 3490073) (lf 3490073))) (node (node (lf 101715094462613) (lf 6346364587667236257808) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723570860061) (lf 1080962878293278766) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943823) (lf 120960373063762) (lf 16040943823) (lf 16040943823)) (lf 3408207)) (node (node (lf 1368227) (lf 9298113855443775946768) (lf 1368227) (lf 1368227)) (node (lf 15101206673) (lf 9150666047623862812768) (lf 15101206673) (lf 15101206673)) (node (lf 9150688575524852891828) (lf 8560235087493820203028) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3383707)))) (node (node (node (node (lf 90119) (lf 878301992559493136) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 810742501127585816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8929206034056095482002) (lf 13959790655) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122617) (lf 1044925280483246116) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1138699) (lf 117660831776854) (lf 1138699) (lf 1138699)) (node (lf 11611226276) (lf 123157382692892) (lf 11611226276) (lf 11611226276)) (node (lf 138553499295956) (lf 6789068426640514777096) (lf 138553499295956) (lf 138553499295956)) (node (lf 2105567) (lf 1098979471933243440) (lf 2105567) (lf 2105567))) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 6862972516317008347180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136905372803303) (lf 93467883995178) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309863) (lf 945870284245319750) (lf 3309863) (lf 3309863))) (node (node (lf 12550627475) (lf 98967321968656) (lf 12550627475) (lf 12550627475)) (node (lf 1468229559387799623) (lf 954863188640956470) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 140753663492304) (lf 7748398204264028389396) (lf 140753663492304) (lf 140753663492304)) (lf 3318163))) (node (node (node (lf 1597587) (lf 774708756306296856) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 9297942723055982067736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134705007206549) (lf 114360215920676) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114409) (lf 114360349753382) (lf 16712114409) (lf 16712114409))) (node (node (lf 774698310208405636) (lf 927848737165393964) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130853629149350) (lf 1080958479844114476) (lf 130853629149350) (lf 130853629149350)) (node (lf 17248821469) (lf 74770817613832) (lf 17248821469) (lf 17248821469)) (node (lf 2105597) (lf 127557308317744) (lf 2105597) (lf 2105597))) (node (node (lf 117110136316053) (lf 1008919579315667022) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639157) (lf 8264961094718503436332) (lf 12416639157) (lf 12416639157)) (node (lf 16040943819) (lf 134149814779952) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 134155184242804) (lf 3359031) (lf 3359031))) (node (node (lf 221207) (lf 9297933711458680799248) (lf 221207) (lf 221207)) (node (lf 1712265) (lf 1080977172347093070) (lf 1712265) (lf 1712265)) (node (lf 16309182643) (lf 936846588960456724) (lf 16309182643) (lf 16309182643)) (lf 3309929))) (node (node (node (lf 1006706695) (lf 1135014318682636312) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962452104) (lf 8855392002071987912728) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 2040023) (lf 120958627864632) (lf 2040023) (lf 2040023)) (node (lf 8255266875) (lf 828755793683021866) (lf 8255266875) (lf 8255266875))) (node (node (lf 11745222795) (lf 878304193596047406) (lf 11745222795) (lf 11745222795)) (node (lf 133602945179827) (lf 116560313516116) (lf 133602945179827) (lf 133602945179827)) (node (lf 1892515) (lf 114362766393352) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 1044946176170590258) (lf 3260681) (lf 3260681))) (node (node (lf 14429642887) (lf 1135026965952036954) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 8855419034664868462636) (lf 33539064487979) (lf 33539064487979)) (node (lf 7584211047) (lf 120959567757382) (lf 7584211047) (lf 7584211047)) (lf 3178821)) (node (node (lf 2214797329) (lf 1135006071808557072) (lf 2214797329) (lf 2214797329)) (node (lf 114912858300559) (lf 1135043457619820664) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028069) (lf 936857584076898324) (lf 139104933028069) (lf 139104933028069)) (lf 3375481))) (node (node (node (lf 13745036271623) (lf 131952334995484) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633913991695816810658) (lf 783720896249823260) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 138003542139083) (lf 127557308317791) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 1044956071238369322) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 114908697043081) (lf 117660831875158) (lf 114908697043081) (lf 114908697043081)) (node (lf 99517816152213) (lf 1008919577503727694) (lf 99517816152213) (lf 99517816152213)) (node (lf 6912794663) (lf 111060607664148) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 120959567183932) (lf 3359007) (lf 3359007))) (node (node (lf 101715631349909) (lf 7822104113566684741648) (lf 101715631349909) (lf 101715631349909)) (node (lf 516155) (lf 8264961095818015064110) (lf 516155) (lf 516155)) (node (lf 16040714415) (lf 1099005861823414376) (lf 16040714415) (lf 16040714415)) (lf 3539279)) (node (node (lf 160531650748450) (lf 9298239956233342550032) (lf 160531650748450) (lf 160531650748450)) (node (lf 50033618231379) (lf 738665112055087112) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 747687702123823140) (lf 8121147479) (lf 8121147479)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 927848735286345744) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 7895981166252251250712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327135158293) (lf 127552744915039) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872496543863466164280) (lf 945870281963618340) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403029131) (lf 131952670957680) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 1080980466318344220) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 990873291008933896) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 115454224334896) (lf 1958111) (lf 1958111))) (node (node (lf 14161436819) (lf 927848738104918074) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 9297942734051098345516) (lf 135802102669479) (lf 135802102669479)) (node (lf 136905372803301) (lf 114360618942506) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244331) (lf 115462681215058) (lf 3244331) (lf 3244331))) (node (node (lf 14698373275) (lf 1008898685172187152) (lf 14698373275) (lf 14698373275)) (node (lf 14430101703) (lf 1116992775226589238) (lf 14430101703) (lf 14430101703)) (node (lf 7852679219) (lf 801722100888240148) (lf 7852679219) (lf 7852679219)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 98966986489880) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 954862087250280472) (lf 92919941079177) (lf 92919941079177)) (node (lf 12618104422856248573974) (lf 1098971775352168490) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956185273) (lf 891803990382575654) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1171471) (lf 1008900885470511148) (lf 1171471) (lf 1171471)) (node (lf 62125695688749) (lf 819750800967778350) (lf 62125695688749) (lf 62125695688749)) (node (lf 9445746397716005126304) (lf 801715504489578504) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105569) (lf 1099005860212703280) (lf 2105569) (lf 2105569))) (node (node (lf 954862087250813074) (lf 981901280086278228) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711622839) (lf 8264979109117012951084) (lf 16711622839) (lf 16711622839)) (node (lf 15772246187) (lf 114361155813426) (lf 15772246187) (lf 15772246187)) (node (lf 3211577) (lf 1099005867192123496) (lf 3211577) (lf 3211577))) (node (node (lf 1319067) (lf 8264925050528321617936) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 1080980470881976404) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867093) (lf 9002812830075578630164) (lf 68727597867093) (lf 68727597867093)) (lf 3260781))) (node (node (node (lf 4764852231) (lf 107214061027356) (lf 4764852231) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 9298167903037351002136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1745049) (lf 115455096930364) (lf 1745049) (lf 1745049)) (node (lf 16980599003) (lf 120957687955498) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892968591) (lf 981891932828155950) (lf 13892968591) (lf 13892968591)) (node (lf 102816619585683) (lf 131953476305008) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990819) (lf 945870280084570120) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 1098992670234017842) (lf 3457297) (lf 3457297))) (node (node (lf 13745439023113) (lf 1135030264486920288) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 9150666019036560490540) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449960495) (lf 115462278053970) (lf 7449960495) (lf 7449960495)) (lf 3293509)) (node (node (lf 1319057) (lf 9297978747454954586128) (lf 1319057) (lf 1319057)) (node (lf 8191291231262545068174) (lf 8265123232001670463546) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641074869) (lf 120959836258324) (lf 136905641074869) (lf 136905641074869)) (lf 3506553))) (node (node (node (lf 1188963496369373188) (lf 138551552344092) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1417261) (lf 1080958476085461020) (lf 1417261) (lf 1417261)) (node (lf 8191345281055680184474) (lf 1098993765584724050) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975708) (lf 891810587452260400) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 936836693155233928) (lf 123158390014048) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702591025317) (lf 1117009267095699540) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040911047) (lf 1044916486806503444) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 134153975529532) (lf 3490079) (lf 3490079))) (node (node (lf 12416458905) (lf 92368640638992) (lf 12416458905) (lf 12416458905)) (node (lf 2097336) (lf 8855274920576303972398) (lf 2097336) (lf 2097336)) (node (lf 7584210993) (lf 936838892378947604) (lf 7584210993) (lf 7584210993)) (lf 3293523)) (node (node (lf 99517413531813) (lf 954846689523630104) (lf 99517413531813) (lf 99517413531813)) (node (lf 12470512451469814947858) (lf 114358336872456) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7986667575) (lf 891802890870849572) (lf 7986667575) (lf 7986667575)) (lf 878285499884830736)))) (node (node (node (node (lf 1597573) (lf 1008895936393117712) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 9150359763266782461976) (lf 127005338443943) (lf 127005338443943)) (node (lf 16443416787) (lf 801722103908155412) (lf 16443416787) (lf 16443416787)) (node (lf 16712130805) (lf 1044956070835716132) (lf 16712130805) (lf 16712130805))) (node (node (lf 13624270987) (lf 138551552704636) (lf 13624270987) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 98967590600748) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1827023) (lf 936838891573641224) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 114362497417264) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944596496389) (lf 1008913531397734458) (lf 15944596496389) (lf 15944596496389)) (node (lf 828762948696850582) (lf 954862088592457772) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16712081641) (lf 101164465455152) (lf 16712081641) (lf 16712081641)) (node (lf 3244337) (lf 120960373571666) (lf 3244337) (lf 3244337))) (node (node (lf 1279039888305635348) (lf 810742500590714896) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 127008023109831) (lf 963872586918969402) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577896691) (lf 111060606910484) (lf 16577896691) (lf 16577896691)) (lf 3162467))) (node (node (node (lf 303109) (lf 927848735823216664) (lf 303109) (lf 303109)) (node (lf 101716168319113) (lf 1080962876816883736) (lf 101716168319113) (lf 101716168319113)) (node (lf 16577650887) (lf 115455096930352) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 936857585284857894) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 1080971124496269356) (lf 5301739535) (lf 5301739535)) (node (lf 11216124826914795126800) (lf 981880387553411118) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1892581) (lf 990889783683596296) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 120958224924722) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 981902379597906006) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 8855364991469339918380) (lf 16711622837) (lf 16711622837)) (node (lf 8389484589) (lf 114361558466616) (lf 8389484589) (lf 8389484589)) (lf 3440955)) (node (node (lf 1269911) (lf 837768496401563664) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 1080983769416859738) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1675407238955417684) (lf 7748461254658811691028) (lf 1675407238955417684) (lf 1675407238955417684)) (lf 3375473))) (node (node (node (lf 11208302727) (lf 107214597963804) (lf 11208302727) (lf 11208302727)) (node (lf 129204361732267) (lf 95668786282524) (lf 129204361732267) (lf 129204361732267)) (node (lf 1117015867253227672) (lf 945864779774967878) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846250203) (lf 111062083403818) (lf 16846250203) (lf 16846250203))) (node (node (lf 26940249612297) (lf 1116999921649516590) (lf 26940249612297) (lf 26940249612297)) (node (lf 6863008549520194945170) (lf 1008906383364194358) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15638241445) (lf 9002956938666584981512) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 120958627577912) (lf 3293461) (lf 3293461))) (node (node (lf 31337759285257) (lf 1135043456478969976) (lf 31337759285257) (lf 31337759285257)) (node (lf 137451504287898) (lf 837768498414829614) (lf 137451504287898) (lf 137451504287898)) (node (lf 16175194347) (lf 115462680707154) (lf 16175194347) (lf 16175194347)) (lf 3260743)) (node (node (lf 319523) (lf 9297996761853464100880) (lf 319523) (lf 319523)) (node (lf 15101206735) (lf 8855446078252865290324) (lf 15101206735) (lf 15101206735)) (node (lf 134705544077493) (lf 120960238911508) (lf 134705544077493) (lf 134705544077493)) (lf 3375485))) (node (node (node (lf 9731907719) (lf 95668787241006) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898341) (lf 819750793317302300) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709890978005) (lf 801717708613107720) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056891) (lf 1098976173398310960) (lf 1056891) (lf 1056891))) (node (node (lf 1812111379) (lf 136351522775160) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319140) (lf 1080987067146436704) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15503777959) (lf 90169349210148) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 1044950569250865212) (lf 3227941) (lf 3227941))) (node (node (lf 1946378259) (lf 837748699420655632) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 9150539919346505515054) (lf 1630403) (lf 1630403)) (node (lf 8657969201) (lf 7748380189865518874644) (lf 8657969201) (lf 8657969201)) (lf 3359063)) (node (node (lf 125906229469349) (lf 98967322034200) (lf 125906229469349) (lf 125906229469349)) (node (lf 133605092925651) (lf 1098953083654234120) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 909824992269975588) (lf 16577880279) (lf 16577880279)) (lf 92369916657680))))) (node (node (node (node (node (lf 90117) (lf 98965710462992) (lf 90117) (lf 90117)) (node (lf 6641602578041397330052) (lf 1116985076766146584) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8043744303020015894674) (lf 9396019260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9150697582724241866934) (lf 111061680750628) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11342585993) (lf 107214598897718) (lf 11342585993) (lf 11342585993)) (node (lf 4094009381) (lf 102266661453852) (lf 4094009381) (lf 4094009381)) (node (lf 123160135155924) (lf 1098955284020101128) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105595) (lf 945857082320945200) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 927848737836482614) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 1135043456814514296) (lf 31339772796967) (lf 31339772796967)) (node (lf 197919610052710) (lf 91268860837926) (lf 197919610052710) (lf 197919610052710)) (node (lf 3211559) (lf 120959836667974) (lf 3211559) (lf 3211559))) (node (node (lf 3959644171) (lf 1134986279256293392) (lf 3959644171) (lf 3959644171)) (node (lf 1630279) (lf 9298239972726016966702) (lf 1630279) (lf 1630279)) (node (lf 132507124957392) (lf 7305676346494193844244) (lf 132507124957392) (lf 132507124957392)) (lf 3391835))) (node (node (node (lf 1335435) (lf 1135014318145765392) (lf 1335435) (lf 1335435)) (node (lf 127005338427527) (lf 7822203197156533583896) (lf 127005338427527) (lf 127005338427527)) (node (lf 16443482325) (lf 120956211945492) (lf 16443482325) (lf 16443482325)) (node (lf 141303956283625) (lf 801731996492890150) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 95117487743109) (lf 819749701120606252) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971431) (lf 963864889532268588) (lf 131403384971431) (lf 131403384971431)) (node (lf 1585337444088922144) (lf 9002776794681489833992) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050873) (lf 134153975529520) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182981046450943836164) (lf 954876383787122766) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 1135006073687605292) (lf 1515577) (lf 1515577)) (node (lf 1925227) (lf 115458116829232) (lf 1925227) (lf 1925227)) (node (lf 3277107) (lf 1044950576230367314) (lf 3277107) (lf 3277107))) (node (node (lf 270363) (lf 8264916043329066860560) (lf 270363) (lf 270363)) (node (lf 1908935) (lf 1135009372759359546) (lf 1908935) (lf 1908935)) (node (lf 16577880243) (lf 1098959680723877908) (lf 16577880243) (lf 16577880243)) (lf 3178857))) (node (node (node (lf 11074117765) (lf 1080971123154092056) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468516) (lf 7822257240352062128152) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430150809) (lf 120958225211442) (lf 14430150809) (lf 14430150809)) (node (lf 8255332443) (lf 1044949473900167206) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731956871) (lf 819750800632234030) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 100067639099446) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925351) (lf 120955406352392) (lf 1925351) (lf 1925351)) (node (lf 3383707) (lf 990900781618610226) (lf 3383707) (lf 3383707))) (node (node (lf 12282159251) (lf 1080983770423492698) (lf 12282159251) (lf 12282159251)) (node (lf 136901614182553) (lf 8265105209906579554348) (lf 136901614182553) (lf 136901614182553)) (node (lf 1639378441600843820) (lf 134149814779964) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3326269)) (node (node (lf 2214830105) (lf 1008905282241953808) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339913230) (lf 1135030263480287328) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664576213) (lf 111060607008788) (lf 139104664576213) (lf 139104664576213)) (lf 3277173))) (node (node (node (lf 13356032135) (lf 119859854393372) (lf 13356032135) (lf 13356032135)) (node (lf 129204361715851) (lf 131952670539804) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510733439179) (lf 134153975529567) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067573) (lf 1098989371162263594) (lf 8658067573) (lf 8658067573))) (node (node (lf 79724190736521) (lf 107214867431482) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740197) (lf 1080966176425508922) (lf 101716973740197) (lf 101716973740197)) (node (lf 7047274567) (lf 801722106928054292) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 9002956965054864048184) (lf 3375389) (lf 3375389))) (node (node (lf 10268893333) (lf 6420151563962208682000) (lf 10268893333) (lf 10268893333)) (node (lf 68723570745373) (lf 1116991675312308270) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943791) (lf 1044950571666964562) (lf 16040943791) (lf 16040943791)) (lf 3440975)) (node (node (lf 1400995) (lf 8855446040869469945872) (lf 1400995) (lf 1400995)) (node (lf 16174948497) (lf 9298240000213807661152) (lf 16174948497) (lf 16174948497)) (node (lf 9298262528114529304756) (lf 1044956069761974292) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3408255)))) (node (node (node (node (lf 155655) (lf 837748699420712976) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 6715389545532692463640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1744981) (lf 13959790687) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 114362766622756) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2885804043) (lf 119859855032410) (lf 2885804043) (lf 2885804043)) (node (lf 95119165653132) (lf 131953475846172) (lf 95119165653132) (lf 95119165653132)) (node (lf 794719) (lf 666607515668217864) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 108856349261872) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 1080971125167358006) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 8264925065921484406828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16175145191) (lf 828755799320231978) (lf 16175145191) (lf 16175145191)) (node (lf 3326247) (lf 120960239321158) (lf 3326247) (lf 3326247))) (node (node (lf 14698111123) (lf 819747500822282256) (lf 14698111123) (lf 14698111123)) (node (lf 1468220762757849094) (lf 963870387895713846) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1990771) (lf 990885386442326036) (lf 1990771) (lf 1990771)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 878296495538143256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 819754098428919832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1098999269653364884) (lf 120957285687332) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641238713) (lf 120957419520038) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 94567664820362) (lf 954870334929666092) (lf 94567664820362) (lf 94567664820362)) (node (lf 130853629149326) (lf 1116987276863143980) (lf 130853629149326) (lf 130853629149326)) (node (lf 15101304993) (lf 114358336487432) (lf 15101304993) (lf 15101304993)) (node (lf 17249018097) (lf 134154378182704) (lf 17249018097) (lf 17249018097))) (node (node (lf 117110136283269) (lf 1080977173353726030) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974313) (lf 8855256905078282829868) (lf 101717107974313) (lf 101717107974313)) (node (lf 16040943787) (lf 97865930604594) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 1099005866386817128) (lf 3424567) (lf 3424567))) (node (node (lf 221199) (lf 810743600102359056) (lf 221199) (lf 221199)) (node (lf 15638077577) (lf 1117005969366122574) (lf 15638077577) (lf 15638077577)) (node (lf 9224480056519836713138) (lf 7748434233061047418900) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3342697))) (node (node (node (lf 1543577607) (lf 11275624476) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 9150539907251877609496) (lf 1400875) (lf 1400875)) (node (lf 1761433) (lf 1044936275599810616) (lf 1761433) (lf 1761433)) (node (lf 8255135803) (lf 93462515286058) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706443) (lf 927848737299611694) (lf 13892706443) (lf 13892706443)) (node (lf 102816485367955) (lf 117659825143894) (lf 102816485367955) (lf 102816485367955)) (node (lf 1990891) (lf 120959836160008) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 1098989371699134514) (lf 3293449) (lf 3293449))) (node (node (lf 14429905047) (lf 1080987068958376032) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949019) (lf 8855446056262632734764) (lf 67623924949019) (lf 67623924949019)) (node (lf 7584211023) (lf 1044943974597197894) (lf 7584211023) (lf 7584211023)) (lf 3195205)) (node (node (lf 6509830169) (lf 6863008529720864587792) (lf 6509830169) (lf 6509830169)) (node (lf 131405532717255) (lf 8855392018564662329398) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028021) (lf 7748524305053594992660) (lf 139104933028021) (lf 139104933028021)) (lf 3408249))) (node (node (node (lf 13745036271621) (lf 131954482479132) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633859947400709554314) (lf 98967589584924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510733373595) (lf 134154378182751) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719069) (lf 1098999266766913578) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 114909770817677) (lf 119858848358490) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322573477) (lf 1080977171541786702) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040927463) (lf 114359142547476) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 13960298556) (lf 3408159) (lf 3408159))) (node (node (lf 10805780629) (lf 8264825971336519286800) (lf 10805780629) (lf 10805780629)) (node (lf 516151) (lf 8855256906177794457646) (lf 516151) (lf 516151)) (node (lf 8855513644349823500462) (lf 738671705970737172) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162451)) (node (node (lf 1315075282931302404) (lf 92369177509912) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 63228026216531) (lf 74773166522376) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 765702099828031524) (lf 8121147447) (lf 8121147447)) (lf 13086515228)))) (node (node (node (node (lf 1138821) (lf 954870333050617872) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 8043555118842196099096) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7852433429) (lf 134149814779999) (lf 7852433429) (lf 7852433429)) (node (lf 13872528070710259417144) (lf 120960239042596) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11476770955) (lf 131954482937968) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349415) (lf 1080987063388209180) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843423) (lf 9002677715489687502856) (lf 1843423) (lf 1843423)) (node (lf 1153058960071049438) (lf 14764441648) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 7748434236364146507923) (lf 954870335869190202) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 819754099771097132) (lf 100617327796375) (lf 100617327796375)) (node (lf 16175145189) (lf 1044928581434409002) (lf 16175145189) (lf 16175145189)) (node (lf 3359023) (lf 14765654218) (lf 3359023) (lf 3359023))) (node (node (lf 981886983751221386) (lf 1080956279210246160) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15503843527) (lf 1135007173736103990) (lf 15503843527) (lf 15503843527)) (node (lf 7986896979) (lf 828743699055116308) (lf 7986896979) (lf 7986896979)) (lf 3490145))) (node (node (node (lf 73733) (lf 107214464548888) (lf 73733) (lf 73733)) (node (lf 128104447402149) (lf 963869286505037848) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430134471) (lf 4228350000) (lf 14430134471) (lf 14430134471)) (node (lf 17249018041) (lf 111061814968358) (lf 17249018041) (lf 17249018041))) (node (node (lf 1140973579) (lf 1008913530458210348) (lf 1140973579) (lf 1140973579)) (node (lf 62125695688721) (lf 837765199477293102) (lf 62125695688721) (lf 62125695688721)) (node (lf 942183) (lf 909824990390927368) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 9002839868166017318962) (lf 3162371) (lf 3162371))) (node (node (lf 7822230218758660702340) (lf 1008922877850550356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 136901614297257) (lf 8855274919476792344620) (lf 136901614297257) (lf 136901614297257)) (node (lf 1126030764498567338) (lf 1044932979480920114) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277113)) (node (node (lf 1319063) (lf 8855220860888101011472) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 1117009267901005908) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724936103172250681428) (lf 7305739396888977145876) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3309933))) (node (node (node (lf 4765048839) (lf 12080930844) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 9150666008041444212760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 2040033) (lf 14764728380) (lf 2040033) (lf 2040033)) (node (lf 16980598971) (lf 1098971775351783466) (lf 16980598971) (lf 16980598971))) (node (node (lf 7600842263877932630150) (lf 1008913530592428078) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 136351522816120) (lf 133603213631667) (lf 133603213631667)) (node (lf 1597603) (lf 120960238813192) (lf 1597603) (lf 1597603)) (node (lf 3178773) (lf 9002956961756329164850) (lf 3178773) (lf 3178773))) (node (node (lf 31337759301653) (lf 1117024662070427760) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001260044443) (lf 9298239971626505338924) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449927759) (lf 14765605004) (lf 7449927759) (lf 7449927759)) (lf 3342661)) (node (node (lf 15100813457) (lf 7600896307069098344464) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092566125297806) (lf 8855446063959214129210) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664461525) (lf 1044946174157324308) (lf 139104664461525) (lf 139104664461525)) (lf 3539321))) (node (node (node (lf 1188963496839159814) (lf 94569274638371) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 26941055131685) (lf 1116987273641295900) (lf 26941055131685) (lf 26941055131685)) (node (lf 9224371956933029675162) (lf 127558113624159) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754468946140) (lf 114361155076144) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 936836693155217544) (lf 131953476264048) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134702591025301) (lf 1135023665605214292) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040911015) (lf 1098959682335047700) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 14765654076) (lf 3522847) (lf 3522847))) (node (node (lf 12416393353) (lf 774698303697944592) (lf 12416393353) (lf 12416393353)) (node (lf 17181376672) (lf 8265069182209072152622) (lf 17181376672) (lf 17181376672)) (node (lf 62129856913457) (lf 9002749779680795328532) (lf 62129856913457) (lf 62129856913457)) (lf 3342675)) (node (node (lf 95119098552453) (lf 1080947480969052184) (lf 95119098552453) (lf 95119098552453)) (node (lf 12470512453668838203410) (lf 945830694914506760) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16712130791) (lf 114360215535652) (lf 16712130791) (lf 16712130791)) (lf 89619861569552)))) (node (node (node (node (lf 1138823) (lf 1008913528579162128) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 9297933715856727310360) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295916693) (lf 891794096455729172) (lf 14295916693) (lf 14295916693)) (node (lf 136905775554745) (lf 1098999266364260388) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11476885643) (lf 783720904101576748) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 819749701456150572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1843297) (lf 747672308961034248) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 1098987168514752560) (lf 8658067553) (lf 8658067553))) (node (node (lf 46731190542357) (lf 1080971125435793466) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675685277862) (lf 963869287847215148) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 136905372803241) (lf 9395732528) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309873) (lf 1044950575827714130) (lf 3309873) (lf 3309873))) (node (node (lf 10478020867438799962132) (lf 6715389541134645952528) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8486466157489704943750) (lf 981886985428484154) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846332147) (lf 114359141793812) (lf 16846332147) (lf 16846332147)) (lf 3195235))) (node (node (node (lf 9463472261) (lf 963859940656201752) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 1116991673835913240) (lf 128105521160357) (lf 128105521160357)) (node (lf 9076798001593970114710) (lf 134148203995184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 9002902911963730853926) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301723147) (lf 1135014320024813612) (lf 5301723147) (lf 5301723147)) (node (lf 1369155862660481040) (lf 1008901985317683246) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1925349) (lf 9002812823478508863496) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 1044932977064640562) (lf 3285391) (lf 3285391))) (node (node (lf 3691192343) (lf 1008923977362178134) (lf 3691192343) (lf 3691192343)) (node (lf 136901614280873) (lf 9150512896649229615148) (lf 136901614280873) (lf 136901614280873)) (node (lf 1024113) (lf 108861046964284) (lf 1024113) (lf 1024113)) (lf 3506491)) (node (node (lf 1269903) (lf 927840488949137424) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 1117012566435889242) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1675407239156768852) (lf 990893083023835156) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3457393))) (node (node (node (lf 11208351879) (lf 107214866432028) (lf 11208351879) (lf 11208351879)) (node (lf 102815948431499) (lf 12080971804) (lf 102815948431499) (lf 102815948431499)) (node (lf 1794139) (lf 120959567388742) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 114360618287146) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971784712) (lf 1135002774548742190) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929061901273753084066) (lf 1080963977402253366) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443547813) (lf 1044956068956667912) (lf 16443547813) (lf 16443547813)) (node (lf 3326229) (lf 936857586492817464) (lf 3326229) (lf 3326229))) (node (node (lf 31338296188937) (lf 1135043458626453624) (lf 31338296188937) (lf 31338296188937)) (node (lf 137451504222362) (lf 927840490962403374) (lf 137451504222362) (lf 137451504222362)) (node (lf 16175194343) (lf 14765654156) (lf 16175194343) (lf 16175194343)) (lf 3293511)) (node (node (lf 352291) (lf 8265069165716397735952) (lf 352291) (lf 352291)) (node (lf 16174948559) (lf 9298167936022699835476) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618513108) (lf 1044949472692207636) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3391869))) (node (node (node (lf 11342520455) (lf 107214062026798) (lf 11342520455) (lf 11342520455)) (node (lf 3020251173) (lf 954858784151683100) (lf 3020251173) (lf 3020251173)) (node (lf 139103322218715) (lf 76974941241352) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 101159096746032) (lf 1056887) (lf 1056887))) (node (node (lf 3422724115) (lf 136352529547384) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319124) (lf 1117015864165466208) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076870068535266164902) (lf 111061681405988) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 127558113624124) (lf 3260709) (lf 3260709))) (node (node (lf 1946378251) (lf 954842291477118992) (lf 1946378251) (lf 1946378251)) (node (lf 1663171) (lf 9298113871936450363438) (lf 1663171) (lf 1663171)) (node (lf 13577380161132323209264) (lf 9002758786880050085908) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3408215)) (node (node (lf 125905424130181) (lf 837761899868667928) (lf 125905424130181) (lf 125905424130181)) (node (lf 118211795902611) (lf 1098953083654496264) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 936846590034198564) (lf 16577880247) (lf 16577880247)) (lf 107213659176976))))) (node (node (node (node (node (lf 155653) (lf 98966986424336) (lf 155653) (lf 155653)) (node (lf 8412526040113757855906) (lf 1134999475275661336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8929188018558074372242) (lf 108861047169094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 114360215633956) (lf 2039929) (lf 2039929))) (node (node (lf 11342651529) (lf 107214867333178) (lf 11342651529) (lf 11342651529)) (node (lf 95119232770189) (lf 113261777895452) (lf 95119232770189) (lf 95119232770189)) (node (lf 138553499295962) (lf 666607514862911496) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105591) (lf 120958627545136) (lf 2105591) (lf 2105591))) (node (node (lf 12013707411) (lf 963877534855512118) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 810743601981407276) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 197920146923622) (lf 114360350507046) (lf 197920146923622) (lf 197920146923622)) (node (lf 3227943) (lf 1044946177512767558) (lf 3227943) (lf 3227943))) (node (node (lf 6107127819) (lf 774711504548495376) (lf 6107127819) (lf 6107127819)) (node (lf 56630687948871) (lf 837769598329110582) (lf 56630687948871) (lf 56630687948871)) (node (lf 140753663541456) (lf 909820593149657108) (lf 140753663541456) (lf 140753663541456)) (lf 3440987))) (node (node (node (lf 1597579) (lf 107212584484888) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 8264925054926368129048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832803989) (lf 1044916484390510612) (lf 14832803989) (lf 14832803989)) (node (lf 17249018101) (lf 91263492030502) (lf 17249018101) (lf 17249018101))) (node (node (lf 774698310208405636) (lf 878301994438541356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 981879288041783340) (lf 131403384938639) (lf 131403384938639)) (node (lf 1585337444088922144) (lf 801715503818473480) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050865) (lf 115462680231984) (lf 17249050865) (lf 17249050865))) (node (node (lf 10182981046451145187332) (lf 963883583041880142) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136281) (lf 7600878308063751618604) (lf 66524279136281) (lf 66524279136281)) (node (lf 909419) (lf 14765097008) (lf 909419) (lf 909419)) (node (lf 3309875) (lf 1098993771758911570) (lf 3309875) (lf 3309875))) (node (node (lf 270359) (lf 8855211853688846254096) (lf 270359) (lf 270359)) (node (lf 1630345) (lf 954876382780489806) (lf 1630345) (lf 1630345)) (node (lf 16846315731) (lf 801722101559345172) (lf 16846315731) (lf 16846315731)) (lf 3211625))) (node (node (node (lf 11074183301) (lf 1116999920173121560) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 8855274908481676066840) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1843415) (lf 111063023214648) (lf 1843415) (lf 1843415)) (node (lf 8255332411) (lf 9002956955159259398182) (lf 8255332411) (lf 8255332411))) (node (node (lf 11745239183) (lf 878301994572759086) (lf 11745239183) (lf 11745239183)) (node (lf 102816619602099) (lf 102266662355002) (lf 102816619602099) (lf 102816619602099)) (node (lf 1990887) (lf 1044909887320457224) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 9002902918560800620594) (lf 3178761) (lf 3178761))) (node (node (lf 14429642899) (lf 1117012567442522202) (lf 14429642899) (lf 14429642899)) (node (lf 9150418326558640242840) (lf 8855401020266358947884) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1957999) (lf 111063963107398) (lf 1957999) (lf 1957999)) (lf 3350935)) (node (node (lf 2214830097) (lf 1080962876280012816) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300615) (lf 1117024661063794800) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664576181) (lf 114359141892116) (lf 139104664576181) (lf 139104664576181)) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 123156241842204) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 136350717116444) (lf 129205167022219) (lf 129205167022219)) (node (lf 138003542139091) (lf 115462680338514) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389566525) (lf 120960239091754) (lf 8389566525) (lf 8389566525))) (node (node (lf 114908697059469) (lf 113262785364046) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740181) (lf 1116994973444538426) (lf 101716973740181) (lf 101716973740181)) (node (lf 7047274535) (lf 828743704692326420) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 1044956072177893432) (lf 3391773) (lf 3391773))) (node (node (lf 101715094462601) (lf 810731505474273296) (lf 101715094462601) (lf 101715094462601)) (node (lf 1423205656064114732) (lf 1135006073821823022) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 16040911055) (lf 1098993767195508818) (lf 16040911055) (lf 16040911055)) (lf 3457359)) (node (node (lf 1466531) (lf 9298167898639304491024) (lf 1466531) (lf 1466531)) (node (lf 1080987069898670224) (lf 76974941528072) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9298276040562678857908) (lf 1098999265290518548) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 837759150552727568) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 7600833261072361553944) (lf 1368103) (lf 1368103)) (node (lf 7852433491) (lf 115458116935762) (lf 7852433491) (lf 7852433491)) (node (lf 13872528070710259515496) (lf 120959836389412) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 2885902347) (lf 123156577935456) (lf 2885902347) (lf 2885902347)) (node (lf 11611226252) (lf 136351522422812) (lf 11611226252) (lf 11611226252)) (node (lf 778331) (lf 936830095480487944) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 13556482096) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 1135007172595253302) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 8855220876281263800364) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506789404841) (lf 93467884093482) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162411) (lf 1044949476047650886) (lf 3162411) (lf 3162411))) (node (node (lf 12550627467) (lf 837761899331797008) (lf 12550627467) (lf 12550627467)) (node (lf 1468229558850871302) (lf 1008906384169500726) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 8255348851) (lf 8560054943508725055508) (lf 8255348851) (lf 8255348851)) (lf 3408225))) (node (node (node (lf 1089541) (lf 783715955561054232) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 837768496938434584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 1044925280483532836) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 1098969576328527910) (lf 16712114361) (lf 16712114361))) (node (node (lf 94567463469188) (lf 963877534184423468) (lf 94567463469188) (lf 94567463469188)) (node (lf 130853629116558) (lf 1135001675372658732) (lf 130853629116558) (lf 130853629116558)) (node (lf 141302345474257) (lf 120955406254088) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105593) (lf 1098993765584617520) (lf 2105593) (lf 2105593))) (node (node (lf 810731505810817156) (lf 1117005970372755534) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639145) (lf 9150404810258172526636) (lf 12416639145) (lf 12416639145)) (node (lf 16846250187) (lf 891810592150044722) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 1098999269451268178) (lf 3506487) (lf 3506487))) (node (node (lf 188431) (lf 6715398548333900709904) (lf 188431) (lf 188431)) (node (lf 1908873) (lf 1135020367875637326) (lf 1908873) (lf 1908873)) (node (lf 2007157) (lf 990889784488902676) (lf 2007157) (lf 2007157)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 13087604764) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 9298113859841822457880) (lf 32438747504683) (lf 32438747504683)) (node (lf 1843413) (lf 13556768828) (lf 1843413) (lf 1843413)) (node (lf 16980599027) (lf 111062083305514) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222791) (lf 954870335063883822) (lf 11745222791) (lf 11745222791)) (node (lf 133603213615283) (lf 119858848399450) (lf 133603213615283) (lf 133603213615283)) (node (lf 1925315) (lf 1044946173352017928) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 945870282903142450) (lf 3326217) (lf 3326217))) (node (node (lf 7896026202252887867526) (lf 1117015865977405536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 9150593961442522431532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7584210991) (lf 1098987170125742150) (lf 7584210991) (lf 7584210991)) (lf 3227973)) (node (node (lf 6509830161) (lf 7896026197850478526480) (lf 6509830161) (lf 6509830161)) (node (lf 113813078204559) (lf 8855446061760190873654) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205973) (lf 9002902902068126203924) (lf 136905641205973) (lf 136905641205973)) (lf 3424633))) (node (node (node (lf 9739988966106397196292) (lf 136350381572124) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633913990596238000266) (lf 819749693805658140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410684874907) (lf 120960372695122) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975708) (lf 828760191729549360) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 720655664502898824) (lf 119859855130714) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702322573461) (lf 1008922876038611028) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577798375) (lf 945837295004172308) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 14765604924) (lf 3440927) (lf 3440927))) (node (node (lf 10268876937) (lf 8855121781696298680336) (lf 10268876937) (lf 10268876937)) (node (lf 516143) (lf 7822257252446690033710) (lf 516143) (lf 516143)) (node (lf 1974385) (lf 738671706776043540) (lf 1974385) (lf 1974385)) (lf 3195219)) (node (node (lf 160531180961796) (lf 774702701744455704) (lf 160531180961796) (lf 160531180961796)) (node (lf 12470512453668972429395) (lf 891787499385962504) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7986896983) (lf 765702100633337892) (lf 7986896983) (lf 7986896983)) (lf 13087703075)))) (node (node (node (node (lf 1204357) (lf 963877532305375248) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 8264916047727113371672) (lf 100617059377319) (lf 100617059377319)) (node (lf 1531287650685304852) (lf 765693306889125908) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 13872528070710125199416) (lf 1044949473765949476) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13624254603) (lf 136350717468792) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060971) (lf 1117024657037197340) (lf 61026184060971) (lf 61026184060971)) (node (lf 1827035) (lf 738665108900970504) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 127550328635440) (lf 2105473) (lf 2105473))) (node (node (lf 1220629) (lf 963877535123947578) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 837768498280611884) (lf 135801968418983) (lf 135801968418983)) (node (lf 132506789388457) (lf 1098971776962953258) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506479) (lf 127557309120616) (lf 3506479) (lf 3506479))) (node (node (lf 33537051025429) (lf 1116985076229275664) (lf 33537051025429) (lf 33537051025429)) (node (lf 15503909063) (lf 927843789899939898) (lf 15503909063) (lf 15503909063)) (node (lf 8255332403) (lf 81367887380500) (lf 8255332403) (lf 8255332403)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 878301993096364056) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 981883685014552600) (lf 101716168335497) (lf 101716168335497)) (node (lf 16577650899) (lf 13556506672) (lf 16577650899) (lf 16577650899)) (node (lf 16712016057) (lf 114360349851686) (lf 16712016057) (lf 16712016057))) (node (node (lf 1140973575) (lf 1080958476085461027) (lf 1140973575) (lf 1140973575)) (node (lf 62125695672337) (lf 927837192024866862) (lf 62125695672337) (lf 62125695672337)) (node (lf 942187) (lf 936846588155150344) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 891810587452342322) (lf 3187075) (lf 3187075))) (node (node (lf 954862087049461892) (lf 1080980471888609364) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416622761) (lf 9297996777246626889772) (lf 12416622761) (lf 12416622761)) (node (lf 925803) (lf 1098976175009464370) (lf 925803) (lf 925803)) (lf 3359035)) (node (node (lf 1319055) (lf 9150368766067990708240) (lf 1319055) (lf 1319055)) (node (lf 1053962173398212802) (lf 1135023666410520660) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1675407239156768882) (lf 909828289731166228) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3211631))) (node (node (node (lf 9597689991) (lf 13087703068) (lf 9597689991) (lf 9597689991)) (node (lf 102816082665643) (lf 9298239960631389061144) (lf 102816082665643) (lf 102816082665643)) (node (lf 1843353) (lf 111063962738758) (lf 1843353) (lf 1843353)) (node (lf 16846315739) (lf 9002812842170206535722) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 1080971124630487086) (lf 1187857) (lf 1187857)) (node (lf 133602945163411) (lf 138550546071676) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929278100447367282850) (lf 1044949471886901256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 1044956071775240242) (lf 3195157) (lf 3195157))) (node (node (lf 31337759301641) (lf 1135039058432458864) (lf 31337759301641) (lf 31337759301641)) (node (lf 102816283967642) (lf 9298276000423524368428) (lf 102816283967642) (lf 102816283967642)) (node (lf 7449731119) (lf 127556905959528) (lf 7449731119) (lf 7449731119)) (lf 3162439)) (node (node (lf 1843361) (lf 8264979093723850162192) (lf 1843361) (lf 1843361)) (node (lf 8781650092566125265038) (lf 9150666026733141884986) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664461493) (lf 1098989369685868564) (lf 139104664461493) (lf 139104664461493)) (lf 3187075))) (node (node (node (lf 1188963496839159812) (lf 94569275613228) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 33538393350187) (lf 1135001672419213340) (lf 33538393350187) (lf 33538393350187)) (node (lf 9224371956933029609626) (lf 134155183489119) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105000128732) (lf 120958224842800) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1204243) (lf 131954483036272) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 1080981569588297814) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577781959) (lf 765702106002047012) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 127557308317756) (lf 3178789) (lf 3178789))) (node (node (lf 6789122479188201341064) (lf 98965710405648) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2097312) (lf 8265096203806836424750) (lf 2097312) (lf 2097312)) (node (lf 8657969257) (lf 6567788569145960087572) (lf 8657969257) (lf 8657969257)) (lf 3391829)) (node (node (lf 125905692598437) (lf 774711505085366296) (lf 125905692598437) (lf 125905692598437)) (node (lf 12470512453668972421138) (lf 120955406639112) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16712130775) (lf 120957285302308) (lf 16712130775) (lf 16712130775)) (lf 107212047613968)))) (node (node (node (node (lf 1204359) (lf 1080971122617221136) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 810743600639229976) (lf 127005875314855) (lf 127005875314855)) (node (lf 134705007206611) (lf 111060607295508) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130793) (lf 9003056033251550101540) (lf 16712130793) (lf 16712130793))) (node (node (lf 13624369291) (lf 98967589584931) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 837764099965665324) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 193522637217886) (lf 765686706665242632) (lf 193522637217886) (lf 193522637217886)) (node (lf 8658034801) (lf 13960298544) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182728842672787832836) (lf 1116999922454822970) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107986675685277846) (lf 1008905284121002028) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16175145129) (lf 108861046964272) (lf 16175145129) (lf 16175145129)) (node (lf 3162419) (lf 127558114426984) (lf 3162419) (lf 3162419))) (node (node (lf 1279055281669775386) (lf 7822194185559232315408) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 1712327) (lf 1008908583192756282) (lf 1712327) (lf 1712327)) (node (lf 16443662547) (lf 945837291111579668) (lf 16443662547) (lf 16443662547)) (lf 3260771))) (node (node (node (lf 10000343173) (lf 963877532842246168) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 1135006072345427992) (lf 128104447385737) (lf 128104447385737)) (node (lf 15101255893) (lf 97860763222066) (lf 15101255893) (lf 15101255893)) (node (lf 8389615723) (lf 114362766639142) (lf 8389615723) (lf 8389615723))) (node (node (lf 5301723143) (lf 98967723819043) (lf 5301723143) (lf 5301723143)) (node (lf 1466419) (lf 1080959579355742254) (lf 1466419) (lf 1466419)) (node (lf 1990885) (lf 891787497708158984) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 1098976173398392882) (lf 3293443) (lf 3293443))) (node (node (lf 5838675991) (lf 1080981571400237142) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 8265096202707324796972) (lf 12416524441) (lf 12416524441)) (node (lf 8389533741) (lf 13557137468) (lf 8389533741) (lf 8389533741)) (lf 3522875)) (node (node (lf 1237135) (lf 954862086713409552) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 1135026964945403994) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028083) (lf 8560117993903508357140) (lf 139104933028083) (lf 139104933028083)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 113262784528412) (lf 13355835527) (lf 13355835527)) (node (lf 129205167038635) (lf 100066832859164) (lf 129205167038635) (lf 129205167038635)) (node (lf 1558297154224275482) (lf 1098987168514957382) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 16846119099) (lf 120957688053802) (lf 16846119099) (lf 16846119099))) (node (node (lf 1225005488064806920) (lf 1135014320159031342) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 8929043885775664726162) (lf 1116992774421282870) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134155989721252) (lf 1098999264485212168) (lf 134155989721252) (lf 134155989721252)) (node (lf 3375385) (lf 1044946176573243448) (lf 3375385) (lf 3375385))) (node (node (lf 10330428900450345598996) (lf 684626310076760080) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126002723126591642) (lf 954862088726675502) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16175194319) (lf 127557308612712) (lf 16175194319) (lf 16175194319)) (lf 3342663)) (node (node (lf 417827) (lf 9298086833846011674640) (lf 417827) (lf 417827)) (node (lf 14027448465) (lf 9150666041026793046100) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513076) (lf 1098992668220751892) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 12080971811) (lf 92918464454789) (lf 92918464454789)) (node (lf 4094009387) (lf 1008901980485435420) (lf 4094009387) (lf 4094009387)) (node (lf 139103053766869) (lf 114358605643784) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007727) (lf 891813885987192880) (lf 1007727) (lf 1007727))) (node (node (lf 5570207763) (lf 138550546030716) (lf 5570207763) (lf 5570207763)) (node (lf 1098977826827436180) (lf 1135030262674980960) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1908841) (lf 114360216289316) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 134155183489084) (lf 3309861) (lf 3309861))) (node (node (lf 3959660571) (lf 963849490866077712) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 8855446057362144362542) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 765693303735009300) (lf 132507192074449) (lf 132507192074449)) (lf 3424599)) (node (node (lf 99517413499013) (lf 954855490180513816) (lf 99517413499013) (lf 99517413499013)) (node (lf 133605361361107) (lf 81373256474644) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 9002812838871671652388) (lf 16577781975) (lf 16577781975)) (lf 774708755769425936))))) (node (node (node (node (node (lf 286725) (lf 107214464483344) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 6420241640352802766872) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8929206032956583854226) (lf 13557137503) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440393785) (lf 120957285400612) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6198790635083801870468) (lf 116561320149076) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95119165653132) (lf 116560312827932) (lf 95119165653132) (lf 95119165653132)) (node (lf 138553297944788) (lf 6567707497755597504520) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105583) (lf 1044936275599491120) (lf 2105583) (lf 2105583))) (node (node (lf 14161191059) (lf 981891933365026870) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 6715398563727063498796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 197920146980969) (lf 1044926382411153446) (lf 197920146980969) (lf 197920146980969)) (node (lf 3260711) (lf 1098989373041311814) (lf 3260711) (lf 3260711))) (node (node (lf 6107389979) (lf 783718703803252752) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 927841590876684342) (lf 47834057990151) (lf 47834057990151)) (node (lf 1153054011731804368) (lf 936842190913880084) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3473755))) (node (node (node (lf 1335443) (lf 107213659242520) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447522) (lf 8855220865286147522584) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16443416725) (lf 111061681037348) (lf 16443416725) (lf 16443416725)) (node (lf 141303956283577) (lf 891803990382477350) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 79174300680324) (lf 878304193461829676) (lf 79174300680324) (lf 79174300680324)) (node (lf 96218677297294) (lf 1008900885806055468) (lf 96218677297294) (lf 96218677297294)) (node (lf 15101305041) (lf 828737101985349640) (lf 15101305041) (lf 15101305041)) (node (lf 17249050849) (lf 14765654064) (lf 17249050849) (lf 17249050849))) (node (node (lf 117110136283283) (lf 981897981551394894) (lf 117110136283283) (lf 117110136283283)) (node (lf 171527639580696) (lf 7896026213243641315372) (lf 171527639580696) (lf 171527639580696)) (node (lf 876587) (lf 127552744914992) (lf 876587) (lf 876587)) (node (lf 3326259) (lf 127558114476136) (lf 3326259) (lf 3326259))) (node (node (lf 270351) (lf 9150359758868735950864) (lf 270351) (lf 270351)) (node (lf 1908945) (lf 1008919578309034062) (lf 1908945) (lf 1908945)) (node (lf 16846315699) (lf 909824991196233748) (lf 16846315699) (lf 16846315699)) (lf 3260777))) (node (node (node (lf 1105927) (lf 1134996726496591896) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 8265096191712208519192) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15101255833) (lf 114361558097976) (lf 15101255833) (lf 15101255833)) (node (lf 8255266907) (lf 1044956070969933862) (lf 8255266907) (lf 8255266907))) (node (node (lf 13892722831) (lf 837765199141748782) (lf 13892722831) (lf 13892722831)) (node (lf 100617462112403) (lf 113261778632782) (lf 100617462112403) (lf 100617462112403)) (node (lf 1892547) (lf 1098953083654209544) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 114362766737458) (lf 3211529) (lf 3211529))) (node (node (lf 12282159239) (lf 1135026963804553306) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 9150548925446248644652) (lf 1531963) (lf 1531963)) (node (lf 7584211051) (lf 114362497990726) (lf 7584211051) (lf 7584211051)) (lf 3547567)) (node (node (lf 6509830173) (lf 1116991673299042320) (lf 6509830173) (lf 6509830173)) (node (lf 131405666967755) (lf 1135039059573309552) (lf 131405666967755) (lf 131405666967755)) (node (lf 134706483601589) (lf 1044916484390223892) (lf 134706483601589) (lf 134706483601589)) (lf 3252619))) (node (node (node (lf 1122313) (lf 123158389325852) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 138549740404764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510733439131) (lf 14765654111) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227619388) (lf 1098992669697146922) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 88520417976457) (lf 116560312827939) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702591025331) (lf 1135009371954053178) (lf 134702591025331) (lf 134702591025331)) (node (lf 7986798663) (lf 81373256187924) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 1098999267706437688) (lf 3490077) (lf 3490077))) (node (node (lf 12416393367) (lf 6715299469142098378768) (lf 12416393367) (lf 12416393367)) (node (lf 1423205656064000028) (lf 7822239238048180518958) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 16040911023) (lf 127558113919080) (lf 16040911023) (lf 16040911023)) (lf 3490127)) (node (node (lf 1351717) (lf 9150666003643397701648) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 666607518017028104) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 9003056024455457079316) (lf 2023543) (lf 2023543)) (lf 3473791)))) (node (node (node (node (lf 9518673074317735018500) (lf 878304191582781456) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 56628540203047) (lf 7822194189957278826520) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704933397) (lf 14765097055) (lf 5704933397) (lf 5704933397)) (node (lf 13872528070710259515448) (lf 1044946175231066148) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9597722763) (lf 123158389915744) (lf 9597722763) (lf 9597722763)) (node (lf 11611177100) (lf 138550545711132) (lf 11611177100) (lf 11611177100)) (node (lf 778327) (lf 7748299118475156291592) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 13959135280) (lf 2023663) (lf 2023663))) (node (node (lf 14161240211) (lf 1135014320695902262) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 9150368781461153497132) (lf 135802102669491) (lf 135802102669491)) (node (lf 15638257833) (lf 111062084059178) (lf 15638257833) (lf 15638257833)) (node (lf 3195179) (lf 1098992671576195142) (lf 3195179) (lf 3195179))) (node (node (lf 14698111115) (lf 927833891879370768) (lf 14698111115) (lf 14698111115)) (node (lf 1468229559387742214) (lf 1080963978207559734) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7852679251) (lf 9002776801278559600660) (lf 7852679251) (lf 7852679251)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 878297595049787416) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335525) (lf 927840489486008344) (lf 101716168335525) (lf 101716168335525)) (node (lf 12618104422856248672278) (lf 1098968476817285156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018089) (lf 9002812839971183280166) (lf 17249018089) (lf 17249018089))) (node (node (lf 94567664820356) (lf 981891932693938220) (lf 94567664820356) (lf 94567664820356)) (node (lf 26941189365777) (lf 98967724818478) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709890896033) (lf 1098953083654111240) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105585) (lf 134155183489072) (lf 2105585) (lf 2105585))) (node (node (lf 954846693886673028) (lf 1135020368882270286) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416639129) (lf 9297978762848117375020) (lf 12416639129) (lf 12416639129)) (node (lf 16846250155) (lf 111062620930098) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 9003056058540317540434) (lf 3522871) (lf 3522871))) (node (node (lf 86441664369572614215221262) (lf 7822203192758487072784) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127557309087880) (lf 1008922876843917396) (lf 127557309087880) (lf 127557309087880)) (node (lf 68727597867123) (lf 8560090972305744085012) (lf 68727597867123) (lf 68727597867123)) (lf 3244397))) (node (node (node (lf 4764803079) (lf 95668450738204) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532267570048622626) (lf 8855446045267516456984) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 2040021) (lf 13959422012) (lf 2040021) (lf 2040021)) (node (lf 16980599019) (lf 114360618188842) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706439) (lf 963877534318641198) (lf 13892706439) (lf 13892706439)) (node (lf 133602810945683) (lf 123157383282784) (lf 133602810945683) (lf 133602810945683)) (node (lf 1990851) (lf 1098989368880562184) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 120960239157298) (lf 3375377) (lf 3375377))) (node (node (lf 1253401) (lf 1135030262339436640) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 9298167914032467279916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449960527) (lf 13960298636) (lf 7449960527) (lf 7449960527)) (lf 3260741)) (node (node (lf 1319065) (lf 8264961079325340647440) (lf 1319065) (lf 1319065)) (node (lf 8781650092566125297862) (lf 8855392020763685584954) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641205941) (lf 114362766491668) (lf 136905641205941) (lf 136905641205941)) (lf 3449251))) (node (node (node (lf 1188959098322862084) (lf 136352529055772) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633913991695749628042) (lf 1008900880973791260) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956933029675210) (lf 1044950569250971730) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140754468946164) (lf 97860561813552) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 936836693155233932) (lf 123157383241824) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101716973625493) (lf 1080980470076670036) (lf 101716973625493) (lf 101716973625493)) (node (lf 15638257831) (lf 120956212314132) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 127556905664572) (lf 3473695) (lf 3473695))) (node (node (lf 12416393365) (lf 9297843639466133225488) (lf 12416393365) (lf 12416393365)) (node (lf 1507488) (lf 8264979110216524578862) (lf 1507488) (lf 1507488)) (node (lf 7584211049) (lf 909817294614724628) (lf 7584211049) (lf 7584211049)) (lf 3277139)) (node (node (lf 1315075282931302404) (lf 98966247276568) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12470404365078758055954) (lf 111059801989128) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7986798647) (lf 90163980402724) (lf 7986798647) (lf 7986798647)) (lf 117660831105059)))) (node (node (node (node (lf 1335429) (lf 981891930814890000) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 8855211858086892765208) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832804051) (lf 81370236190740) (lf 14832804051) (lf 14832804051)) (node (lf 136905775554793) (lf 1098992669294493732) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11476787339) (lf 136352529449080) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 783720904437121068) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827031) (lf 738665109706276872) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 134148203708464) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944596496403) (lf 981891933633462330) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968320663) (lf 927840490828185644) (lf 135801968320663) (lf 135801968320663)) (node (lf 15638241449) (lf 97865930522672) (lf 15638241449) (lf 15638241449)) (node (lf 3178801) (lf 134154378887284) (lf 3178801) (lf 3178801))) (node (node (lf 33537319477269) (lf 1134999474738790416) (lf 33537319477269) (lf 33537319477269)) (node (lf 14430036103) (lf 954865387664212026) (lf 14430036103) (lf 14430036103)) (node (lf 7718199347) (lf 891794094777827348) (lf 7718199347) (lf 7718199347)) (lf 3539297))) (node (node (node (lf 172037) (lf 878304192119652376) (lf 172037) (lf 172037)) (node (lf 128105521160359) (lf 1008905282778824728) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430134423) (lf 13959159856) (lf 14430134423) (lf 14430134423)) (node (lf 9445854497302812360888) (lf 120957419618342) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3154255887) (lf 1080958479508570156) (lf 3154255887) (lf 3154255887)) (node (lf 1369121227842879504) (lf 954858789789138990) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1594336947366314018) (lf 7748434226463977652232) (lf 1594336947366314018) (lf 1594336947366314018)) (node (lf 3195139) (lf 114361155158066) (lf 3195139) (lf 3195139))) (node (node (lf 954862087250813060) (lf 1135023667417153620) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622745) (lf 8265069181109560524844) (lf 12416622745) (lf 12416622745)) (node (lf 7584178221) (lf 101164465487928) (lf 7584178221) (lf 7584178221)) (lf 3391803)) (node (node (lf 1826977) (lf 819754097892048912) (lf 1826977) (lf 1826977)) (node (lf 981897982089117834) (lf 1135024765922148438) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1675405039932162132) (lf 936849887495389204) (lf 1675405039932162132) (lf 1675405039932162132)) (lf 3285391))) (node (node (node (lf 10134560903) (lf 100066497314844) (lf 10134560903) (lf 10134560903)) (node (lf 96218878664843) (lf 94569274638364) (lf 96218878664843) (lf 96218878664843)) (node (lf 2039961) (lf 114362497622086) (lf 2039961) (lf 2039961)) (node (lf 16846315707) (lf 828755793951522858) (lf 16846315707) (lf 16846315707))) (node (node (lf 26939175854089) (lf 1116988376039227438) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213598867) (lf 927841590071377974) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443580645) (lf 1098992667415445512) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 9003056040948131495986) (lf 3277077) (lf 3277077))) (node (node (lf 18143619751945) (lf 1135039060579942512) (lf 18143619751945) (lf 18143619751945)) (node (lf 137451504287914) (lf 819754099905314862) (lf 137451504287914) (lf 137451504287914)) (node (lf 110620845065368920025317422) (lf 134153975726196) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211591)) (node (node (lf 303139) (lf 8855274904083629555728) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 8265123246295321624660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664330421) (lf 945870280889876500) (lf 139104664330421) (lf 139104664330421)) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 107213927809068) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288703019) (lf 98967723819036) (lf 3288703019) (lf 3288703019)) (node (lf 9224371956382669815962) (lf 76974941143048) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468896988) (lf 1044932977064558640) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1543675923) (lf 136351522422819) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 1117012565630582874) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16577781927) (lf 90169349111844) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 134154378182716) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 819734300642738192) (lf 1269787) (lf 1269787)) (node (lf 17181376672) (lf 8855392014166615818286) (lf 17181376672) (lf 17181376672)) (node (lf 7584161841) (lf 747678906030800916) (lf 7584161841) (lf 7584161841)) (lf 3424597)) (node (node (lf 99517145063557) (lf 783718704340123672) (lf 99517145063557) (lf 99517145063557)) (node (lf 120410953392339) (lf 1044909887320743944) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 1044925280483147812) (lf 16712130743) (lf 16712130743)) (lf 92368640696336)))) (node (node (node (node (lf 1597575) (lf 1116999919636250640) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 6715398552731947221016) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510330785941) (lf 114359142178836) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775456441) (lf 765703199339659302) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13624500363) (lf 98967590559788) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943849737030778894) (lf 927836092513239084) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 193520556818464) (lf 765686707470549000) (lf 193520556818464) (lf 193520556818464)) (node (lf 8658034785) (lf 14765604912) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182981046451145187346) (lf 1135009371618508858) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1107986675685179542) (lf 1080962878159061036) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16712016041) (lf 13557137456) (lf 16712016041) (lf 16712016041)) (node (lf 3195187) (lf 134155184193652) (lf 3195187) (lf 3195187))) (node (node (lf 1279055281468424212) (lf 7895981161854204739600) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 15638077639) (lf 1080966177230815290) (lf 15638077639) (lf 15638077639)) (node (lf 16443662515) (lf 120956211560468) (lf 16443662515) (lf 16443662515)) (lf 3309923))) (node (node (node (lf 11074084997) (lf 981891931351760920) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 7822239225953552613400) (lf 128105521160329) (lf 128105521160329)) (node (lf 1761493) (lf 97862910705714) (lf 1761493) (lf 1761493)) (node (lf 8389615707) (lf 120959836405798) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 98967724777518) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357227327522) (lf 1116988376374771758) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1876163) (lf 111059801702408) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 909835988325941298) (lf 3326211) (lf 3326211))) (node (node (lf 5838921751) (lf 1135024766928781398) (lf 5838921751) (lf 5838921751)) (node (lf 16711622825) (lf 8855392013067104190508) (lf 16711622825) (lf 16711622825)) (node (lf 925741) (lf 13959790652) (lf 925741) (lf 925741)) (lf 3178813)) (node (node (lf 999887088542466190) (lf 963869285968166928) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1695823) (lf 1080987067951743072) (lf 1695823) (lf 1695823)) (node (lf 136905641320661) (lf 9002839851673342902292) (lf 136905641320661) (lf 136905641320661)) (lf 3506545))) (node (node (node (lf 11208417415) (lf 116561319460892) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 116559507521564) (lf 102816082649227) (lf 102816082649227)) (node (lf 12765696389844703002650) (lf 13960298591) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2072701) (lf 1044928579018129450) (lf 2072701) (lf 2072701))) (node (node (lf 1225005489071464462) (lf 107214598996022) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 8929061900174174208146) (lf 1135007172930797622) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1892455) (lf 765693309909024788) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 120960239206456) (lf 3424537) (lf 3424537))) (node (node (lf 10330428900450345598984) (lf 756688309945827344) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064438813) (lf 1008905284255219758) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175194287) (lf 134154378379380) (lf 16175194287) (lf 16175194287)) (lf 3359055)) (node (node (lf 1351843) (lf 8855391997673941401616) (lf 1351843) (lf 1351843)) (node (lf 16175079633) (lf 9298239993616737894484) (lf 16175079633) (lf 16175079633)) (node (lf 9298276040563618382004) (lf 990907376675209236) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3359103))) (node (node (node (lf 9731907717) (lf 13087703208) (lf 9731907717) (lf 9731907717)) (node (lf 3288703013) (lf 1080959575597105180) (lf 3288703013) (lf 3288703013)) (node (lf 139103322218709) (lf 120955675410440) (lf 139103322218709) (lf 139103322218709)) (node (lf 974959) (lf 111063022895152) (lf 974959) (lf 974959))) (node (node (lf 5570453523) (lf 138551552802940) (lf 5570453523) (lf 5570453523)) (node (lf 1098979476296204436) (lf 1117024660258488432) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66528037642343) (lf 1044925282899525668) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326245) (lf 1099005860212703292) (lf 3326245) (lf 3326245))) (node (node (lf 6107144219) (lf 1008885487810871312) (lf 6107144219) (lf 6107144219)) (node (lf 696325) (lf 9298167915131978907694) (lf 696325) (lf 696325)) (node (lf 141303419314385) (lf 6567806583544469602324) (lf 141303419314385) (lf 141303419314385)) (lf 3473751)) (node (node (lf 125906229502117) (lf 1008898685709058072) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410819158163) (lf 93467884380202) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 828752495416639524) (lf 16577781943) (lf 16577781943)) (lf 878296495001272336))))))
set_option maxRecDepth 524288 in
private def p29610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40561be90149fff0cdc7ff4fc389f23f0a105c1df04153fae0ef8feaa07707342514fd983a23f627ddc37b1f753f2e2d48fca9f470dec7d14f7583ca3dd209bc1df026d3ebe1bd8fae9f4312547d04f57808a3d5a104c1df0411080e0ef8202840b077c10243d789320f5a133c1e304cd09ae0f1826a84d3078c134446f892a11ba1dec37b07790ede1bd83b6876b0dec1da43d189320f421e7c499079d0f5624c83d488030df4200422b83c208aa113c1e1044d08b60f0822c84db078c13642d983ca0b6216ec1e505b910261be840888070df4201422583c2089221dc49708750b860f282e085b7079416d42df83ca0b7a137c1e304dd0e6e1bc839a87730dec1dc43bb86f60eea203c37d080d11de24a847688e712542394471892a11c223ac49508e912c624984b0a0330de481d4ffb83c63fea269c4d320313f3626d8fcc9f2b07947ca505589ae1772829c0f100b608a2828c15d209f1e3c36fc7cf0dbd4136112822b09e60aaa375c6eb035d412e01b8380a09313142ee472b8f9e1caa823c55f0b0141162db9043870241063a887c49c8b03ec8114d799af2391281fc425026140f60e78374854b1a4c15281bea077018c27c839aa0730334064802aa06f006425f80aea06b050418e440586fa10126bcc40d082635e2819c1df007e403c25c80aea063077c2778fc7002208aa0cdc17d03351dee34f848f20620fa43c087830fc21f743c5877b094206942175031830e192c1f4845ea05f194c1ab4fa99f520662252c48b094940b62ad855909a940ae3c787cd8f9e1f32814c48b038e1282813c4ef0a41409638e87489e5b37942078f2ca04700dc0908fe79fce0e02202c5a908094086352866e9c8b35ec2078e44a03f368c2078eac880b0444202501d8d4a3e6427b84d4a0370dec29884d4a033131c00f822aa02f00fc02c8086a02b041c20350138032007c0435011803a021a807c059045513de27b84f30d25403612a835685830774160500b850233da804c37d020e1012803c65306b13e663528f9886e71aa41b9500586fa1012801c07120031ea4365c7890d953ffe0e78372853b02dc14e4ffd8ca60d6a7fdc531013e09b2799cffb1e6609dc6864ffb9a1209f468d4ff985523fde2b3856309a93fd60ef822f063a08b27f9c04502593fc634c86669fdf166c2cf83568ea31e243a84fed89b6177236cc7890db13fae02182028417010c1054fe98846177a7f3c7530db71d1436d4f4389f23d0a7cbc6b11f2d3f9635486729fc707347f0c0b71fbf1e44368c7bd0da2037a7eec6b103aa0dd27edc54d06da0acc05b829a9fb303140774fd78d520dd2251c48b0d42128a7eac1d106e93f360ef82f51f993f4e01881ee9f631c74369463183a63ec230fc61f0c621a4a38ec7d50e393f4629f853b169d3f3e0ef82ef1f9b01141044fcb82221022184c36b06113f26363874a9f8f13640574fc586f20174068839a9f870c347a142d58056050c16a831c9f8313647dfc2851f7b010c0574fbb812a0eda389c7e10e253ee624584a303323ede3c686e58fba1b927dac64f0c9a13527d9c1d11f63031407842078a5215aa057c1df040d02ae0558013015d08a60f082289f5f02541dc4f4383c23d0a7d6c6ad06620dda7d5c4d70c5614827d4c1ab01bd3e9e1bc81d101e20174063839a81e707440794fa582fe11821e9c49901a20f4a7d1c09507753e8632a83fd08e51e4e3ca87929f3f07440784f9d80823d6c0154f9b8cb63e662ac86929f2f07541bb4f958b52044416e4f93818a3e460e880ec8be7166426a85f30bc13e3e20980fb02453e362748053071d3e2e0f58f8980de3e1e37b86c78fae1b1a7c2c55f0b0907be0eb828303dd3e0e07480a69f03075c37a81ec9eff1de43f086dc9efb1ad43a44f7b896e1eb43ea87988f5f1d343e387ae9ef319942dc46bb8d761f0c2dc4f778c02052c18e4f758b4e197416f4f73882203f40914f71838e3dbe0d784a10dd21f843c546d78df6188e3db86d68c2f185c31186929edb057c3098f6b8dc21e543e84f69884e04c27b3c55d0b093d960da81b3055a1a3c18f4f638abe0ab27b0c36b027617ac18586131ebf1ca43f087c89ebb1944239413789b20812098c137002a04c2317c0930149187630e862f0d2516261bd8f5c8b07160c34385889ebb14c404f83b88f73196c1ab4007800e00143dc4f5b820604040df4f5783be0bbc11782028e033d5c38043d38ad20f4a33bc4990ad20f5a33ac6750d0619da79fc1e505da3cfa3dcc59105811c2e24c83d28d831b04385475b8f121d6a3aac6810af61f7c3f087b88d6b1ad43aa4f598eaa3d5e3ea87a28e1b1f54386476f8d761dba7aac4e307191e9628286b98d721e92391c6bb0e451d5e35c87568e071f5c381470f8e061f5c3874f538d3a183a7a8c7d50e013d3e39087118f8e1c427a6c1df04153d2e27285049e9303847a3c79102931ef43684145828a05240154143828e050c0154f45892a031c061802b07fe11cc238852d07713d0e031822a8d871a8403ec48d039a128c3c586c30f02118203bc07700fa00aa2f2c2570555177e2f284bd0bbd3d0613f8d089e7f04142cf82dc9e7b1a24343837906f60f5a0f5c1d703d53cee0f084c505a608b279cc05b00be06fa79bc22f051d3cd602081349e670a0413e8d089bd709f414082831bd5) (ReplayFast.packedGroup 6 0x430610a82ad037a0c7a82dc0d120b542d6033820d213f13f4123506d810603c2258c6b10961417e32d825d06b5015e02b8086979306ec0784bc583220d625e0c4bb099617825d0c4db040919fe5d090d50cfd2eee05886be97432e845e44bab84b643825d0c67f21be14ec5e24b918efa1e3a5b1d05f07812b4e08d8198951b1e0c3c64a3b8172037a4e3c4db0bc123de84f83808f771a947c2467f938e2a343dd8bc50d5e0dd40e78a3b036e06c41b88fdd1782122c86088f7093e1e3c3c5872b0cfe3e145b1467f8ebe0c8c357836d016e2b4c1968b9102761afc0bf817d17762e8432e8359057a0c242f3867f0d260f042ae8baa9643011410447bb938e23dc3dd8b21056a02ac69047bb9fba2f0454690c121ce2d8c56990b1174205f481d906d0f1643a405c87bb175542c685a825506ea06c40da90b0a1d706d41ba50e99fba2f04245836902fa0d8435f8bc9216e1aa451d837102760cb45c850e79fba2f0486090e5816e0acc06f90d782921e4481d48f791ee0f8c86b50e38ef21e2c25250e185a200aa86fc6af1fa9437612a8ffca1b704540ae50ab82fa42aa86cc06702bd435e5e288f721aa14ec5e450ab86c242aa86ac1d11fad0c4e18982dc8ddf052437747618f061d82869c6850d1619ca868c75f0781433e1198fcc8bf317e434950cd8b461a4a865c6af06e90a6e2aa829aa19301147a650c78a0a431635c86f6a1871a1c15650c1839a3f745e050bf8752091a85ec52f04dd42ee328847b0ce523de7ee88f6a0bf417c06f50b9838a421e7a28f4986c241aa47dc1490f22127a47bcad3178223ec47b4bb38a3a411a47dca8d138e1abc1ba8371036a23ec5b18f63046e411a47dc6af212628ec1b8832d172204ec1b58375036202dc47d8bc9176605fc0be8bbb174219448038ffd20423f947ca859f08fa11dc2f08589078e14542c04bb38916071435f878b093d23ee05b81c51e8a1e2c3af83db175623e62aa83c091ef2a345e089c7178a0f943ddc53b179240ec3c7872b09321a8447d88f90d5242dc1ba8371147606d4191832d172204ec3dd82b505662c845b18569055a421c1068219046e08bc5d0830b02fa179c3eb869302363ed45d985d309b91eee09d903b0f221eec0a4878f0e561a840e288f71e92037c0358069035602cc05b87d716c6045c2b486b3055a1e8c106830b0cfe17bc282857aa16f1aa481e50b584aa1a0c343835b0376421a859c2b31fc542c684390af8d1a0d6a856c17d215719041a750a98d62424a839c0b1035641ca827c4a5209e057a853c067041a0912852c2a7055a158c13650a382fa42860ce86e50f1a127a84fc6ff0ea5427606f8fdb0e261b3a84dc2590a6542660a1831ea12f02fc1e150958cba11da2c3c51d0b0d424e0e7833d06ed1b460e382b5207641b43c881ab0da1424605180a100550fde23b847507ee1222835c17d038e41aa847c6e50339423600a82dca11701040535089818603c2843c255055542160418630a10714742c15081830e118283fc059045141f62778228a0f704f40af50798a960f0283bc63f08c141b60e3906ca0eb064432e8474a0e70d3c12582aaa0e30314155506f807e0822836d03b20d73edc0ce506982fa0672833c095015941960ce8fb70949418e0bf863f07d2117a830c7930f7d417e3af86cea0bb157c155505b8ad20aaa82cc76f0e9d415e31f845ea09b1f0c3c6501d8ea21bc2805c0451feb13641044fb98f3a1e2a02bc05500ae06fa7a4cf4920753e960d787a09f33006c04344b78f6e12da7c7c63f0ecd3dc62ae85869ec300fc1014f458d3612923f4c0c9054d1f9e39e87968fcb04442d482de8fc7078480e47e181823d123efcff504511f762458f708fb70784826477b8bd21dea3ebc1c71f711f560188f8a89431a7c25047cf864a3d823e3c03307011ef63278f988f2b0a0c805429d86da0a723c4c6af0b091d9e2468fa48e8f00dc7c7429b86da0a6a127c1db049d094e0ed825284a3076c128430b86d60c2a109c1d9042508460ec821085330db414c430786d60c1a182c36b06090a7e1b6829e83db075c0f641e983ae07a2161c1dd05850afe0ee82be88bb123422e4461891a11821e0c49107811bb63a386ec8e7b1d1c39e472f8e8e1cba0d7c795035d1b9e3ca86e68e8b1e543b346e18f2a1b82007c745001d1d0e3a287428dff1d1437f46cd8e8a1b32393c7450e4d1af63c486bc8ee31e243b847bb8f7a1eea3b2c7bd0ec91dde3e787768efb1f3c3be47c38fba1f6a3c1c7dd0f051dd63ee87748e6f1f7439b479d8fc21e7235fc7e10d7d1e063f087808ef31f843bc475f8fc21d7a39ac7e10e691ca63f087288f6f1edc3e147418f6e1d02399c7b70e651c663e387188aaf1f5c2ab47318fae1cc23ccc7d50f311ace3ea86b28ed71f543b546818fce1a023dac7e30d011e863f486808f3f1f94340479d8fbe1a022abc7b50aad12de3ce84b68f371e6c25b47998f3212da379c7a1096d1bc63cf84b6835f1bc40d746ef8dde06ba376c6f3035d1ba637681ae8d7f1ba40d7400f8d7e003a35ec6bd001d1ade35b800e8d671acc007434d86d20d321a7c369069d117e246845e885f123c2174431891e10c21e1c49107851276245849c893f122c24f5033846240ca818c23320613d7624a8f5ca02f08c480b500f83c2403a80dc1e32035)) (q (ReplayFast.packedGroup 6 0x4956272804d042143de87b83c0a4a7167c08282ed05bd494602984e90719493e0e5924d8d3e1294925d02b0c25492609e81cb0d36491e82884a4a48b013435946bb8d761d3a921c09f0a620ef2920c59f05bd02f6211866e817702ec05e86b2a47f1f34309523d89b6082a14dc0bf053548ee7e5842aa37f01148df5061a0c215ea91cd19700e948de3db87a68d131a240db8374a46b04147f94fcb86fa3f2a8f9c50323e601ba919c65d03220d6a003c7c10f8a1c743a88007070148c6307922fa05612921a0c1cf06820dda916c1e103be090a915c48b0b621284815860ea4530c3479d82dca44f014c10852258ca211ba911c26b2443130c114521f8a620eea862d0c503d548760b88167037d486e2bb8d98a433138c027838ca42f0c3411552158ca619ba909c4e52219484638186b6a41f0c3416e520d8baa19ba905c09d013e0d6a904c6012249481e12d818d06a947ee07f82c323f607aa88ac2ed22290ae610882b90e0b1c643825205804202b2901c7030ded48062319014a3ff0b0c3a383610b7147f633086630f3a1f2430951fb8e3a1bd28fcc0ff0b2e0fca8fbd1950f4147d600682c2a3e70acc10851f18c5a17823d8c7b70f611bce16187270de547be21290eca3db12ec26585da9f6303ec01b81211f620b027e4cfc900e11b063608752a3d712cc16051e9890e113424251e782b2408a8f2c0150042029a8f1c4770909478602691c8a3bf10448eec58f1ef1476e0268070a3b3182c2db51d780420b828eac06f2002140a7a7c3491e9d474e3d18502a3a3138c28151cf8b3a40128e6c4cb04dd472e7e48380a39300cc8e3c3811f9201ba8d6c03923591bc63ad86f0a38b1aec3ac51c3889640128e0c0330ea61d2c36686b900e20c9428251bf89b60bd47a651bd802202ba8c7c269231e099a3bfc7650efd46ee09e91211ed73dac0ae51b988c61002722c4131c8946de01c91af03d946d60278070a367182c33f51b1899617728d7c6f70d7245d28d6c8f703d946ae027815900e146a616d82d9098a469e00e822ca34b024c13751a3898608b25b1c03309c6013c37a86fd0dee1ad436586b91eaa01c40378503039202e42bb856f16c54686298809f04dd467e2bb8502a33b00c40f6519b8a4e1e628ccd0c703d91b0e0c3864b0d85465e7c381eaa32b124405f81ae8ee31dc437e51938d7a1bf28c8c4f900c608b28c7c4c3003608b28c6c01b014d462e1e28588a313138c1c4518788c63e8a8c2c4130701460e37d87b70b6946062ce85daa2ff04442d482e09e9f000c00282531e9e0b0a8bec59f05b545ee2ce917989ae17828bbc4e3071f013c1c746d7806a048436b81eca2eb138c2825173886640228b8c59701fe0fc28b7c1eb0b6e45b63db86faa2d716442db51698b3a40528b3c03f22cb136c104516380b208928b0c3690c821e728afc1e303c20aa28aec6af21254336355851b0b01169e2d390cc8bcb00ac81c85e4a2b707140ce51598b86174c7fb515785560ab412c821909a9455635986d3024123e605f88f8a2a71a143478580a2a317a409e8430a20f073405c9107094945360e7836ea27b00c40388f8703d944ee0c8865d08e5413634d904ca2530304061802aa1e705f4320834c8963075425850ad8bfe0c8251dc1cd14752f862f8813f06152f560e88bd3867e2f525e6c363049a42b2549c1d1018a2a4c89d82aa952b04f42f4842e9527074487990d5018a092c899913d041a437c54a912921623f741b783370652453c5f08be315262f4c527914d1799453e29d8afca29b0d84856912b0e561ce2894ca9521be43547ee9128a2973f7457c4a9583a243cc86f913321aa2a5489b83372293281429d8a00a28b0af42d682fca26f07441b750f386722f563568376952b451489b824b21be45248588bd50a762a525eac1cb0a762f541b090f2a293437c8a291370a7615045a850f3952a2f54856817d21e545160e8836f21be44dc34d81d1018a44f41069133065245148a3c1cb2285451629d8adaa27f1f9c2525137a27e44da8a1c4a5228344ac397c72f0f2d44fe0e8869506e944de0e880c5227a083489b832906dd0b1e0a1802b058e0c7289ec2ad22771a1c1ba513985960d6289bd13303a20dd435690d5039612943c7872b160644ac56f4f9d8126078c7ce5135812602b2894d1291fa22d2a899c1d1066a0dba898c3a7049144be0e3817f20c9447e192911ea25b2cac895c325027617ac18551299fa215045f15127883a11da892c14b0875448e0e5815ea24317a43074b27827604f4593511f82764472085c10f021606fa7eccf9307523f6288ec69f209f072c827511b8022006c05643139e760c4a88cc56901a20f522d9d0410b6543ee09f90faa1930ba486451178c96420288ac59f0bc143ce879819ca22702e4888c1c51fbf3f7c7a2510f827e17c40d7872d06111bbe37780de9edf122c09e8f6ea21b013410950fd8ad243f2885c39d07ad44260e38f449eeb0b7c7ba85a908e5441e1e091058eca1e42881c2b515554136252904d0ccd440681c82aca1ff0df41bd8470a1fb034415650fb8be20c2287cc01d025943be877815ea1ef1bb43b450f5831606fa860c32d06ee1a1434390c0a1e71b9c39d50f18a9a083414e50ef8dbe1ba2876c16f026143a61b487350d7e0d3409c90e7857a0c72870c6b90f35) (ReplayFast.packedGroup 6 0x352e28b81e704920cd46804c818a2e12ec25c856b052232042bb8d4b046a3e5c1f28d5c9a97357468383a11a9607a49019226990312ec25c856b0522145c0f38245054615dc64086f50e1a344c2939304a68744ac5924c8183d600c4640530584a24c146aa5341940e447c58553398d1a1a1c339522789d2489a0d1c6871faa4ce20d0c6871fa9067e0cf81a303414cfe01a81eaa41b1a34343920ca6734ce40fd533d9fba2d2a99cc68726720dc299dc6411f494cd699a8ad0a6734c3c2b486871fba0dd40e7827f1552295c54c83390652075c4c28a9f154e27d40f48aab153602e435086fd06d604ec88f87dd00d601a40bc86bd82f61af299bc72b25553ede8848fb703414cd654c82b513114cce4b882b514ad4c3e55e930f15513f1680c8fc5054d4cc699782b52655279e5c082af13cd4cbe33f8965064a26da996c995056a2bfa995c67f171e0c9451c5329812a02a255ecabd056a0ac44c3532784723d82992c06304511c0627292550e02140a67ac27719e94c8e2a2867f177e2ea4990c69f220d4c7e2f5922a957b264c1578abca63b27141578b60a4d326dc4b289c30cfe04ec2f5911f0d42072c252878f0dbe1cac3e6815d2256184c0179268a6371b1403753198aee376a7bdcf7b0a853e962f5813b1f494c5e34f931583961292989c6c120951c3e3878210a6231c243ad8f8c8e0b084438282b6a61f26141598a96a61b15dc70a530b960e0acc4cd5309809e4722983c0bb0f814c1604483b88e9b1c643a653038a762c8a881d103134d44b6106821522594c0608282dca5ff2a6c555832513e94bf67ad812ca5f706f407652f9a00201ba97ac1d106ed38764d38b0f85662c3a680cb050566266267fc3dd01e11fa68718b1a83f71a1c3f481fb06e115e60a58215063d0ef61e3858883f707ec26d84d70d0e0dd40e880ab19fd07ee34686870cde07ec1de82811a0215e470e8b528af31a34343866f03f60ef46808281064615e419f8fdd06ea0cb40e08e1d16aa2d3c59792f1a47e129270ec6651c394b962f58612a47f1e3c2f5923e9c3b145c70e4d0185021a1c556866506ea07440558d00877b07ec25d92f883f71a34343866f097a12ec26c83bd03f60a0413b8d411cbe024c97290f483f71a34343866f077a07e40fd92f10cca2c8a978c4d90d0e0dd40e880ab1ad107ee1de81f903f608bc26c868706ea06d40e88b1f0a7626a41598b111a820a9c25d92f121e90ef626c84bb25de0a0413b8d411cbe3fac87a82e3077a3bba977caa925d314ec55652e58d1a1a1c1ba8335065a06c40e880a5211a0d62966c0c5054d482e34383708fd31a1c3f483709cb30a8c2b547e989764b9497d828104ee1fa497492d49c07162470147e9a5ca4bec14084bb0d1a08bc0fd87e91cb2482c9788d3c9cb34bbc96647e984ee0a0425d92f50fd234f487a8e58a5f715dc96b52f999f2380c9708e04a5ef0a4c97352f59cb643d496652f3836206ec07652f18d1a4bba3f4c4bb09720f1c7fd856b0fd20ee2977d13525db0d6c0c680aca5d72c8c58a836114d54b96972857709762aa496a828104ee4ba66f690f51c06482c70252e7806649a6026925524d201ba905c68d078e482c1dc52e3a5c62aa2972c5770d1a1a1c26d866f25764b8e2a08b00a5c30f1c7d752df806e104c2c89044a5bb04f482752db889e2cfa96cc59101f60b0a96bc335163d4b561408cf8a5a70b8c1ac52d181f64a0a967c1b106e947ce02687490ea61d2c7a886cd0d7247ca966c2811a7d0ef6346920b06ae0d6413581910ad20ef2965c09b04d54b260d88358a57b12f425c830d242e00741704e5b850209dc72d47e183761f828fdc59723f517968af85e4a2af3fdc8ab510f891e443a7b7c1cb1edd0b5626782d4a4571a5c915431380be0c4a3fcd2bd0ff14b1e0e690e4a58b00d40f6519586da4652961c3630da1128624584a0a53f051c94f483d8c0220f2960c03103d543ce1b090f2a2e7106c8b952a3807e4a8a8b4c42122d14afe3548ffe9c73138c2728e38a57b0abc43a52bb8aee2aa295cc52704a14ade23183baa56b429413352b39eb604d2958c03903d94abe27584ed0d254ab62cf82e70bc14aae2f58308a553024c04782aaa54f129488283c2a54b008400a80eb014d4a8e11e8fc6a5431a3c34685ab20590ef629483bc80bb01740df529f84360c7a6f1c4131bc54a762728210a53715dc5e352998b4e0b7a24cc499018e06fa892c1e106f213e47da483d8832449241dc83b107a135294bc3e91bbd4a562b084d4a52702e42a583c2a523167c2ed528f813a11ac1dd50f5812609b224ac49521e90d063568340a51b05fc943528b951a127a944c1cd1e894a1e0e3819ca50b1a7c89052838b220b02871c69f0396438c54a528185ce0b7293fc59f0bb949f62118482a4f7136c17882048ef344843bc87c8a4f3136c178822f041144be34f912ea3e3136c17891f0a4ef1d6c37e51ab805e46aa93ac105026949ce01d80931f05461601b9184a4e308c48b3526f806e0e043a4871d01f60b048959022a2db45b40f6526d89b60bac837526b849208aa807c235201d49a67a886c4a4cf024c13552658d9a1d72931c30d05b549862128482a337076c8cd525f81fe165c379525d81aa0f9215cc293057116de2c785b6a4b700840965259809a1f5292bc0ff0585))) (q (q (ReplayFast.packedGroup 6 0x72445b88b91fee2d4434f8b2d89421e3c21f8b450cf62cac19287c88af33f742bc4b29859a0d621e1d36307852c9e34b85b10c1d20a61918f968af3068c30a81a50af215a42af8b391696269405c854516a2073434f84a50f161d7c1e1878f0e5622dc45c8ff70d0e1a3c4148b25a126285a414c38316a20a440a7912d08b210b49b1912b1656052c4149208941b006401280ac94170f8484241a59fba06923e4c7cd0f9216b489048298b520c823b4c041025d1c5e2d685aa8be3020c10a814b259a0c842f882d3241243d41ce80f28e0b1a34343866e8d03171433745f183ca0df42d484d4834b1a1c30a8385034915e630a83878d0e0e1619f8370834b18540d2868727a906962bc85690c2a19ec343909305221a840d28b4714322cec596813d039617c4252878f0efa1cac2188387070a1a044d3870525ea0c8c5f046818a8a441a0d2c6a10af215a430a867b0d0e424c2b185670522068c2a2868101aa4bd415b83230e2e1c6c7a886cb0ed228345058829142206942d687c90f1e128c0e389ec8ed3072c593904f248e00bc0378049009e01349a146818d4215a430a867b0d0e424c14887630d022c923b1c545141a441c4b046818d0e0dc40e586a1094a1e3c3e686150cf6158c2b3829103460c8c19a8b130bd6451c30793631142227c2d687c909a919ee19690c1042a3d922bcc4490cf61a3c30a85790d0e424c50c8b4d165a1a8421f813b27062d048288a728cf7181430a868f0af21a1c849856926de19ec50a8b3716524e1434089a315262c72340c5eb02760dac248869d0d1a151405c81c925261d8c3b487650e561bb434092ab02ee0d2c15e92f0964b1a740e584a50f1e1e2c3e6875f164a4f5c19288b3a28e447c85a92e48cf74dbc34e86150d0e424c2b488b3141a19ec3c5875f252625845498a0891671a1c7ea88b2a7b30e9c12248b38d0e1854849869d039612943c5875f0f1e1f349b7868f0af215a414888b3041a2c9488f806727ae0c9484f92e4a7af0c8c19a8b17252649a2592c99b25262c929ead38116394dbe216829126c622ce34786150af21a1c1b89093066a282434e936e905320a441584d4916322c445984d48af30cb42bc53d385920c723e4c5f1027e1a34347877d0e561f22828c1cb0236414481453d1827a438c8908411248d4f3e0e584a10f1e1df436f85e9027a10c488e815d070e00bc03753cda71628223e4c42f21f60f9c15e85aa8cf7128c81481cb13d918563438fd51fba1f22308c6150cf618423e4c7c9154d4dfe31a8370a6eb17a430947c98abe15a455493750a8a4dfa0d2c69f0bd6183c3e887c90f261d1439484a5034e06941e1922706154f2e55f82af13294f2647c8a9e83471a1c81e81a2a78f025c1354761a22e1d8447c53c5839604ec9d253c38f1a1b9483453c18b622b229dfcfa7075d4ef620b8476a77704f434d904ea77318f410786f2a5e30d645985053838e4bc2258d07f20a5068e0d190df09614ede0be8fa4a76b10fc58d53b3887e3e9a9d8c17d02761f7267ac27f19e9067e08d819ea7274e0433f44b1a76212c49c980ab27121a343438541139209fc33784db25a93dae7b5860ea7634e4c2588687270226629b3c5eb22c112c69c9868727024d9c25882af0346157c7ee8b5ea6cf4e4c0d193b126ce19fa9d8c69f09620abc0d1855d0abe15148838b5a89634e4c343938109614ebe33f911f162512c62588a08a7573f7450a40d38042007406944b1a72602ac25853678a2a4d9c19f84db0b060ea412444b183464eac58e844d27160f7c258903f19d54eb61ef8582a757068c28a855d09362c5c9d4867f26ce17242e68f6909124e2c67753a98a8a4c829d3c00f0ea60e029d2d051093d4e760a58320a727068c2af939d272a48342a09392a73b068c289858307be15742af939d15314e8e23a93a188ee4e7e20b8488a73b483454b8a9f155a295c553939ba2124e663c593978ebe23e29cac989055e2aba9c9cac1055e265a9c8c68720794e3e4fa82b512bd4e36545811b17614e2e535811b16314e2619a920aa70f4e049875385969a0c94594538386460dc29c0c33506e14dfe350910713094df6343832906e1429e853911ea6f70cb41b8536ba6d62d2a9bccd0105620ad44d55377866218da9bac98f056a2a7a996c991056a2a9a881d32d22054dce34f8afea6e32a0408d8b88a6df2c748a38b12a4cb49940375323a64627129b6cd5d0c16357a9b5c9e3055e2df29b4c981055e29fa9b3c6870d1e0cfc31b4e1d9c3a26d615882b513694c2e98582b1056a26b29b2d365056a0acc585536593620ac44d15363a622489a9b0c14901b54d7e08a842aa6bb0b14803535b83521f5a363c13b25551ade03786c70d6d4d6615e92aaa0d3071c1af9068a6af1a7c8a35355827605729a9c6a1093912de25b85b8a6a311ec23a534f88fa19c29a6c04f26974be48e853499eb605329a3c5eb064a184a0d1c1a103454d162ec84dca68712943c7878b0e561d7c1e19343167548e60189238a6830e442b54f6d8bd604ec7b653058cca3b9a6a5c6610f390f660c88189080d07ee01892c1009e3e220d1c1fb04fe068c0fd80ab07b21a1c96b83709903052c18f43d984fe1a1c64083710d0e424c2b48d4b00ce145c196833f261638741ec92038aee35721ecc3d926820acc4b0911f1345) (ReplayFast.packedGroup 6 0x27022cac1790d0223d486a8594896f031c0418cfe841f17ac1b680bf232a1c543e887a1053e183c3228649041e12da2cac687261e4e0498e81a482f30f0c47a81790b2a437c2ae81a5055e0db40d186870a8a1a3c4f2881b1032276c4c88697205a12444e18335252a25fc1bb89d503662f3432093d30e6e273c2f587b48b2b05e434088f50d0e3f549b54179834a0f0c157868111ea068c34381790b2a26c494a90df0d0e1a7c0e5848b06da151434787f3130625c43fa8979205a0cd4320837703664f4c4bb85eb064a4c7c3cf897b0f9210fc4be49b1a6d2298c405c33525e9165634083c302f2165486f81a5055e25d22cac6871faa0694157898082f30f0c47a868713623f5434f81cb034a0abc0d1868716b64a540bc8323064a0ddc0d9859513a2272c89f8bcc8b2b1a3c9e9831d0fb240b415e8823101e44fc879417983464a542ae869f034a0abc1b6854526fa05e44ee89d913a202fc9d841798d3e072c245836d094a1e3c3c5872b0e6a2f3440589cb13a617ac36380bf0f3a16540bc4b5b8d0e4e1a4d8c3c30d0e3f544d84a7982fe1f724d8c1a50d0223d4343931d2706157434f81cb0916069415781a30a8a27249ca8805100e26ec401902d017e12942c5878b0e6a2f344dc89b102f226da4d8c6870d1e0cb4169837703660c721e1c8f5034a068c34389b1078643541b88375066a07040d88abd14b2497c5598abb0d3e4f0c25243c391ea2d7c4d888f514f20f0c53ec32516ad0f0e53e88f5136229e486a855b0aba156434f81a30a8a26ac45f88c116b62d5c95584d50172451c3c7878b0f920f0a53ec8f50d022d8253cd0d524d126c63438fd513620c8c90549b18d0223d49ac89b114fa29dc53c936f14b126c69ac81a503461a1c2a281c326f215749c29295271e26c45bf8b7316d22dbc34b8641092202e41b593b6a71f4e0434f8987156a2ac455980b906d64ec29c2cb5f13561a7c2ae81c30a8a2d5c45f88c116b6129481680b90f1e1f248a39363254d4de65be930f16d64c749b7c3350acd4d669be9269834a1a1c9bd9394a1831a7c8604e1d8a5609a2340c8f50d0e3f5470e86811fba4d92340c56d261e1a1c34050c18396430247ad26911ea157c3438fdd26b14cde34b9336a6b32be49c08bbea66f070c08d93338b623daa934c6871faa49a2996c11b159149a69348687270223d47ee81a5056a270a991cfdd103549a647a8fdd265948fe09d93589677010c3174717839612843c787cd0d1a1a3c8718717224123d63438fd511e92bae192856691eb482c47a8aeb066a126c2af856926452bae0d28aeb11ea0c8c19a82b509360a449344aeb8cf623d619188f50abe440c999923f140215a42af8aeb13261a7c2af82910a8a4aac99b8b3b15b54cde34f92ab01722b6c3c5914707871d7c1e1523f834a157c881869f056a4e3c4c581cb094215dc91f53338abe0ca499a48f5a666068447a524b894217a492548f58abe06940d18687266e3fdc47a920aa687202419287f091eb0cd447a82b5100d4cde0f181e1054e06d41bb833511e60ad440253338342068c2af81a526661a1c0f181e121d60a9a999cff70ff60ad4449530ba666298a881d10315fd0e1e58082b5132d06960d283870d0e0dc40d2833915314bc65ea8aa8a59b07840ef8240a597147412452ab839a12920d2d391034944b626284cb0ad52c2628e93ac8e53124488b864b161105e62f5813b06da1a5c0e187290d7e1e7489592ab02f24ee20d2cfdd03493dae09d85eb1ed51f8e7de80af007e03ca3b1c68d0d221a3c81687e303c607943b14147863a0c6c0a38228968f4b2c1ac41a583420692374d3370dd122ce0de80f08ec72d1c19045678396128481585668e2f0f9c38b41a58d0e06949c98aaa834b1a1c0d293d5154d069634381a506e1159e34f88b2834b44b42b381a30ec606940e583230d3e0cb419a8b13163e228444f902d09421e3c3e493b4834b0694987855d03961a7c252878b152e1d7c9e452958d0e4b3c92f506b8d3e072c2528a9d06c241ac54e525f8ab21a341ac835b03ca0b34135802520591d8e34f8567142e15743b1512d8d0e44b41b8522b873a160a8a1c39d087544b6191912d065a0cd458e867f14122c645358b130d3e04ec828512d86462aac52b8aa70d3e071c4fa8aa1218340a408d9051216b1e340d486e50331427e08a8198a10b077492f4f65889210125a3c1b906b92cb60e5922a964b010409647d983c2079418d4667a2c219041b087d90ccd2c263c187b49173053c24d845889d713ac29045678342159a45bc32d25e91a06340937b26151a060e5869d094a1e3c3e6856d261e0c942f5911f00ce450c1069379066a427c30946158aca4a522bcc2b31611159e0d286870ada4c3c9c09378834b068c30a81a50af2159c227855f0d02157c3438b250abe2d4434f88b711723fdc0e58b2c966f1e3c25045678c2a15e45ea855f034a18542bc81a30d0e159c592855f16a22d14340855f116e22e47fb81cb0d3e19ec59583251681159e2af81a50ace17c62258a168acf157c0d28b3f0c2a15e40d188b711723fdc2b185670d1a1a1c34785f10d03282c5a545f196a2072c2f88b2b064a17ac9158b1f0d022d4a2bcc55f034a068c30a86870af22cdc5924b41894a2cee3e4878e966f157c59b844d16952cde227855f134a)) (q (ReplayFast.packedGroup 6 0x6c45c3923f06b126ee92589ab0d7a151434f855d0d0e4e048838bac937306c41bb49ab8342492c4dc86bd03421a1c9c0855d135626ec05f81cb049a1e2c3af8545078126e63439381139126de3f2920892f7014c109496ba1d21e2a35ec68726f63f74343938312f605e44b581f1171625ec0bc896b03e2414c4bd924b02f225ac0f881cd09421e3c395878b0d0e0dd40d8869f09161a3435e8b8f15162d841b5813b0d8e02dc92382bd0d7e0d640ca8cfe92f705e44b581f1034225ec4e1497f872210ea4bdc1a102f225ac0f8932f12f64dac4b2497b82f225ac0f8867e92d705e414786458c8a1a1c84946cf817202dc5b946459fba1b3c3228687270228da4b3c03b014d1b3e7ee86450d9e1a1c9c08a88917b024c14446cf917a259c0bc81a10c8a15744b5924b0d0e4e044e181c3231a2d7c5d380b712f6019c06d93970d9d25ee343937b0d0e4e045e186970d1a15145c6897b027609149348285259e0d6a4b5d18d266e1a1c2c1837112d60cb4144897b24e6091238bcb8b0e2d22f632288bd27123f745c548bd8342191434393810e2f3f744e146458d0e0dc40bc89b7050a1a34343837503620d6c0d0849b117a077c4b3858312d6156497081f503e60cb41918645039a4e04849855d0ab6492c34f84a50f22052451080d723ca029c16c802509aa073434f84a50f220524510878b0f02122c2a2897f16b20db454187171e9228b238bc69f094a1e2c346871713712a0e5409367150526e624d848b216a054435f8b6f02fa0fdc5cc497f89361a345478b93177a25fc1fb8bb6936f0cb41918645039a1a1c84988bd0aba492c34f8967034212943c881491442019c9bc46458d0e0dc43438179117a492c24d896703421a3432281df050a160c1ba896b038206c41ad8687270225d44dc89c906c240aa322c32d0d0e424c9258967034219143439381214e26da88ec1cd09412d6653b90b916b128860e680db223a02e405b8a20a6d30bdc17c85c7025d25ae0f9896b26d122f6343909311794d860fa8248917b1a1c45e8370a23b1a7c252911d0f2206b49b048bda6de0c8c19688bd0d0e4e048295379a31a2d6a45ec68702f24e0492589670d1a0734250878f0e561e2c24586bd16c22e3c545836d016e04ec85386c70d7e0a1415e817d06ae2e7a35ec1cd09421e3c3e6872b0f161a7c24582b3117a29dc5ab836b0276447c8a386c725ca491c06b806900d6495407d86bf0d7a1c229b7c1a124964dbc322c6870c894dbe19683230d0e4e049b5c69f12ea26dc09d9147223e41448f050a78d3e429c8a353698ab24b84346868703e607d48108673014e40b4048820f0b3a11dc24150b58396127c85a93a4a4974e2433f51978d1a2d04906902c99ff1a7c8cb8b9f19fe2a2a8cbc2b314ee428c5ac5053943a0acc51c49678d0e259c1b8502b8d3e25d467f89b894831a7c9254a1fa3ca2c924e6c111080d25de162897706b1259e28e896692d700940534967867a0cb419a823b0646068433f89cd1fba0e8c27e81790d0e0a241ba8a41012607040d88bcd057a287c4b3896a943f287c5c5cb5f05662efa50fc69f143e12943c7872b0d8e2e2a4e6c1a104760cd4196867f06463f741d18179139a2906343868f05120dd404981b103662f347ca843a939b13f434383750382270c34f84a52056273250fc69f0396492a4b3c69f12ce0734252878f0f9a4b9452082b3143d259e34f895d20a6259a512d19700e1273630992e50bd227324b5ca25149e0acc4b5535985120dd404981b117994cde00b8023014d4636008918ca4af164492b429f817e0a7a98ec35b05bd49a65448b5f17862e9c5c6926917394bee0f8828ea52b026c5bf526983860db40be86410bd612448fb525f820e04ba182c13b06093e867d08fa2a41713c41cd51958aee3bd289fc68d0d0e19bc4ed85e0977b2ef488b8ba287ff0ffc23b4cd58aee3352860c59f05b941a606383d087ff11d41ff84889f6f030c0324cff82fa41925e6c68d06b22dfa5e4c4e3233d2e6e205848896ff14ac1374b6f82fe05f45cd4b6983664bea2b5c4b90ad52d6e4bd8244841f1a34343820e9683171481048b3836622ca38bc69f0e2d27960fa84dc93bb078c0ef828a93b71a34343847d0ce52766146835904dd27560e38fb68ad712ec2b549d3a63e2a024e8c5e9171525ee34686910d0e25ea4e7c5290771272e2cf8fec9383024404781be82f31a1c81e81789363024405649838a5609aa4bfc69f038e2d024bec09b037d25ee27b822c8ccf17a4333497983622f224bbc1b9063923d62948fae82f306840bc4819820e04b23fbc5d70ce11f26009826a8f3f008409746818846105c9504649864a4cda126c697094905e60d2868702f20934157895f0c8b4e044b24595979a1cec3739068849b23d40bc824c87871a34343866f2196167c0d89006849b27dc3439381143905e647a81a50d0e05e49c993ca841f170c33741799fba05e486a81a507860abc343820f13224e044e1420f8b2a05e41e188f5034a0abc3438371041e25d419a8970841f1a1c1b8832326b21a7c0e5848b0aba197c0d282af034615148608645049a0cd44c787f71316083c4c6424d900626ec4dc89b7041f09340be813b041d19163438375036215742ac836d0d1a4a541ad9007137626dc135809f1f2a02fc09d847714f2) (ReplayFast.packedGroup 6 0x50344b48a3f1492290c50789f11fba291c9618a4d14624c944fe4a3f9fba27c4523940d12d2290c50781c509421e440a4941514461abc3c787cd13fa19ec51f85eb27061a7c30984fd208d505615780b701bd504e35783709653195c5944a4393fa290c19a8a30a823194c7f24a43a81a25a44f88f97148e4ea45268a31270207c43578a492076504452187e704960a22a08d40d12d242c48598a22a81b503486a8a4ca81f1ab47ea540da1be14ec52450618d5a0dd24bec4b9098a178a04bc267012e25f2771c2b30a9a1a84830903a9b733b8c6dc53c1a7822b529d8c0ff27614d269a481bea8171a2c21d540989820be28b4c9cd22d20be2a03c4c309761482a02c5f70639500e8168580a423353c2538d52a3af4844108515583b201340ac91548583132c8eb421389ca0c0c28287a31ea21c74109800b058150060228fc6a2db45b471353ff81fa1044769c58f07e536c67698db1081a36aa769c413081e3b4a387c70f04a146be8d792c0a7fb1abc2c0504d838e4132836c0b70ddd17360d983768b7f17342df84d4831f0744836418b831e062a9eac03b27a94fee04c83b8a7f30bac1ac53f78cd612229f5c45907224fac1ea53f18322425420293f0a7eb4afc22c53f383224fc632e83588983130426885daa7df135c2ed418b831600aa9f6c68721d54fae0de843aa7d306ec23b53e78ca211da84ac19121293d7e9a38f5f0d8d195632a865909a94f9606383d4a7c702741dd53e1a1aa029a013c017004e04ba3cfc0130f3d4f7e219841708c64adc2658400a7bb025405353db820a04ca9ebc2710155405620f9014a403107c9005059881a0e0482c83ed891a123c2c783eca7ab025401553d3811e025438551898922123c8c453cb8eba1b348d553c9a0b24f0e246848f01fa0fba9dcc6b522ed4ede027838aa76b1bfc960408d8e1a023412981810d654ec62cb82c0a7531aa41b84f8b806202b4053827101aa3e2a8e0c4e5009a1d248e08f5122192e462518b9108614e5e3328542a0ff41bc25c907e8dd303e407b80fb0dd112de0e884b6a43f027c90f4f399e7208b2064c0c90551033615580cd04554e562d8867e8b4316942d08692a7273d648e840c9819209b29c8c59b0b321a4a9c7c1c506c606729c4c4db0bc53dfe08d815d1efe10ba9c3c1f105fd4e1635692f480eb0114101407380ea0004039537d89ea1a4a02cd15f005640e402c82ac82eb05040ba53798b3a10029b7c54d0f394dae75784131b3d4d9e34686830b011d1628585131f691b5e8d282888a2b1a3434185848a2314442848fb485370a6c47c87450e29143628685151f69049620780fd0dad047e0928005023d464e8c981eaa697013c2bb934aa4e70de49395351813e468489c802a9e83104c47b431382120c4a67accf51e8139662958e5893970bac4e5523585d248d29a0c65126a12d063268b40a64b1aa49c046c7864a1b1a84bc555212d32063008c80a5c313e499252958a524b8287bc49121ed1bce0ee86f2a4631a5c918527389e21352934c3ad0b05410e074828ea03f24f44a183e9126911b604e846d03253cbe797840f1bcd3e2601b8413208616ea569cf8915a6407a279c4f3044d39662798e58a49733f413d8d10a47f013c5de520d89b213aa7a0ccf704f63d02902ca9b154e27d488f8aaaa27f04ec6dfc1c702364e921b9c1d106e523de0f4803911ed36e66df840d1b71441607e840f204542d617f8a8505f1429e2798228a14713948cc50a18836497a771c413081e3b8a65bc58f0b2232da647d0a1191e103464950a18826103c66c50538082107c92f502ba61237c27c4c413203d3dae00a92049c4f163c2dc4deb838e42826efd20d0b8a40b267fc5611f4641a25e2c2a313052ef60188f8903d9081e1e58206976f00dc2099044975b013c0268e26939b16a44e64b9984fe33f25cacdeb1c9609ec6f74b8b838e428a5c3c1df03ee00aa5b9c11b03860c947b54b6f802e008c0564b59881a377a183c5eb060d2b4e2068d9c950b04140974a8383862b4a519c2550511288608385aa93771a34343866f241a17147fb47e7a2121f9c85543ff83160ffa4d5c4f126811cb634f86cfa45e4a1235ec529078e0ed20d0c68721260682348c6910a5609bc94a8097037d19160e69064878723e4882849e83431af40d081790c8a0a343678fdd0d1a3f944ee855d0ab615642c483c316fe26ac0128483041e13521e1c68706ea06c41b8832d1fba4bec1e1872d200e00a416e472d93ba156c2ac868d0d9e408439684d4935705e432292fb0d1a1b3c810828d227e4a542ce84768e5b1a1c3468673041e167c5e2848283433f740d046cf83ea0a3a0d0c687270226ac51b868727061af44d581a113761574367924b14421a5c343938126f61a343438545171a04ec934837503620d6415e86c70e5a1d141e04a218d0e4e045d349bb8d0e4e045e141a193561a1c9c081a1138526ae35e89ab137628842ae8a330d0e4e044f74a33a2121e3c395869b039a1a1c9c0868d0a8a1a3c5178f4901724a9c516838306e20dd4191832d036206cc5158359057a3e5487d843b146528863439381147926ee3439381034225924d5c9ab249626ec35e855d14421a7c34393810a8a441c5424a218d0e4e0c0e584a10d7a4ea43c7872b0d0e4e042ae868d1e922e541b88375065a)))) (q (q (q (ReplayFast.packedGroup 6 0x42c43c381c528de007c263837b06fa0c041b5813b06ee3f7426986d11222246424880b922121e2c35f817702fe245c23b86830d1a4e041ba822b286d1b460e2946f02fa0d8436889290dc71a6c83246d182fa04ec1b581c5092202e435f86e3136d134e0e2892f1242254424880b902fa290c3cb903b262e255c4ad84478672504a1bbc8ff11c604ec1b581c502fa0d84472849101721afc371915a827f1e1ca37813f017220e4a1c88e4827f51bc223819d21621e1c0e2813f06ee212441a88370c820d840be88331fba519419483711082210c342896b20750dde267802928720b7c46f8141839e0cbc0a08377063904fea37844721620dec1be813f02ee05fc0be8917106e11dc341903c888f122c2478491125220e42238924827f42c40e284d30f2e1cf4a1c8809027e1b447ee910911e120261b586bf0dc6238c4db88fe8e7b21247ee91091081134e1b5830121620714267801f097e1334263837906fa1cf43768139027e134c11586d1101220dc41d90ab0876092c34782a8901350e422588e88da32124225893e89a7133c25f84cd098e0de41be84d3107610ec41986852701134e1bc837d212650e4342843b11d106763c381c528de133c25f84cd098e0de41be819d115222ec24880b909a619ec452836b1fba22c4884878b0f2e1b4452186bf105604e409f9093115a1a1421d46d186f60df40bf817d115e425445344d390ee06763c38fdd033a223c0e2837b06fa22641b191090f1a1b944db928d110a4254445419d97661e1ca3784d30cf614fc1bd837d1256255c4858363033a250c84a8fdd1236252c88982770fcd06761b580b9092207140bf819d0dc61b9435f878d02764a2442190a91295134e0128019014a40dc266802506f60df467a826d212a47a20dbd47b004a00647ee8809014a1b44449888f0f0e06dc0128019014a1b4444990370f2a134a449c4cf005212fc01284cd003219ec99282dd1e9a51cc1368cf48da321dc99288a089a71b4444941b7a8261aa42678029004a13340db867b264a0b74a39905c836f1aa41ba855f036a06dca3a8f630d260c4426948098d5212fc012801927520dd40da88091ec6411c11b84d306520824a254809804a00640538808a2832424904893a90133f74a37837b07ca353a3f8c37b24211e1e991801f098e0de41be87f5038e1fc440e86af1012411c27e878710464ea419190cb036a3d8c11b822b24120cc440a8a41103d1e1e858880f0fce092c3c348098fe220743578025099a202482ec26d21d64172404c7f1103a1fd424d801f098e0dec1be90952196504c0da8f631012485c408d47309092026a09867b067e20248a0881e8fe31fc440f86ad1462201a3f8c6a10fea071ca378811094a1e4c2a5849106f20df43f8880f06d2451c3d085eb0bd24d0e40492091029451e1bd837d0c7219043258823102e1aa496784768fe31a843fa81c728de204425287930a9612443f887fb0cf6508c40447f186fa0dec84a8817068e18fc323864310461aa440387f126ba0ca44dc47f190121a840e384a50f1e1f3439592bf0fe24d0c9e29147268e1b1c08b84e50de5520634f849ca2833f7440d869f0d5e432c81e81b50fe23d8c10691412051519e3569466a8ff0c8c9d4547da8fa25343508952a8fb1a7434f894aa8f7009400c80a728d5159e1928567066a2152a3cc85924122182a3bc68306e951d601284cd0d1a194c13682aaa44b0dec1be92248f0f1e1c82e4bb38d5e2ecaa39c6a9259e401aa38c7bb074e411aa37c56906f20dec06883d6a8db15741e7546b86f6354aa34cfdd126519de0688676a8cf0cc41b84fad866217dc18e81b31f59142625c84c50a12500a397c1cb049a1cbc36354658652504aa31c1d11f5951862d08406a8b7516c57c545fa87241ba792cddd081e3c92a2ed4331a9d516e4c882b31575516609d832522454a9e05f8555254d515e4fb82b312bd5156a1b837486ef1a141bb54538d0616aaa27d0fd139e513a8d8c4bb236151460da86870555513e2c482a8a89b0964144544b814e0a3a2e4c59d080d16f62de85c909a9512687e8588a88f2afc1598994a88b1a0c1ad45f58bea18041a252158d524852a21c4db05ea178aa20c26b04ce50fe2978358a87b0bcc098400984ee0a4c293929d00120942a1dc3bf0b11344e178823922cd341e68382931a2550e619b914c87ff0ffc242541b8996506aa1bc1b5055950d694882f6a867031c06083b8a8631644161542fa55202b2a16c55f034122f645e828ea8570a14933542985224b82a13c19501f2048a8fac34923ea094a1d0c3a10b05509606282ac88bf05fc22f477f8bd204f42a580b907821dfc217542386d617ac3d042138b22084a08fcfe7023d50860d28580a73b18049ce541f88c62732a0ec3dd27c905d60e78174a83709647fc4a4d883a2932a0cc4db015d48861dd9417244111a629684690775505e90f905b076d503604c83c9076d4b0e35a9218949b1674525c463080d291e19e914c936f05f41b0819c8bf326dc7bb445f838e128c546845e892f125c2fc4787836a432a3b2c5a705c1069e3258187222e11843c381a70eca0f02070ce491cda0d2473d40dd81ba069c0704a4386d604ec3764461894a2a34230496992d227f251fc6ad14630ce41b8496992d2292c1c2c6ad070927c688583d292d3) (ReplayFast.packedGroup 6 0x25ec26784bf0bba0de41be8833027e230409688f10fd60c9446f920911d204f448487dd11da29e442a412d906625ec014801906fa10f4474848f027a04b442a842b0386129c3f8847911ca23b40bf90628fe30de41bd906911761fc23f5c8330c7e19fc34b87ed12f6102c47881cb087e23a409e89090fba23b453c84a50f1e1e4c36f877d0f9a1faa3eec97b06f60df484a88e310aa05f43ee463f86f60df4320863f11c64254476482386f20df42f485eb12d51fae24586970bd204f49429249152a4dd43d091230b5e1faa407c1cb0499054e22881528e7b10fc49d453d86f20df42f485eb2281054e0a9853d089a254229ec1530306133c25f84cd098e14f42a088b08a7b060c1be837b0a7a121484a8025027e1334137828d004a006405390df0a76252a29ec183004a0064a3580a7226e0cd444741838d62009400c837b1faa1cf20a9c37b06fa126c0a988230306209429e9095090a10ac08a8867128a04fc45b453d904a208c0c181530d36071c252878d0dca04fc29e81150336232446e88372826203c963891a8a7b1a6c0e384a50f1a1b944db88dd05fe2214a0981f1123614f445348dd866a221245bc69b038e12943c686e50f1e1b7c1bc837d0336245c45b815d249204ec81b48b7804a133419183251116241c16282f903e20dbc1b8826b036251120cdc361033522661bc837d12064824492489386f20df49a148678d3620fe0bf87d6906f074434d84a50f1e1b7c1bc837d1faa1a141b78323065205749248139027610ec48248259046060c0a9869b038e12943c686e509360dec1be89b7106e425441f848502fe427c2154183904a060c4374593879e0f6c4a941838306154636f878f262d060e411837906fa060c90485510b251fae01784e101fa3dcc36986b50ed61e641f8854f243245422c9c1cb0d361fac8898861027a448c0ae802f094a1e3c3c5877d0f9a1d7c8a88a950b26183c30984e3009e03f47b986d30d6a1e647aa80bb0a9e0f022a8c323027e154489b87f48aa321441919413258e21aa0c1c183064a21620c1c1cb0d3612943c787cd0306516442c418383961a6c245872b0306164c42c813b0bd61b1c9a3912b02ba183c0ee80fb09ca01340178f730da63d4438e8799094a4a7444c878b0aa245822c9c5930b5e183a0c1c72b0efa072c54a818302ba04ec946418383961a6c245840b005e12943c58797112603e409186d30e3a060c4338187251a22662f586c72862183a0c1c37b06fa425442d87eb10b2060c922912a91271e04017840b06f60df482b8867212a216c889885922c2184c3638a4322560a5c27080fb0092084409186d90e11219e21f89389047208c4384863858a0ca417d482386f60df4411817f02fa252484a8920904721240e5895b0d3e12943c588491046072c2458863027e2372431c36d0d7e02dc05f8f6e90470de41be813d0276219a0a9c15312b621242d6887108461a7c0e5848b06f20df409f88dd06da3f643e88863064a22644879209127e04f498b878b112629e405880b7017e208c4978f3d116d224e1b68949112643fc45b8177104602dc35f4fd98f264c5a431c69f06f20df43079285106b17ac4334153827e3f64211914706fa0dec237869b0b5a122c82e90130d0a1abc0a98845107e209441788430c7e40a41b0836d0a9a1e2c3ce85e90bd64a2441a41538d5e0df41bd846f0d36122c0e584a50f16218c1b0819502a614ec4a94153839612943c787cd0d0a054c942860f0bd64a24946c43f12094a261bc837d24120ca44bb8914a3ef0de41be88c52412233a0a9c68506460c940a991f7119225dc46251f78d0a0db43ee80b1017e3cf448889771205218e437885110c621ac889836d0c7e4dba809d01327022132809d05d22b61a6c0ca8fd52702404c8fb87fb10f602dc1b687dca3ef009400c8151014e31fa8a3c683228e456e9c08826a28f1a0c8a39381112d451e34d85ad039612943c787cd228e4e0c30751478bd217ac9c0888986f20df444492091105444e1bc837d0bd217aca3c50a9827e2142831c55523ed41761bd8eec9fb3108c7ec5037927248244834fd9884e0dec6e84f6f904606dc4974f638a961534494946f11a52ece094833705ed2a3609f88ce92f70db409f88c092d7237c90488e88e3f0c0c9d8871f0e0621fa1fac48f091a0fd24abc0b912122394a3788c0921302dc05f8807036e239245dc0250032029a456c233045522a69dc8748914315342a5892d28de2362449c37b06fa1a0c354846f129121fe274897a90ef1a2c3374867921e482449f484186d60db446241b786f20dec0db483986f60df49f347878aba0dec1bc878690570de41bd946c9013071c34d9063151a12923c3c3db079d06de1ee9068827f04fc0db81d115261e1c8588fdd06ea1a1c838824b10aa23fc47187e711e11e1e5068fd8836f435409f419d88f6489209fc13f036e067239ec0a7242106de0db88548acf0cfca0944d38d5e4e020dbc1b7109a0cd47cb88670ace21bc1bbc6ad06e1067609f819c836f50e4412419d909a19ec42c413fa8f61e1c0db819d027e0ddc26988df0cf621fa269d0b128de0de41be8fdd09a624bc490890f12a202e41b4817d2412519449f89570d423dba269c4d31fba42e4484867b111d1b463c686e5136d134e85889010cf622121bbc13f033a)) (q (ReplayFast.packedGroup 6 0x7c1bc837d241242dc22c461386f20df448a9209120114f603e837b06fa14f4309909511c601f499288848c27164c34e8fdd0a7a184c24e878f0f9a164c00f837906fa1aa424193a9216e0dd419184590366183c21d85ad0d1619c209fc2b1056a04fc86a88008c2704fc46990d50566206a29ecfdd0b261a7400f802500320dec1be81b7212a12046a9853b12a212743c787cd0aee184c19183c3a26e029a0dbc07d0a762482058c01f28d2007c05889350b26217c028878b0ebe04fc46688f92166248c0db88128307009400c837b09064f8490840b1803e060c49b807d1226194c2c9813f119a437c40980b1078622ac32194688787133c810941323e20a3a0c1cfdd003e01f4489859306fa0dec84a89311266060c028878b0f023e3a0c1c01f10bd01f600f83c310be14f426784bf003e01f42ed859306f616c478f8183003e01f42444667864a2cb229ec3c300fa21c2243c49120c50f0e29e807d003e0f0c24384cf097e176c2c98667030614f41b085930d2e05f400f8933038e4192333c37b0b623c7a29ec07d003e0f0c2438593129214f44a880510f161e0488b453d803e24dc4a4802900320df422a812f1092046c94b8445127d1336255837487873f741e1446f891e199a1e1c07d003e0de41be848908de43fc3458683037210ec00f903d08b101f603e8839034f06c47eb407d9fba01f20c3c3c31ab102c6012801927c101f61a38593016201f44a08187115e0094266813f04de14f20c3d0df102e190c09f88d080fb02c486f81a70b2602c409f8025068e1334137853d030e192c39486c300f91ca6352801f099e12fc1bc837d22ba4c9424183750bc206cc338940b08b101f634f807d0ffd1b0e43d87fb0c87073488e87910292505229ec02500324354053828c834f02c409f88d3034e20ac3b08928834f04fc469876107b624a2058d0d50b26007c1bc837d034e190ca3780b1126a252c4a188d5103a1dec2458187016e073449e911d24121e5c4858a430896210a058c1a70c8651bca3e83690b261ca4246864b016214f47b187b50f064202058c1870c961234a37947d06d2164c00f837906f612743cb87930d861e842a2854d07ae233440080b10ef607348fb88cf1486112c41746c38bd217ac36188928e53250446892c7102d069ea3e813f0e52152c0d38941220e205a394c9430ec223520d3c1a706d2164c29e87288c8751f41b48593003e248c494892b124e122c3bd864b113212742f587930f42153409f88ca8b27190c86a85928c873f744a6886f038e0dec1be895b1e8a1e2c3c687810dca3e3c4a29095136e24722c9c81f0b261cf432188d88e7b3f744a681cd1fc2127a2c9c81f0b26254c44b8647a85a4ff41d387888c87207c2c989530c86191c35294708c8f3f7400f802500320dec2378481014e354a237c37b06fa122423746438abe1a0c3f890468b273f744a686a111424b1c46c946f220e24b22a8cf5922e911e62068ddc878710346af401f803e11e400f8551103e164c496813f11b2114442281c90785164e24d85930f0e51f22c9c01f08a221142a8881f0392129400f87910292190c496801f0aa2207c09f88d9016e114442281c906f20dec06f92c7112e06842c946438f161d7c00f813f11f2236200fc451003d131e3549092825b072c923401f887e113439e801f099e12fc26684c7107604b449e93170f161d7c321946f036e233c96388148c87249447c8a8c825b113439e84cd098e007c25f84cf1076072c096882312721fbc34f840b06f20dec3f683a91e261294780878b10c20eb421287810ece3c546e786470c861fd682584e320391fb6226873d099a131c00f84bf099e20ec0e5812d104624e434f84a510c21e3c3c5817f0f9a1d7c3f683e307b6205449280b908c219f633e83c08fdb1a7c1bc83af09fa14749a388888e7b007c39e4193839e432a0a9c1a1079d007e228812d003e20cc354915a80a31a7c814401f825a007c3f68823264a222a00fc0510fda04b441a86dd0aa2054c2eb813d091e10b44118029003e00941be813f0d521fd4249847f03aa3e5c21586710652194c420819311ba4d240c38bba906b014409687ed0bae04f41be855102a61fd423f8f9708560c8c86d47f58d524e044474551a1aa04b2028c12d027a17a432f840b0d3e072c02880d50aa220940af84a10f1e1df43e68a9522a2183c30983eb009e201c2dc87c50d964f3a028c7ed025a072c34f813d091e014408a9317107e1fd2028c1cb027a123c25080510feb1e3c395878b0fea20d441b86bf017202dc42e946f10a120de0bb818710b6401c9ae82bd0d8e216241ac36d215101460e585d709421e3c3be8a9507d61e5c34f813d091e05fc0288a7914860da41b6813f1192218c46240518816014499287fa80a3072c250878f0efa4544028865f017251fc3968a41100f47147aa47ed827a04b4411897b10aa1fb44768807089a23c434f895714f1208e23e92248fdb215409e81c3089a23c4871869f0fda25ec096865f081606dc47288250fd6208c3968119022e11f42c788ed0b724c1c53c482586460dca411c13d06fa1a7c0e5872d248e16b49af47f1874e16123f5c1cb02ba1b7c59b4153838607243fa412d82a604b447f47dd86f20df42f488348c7f22a43e34479889a2532096c45102a618fc33f88230d2e) (ReplayFast.packedGroup 6 0x465a3f6c0191755185600c86148ec700643b1468180321a023f0c01925411f7600c91588bcb00642f2479b803244a23c3c01922ad0b1e00c82c68f0700647ce477b80323fda3adc01921211cf600c902c8e5300647fc45f3803217ca384c0191f69050e00c81428de700643f041458032051203bc01900ed00ae00c802a89ab006426a46e3936a279a361c0fb0b221bca338c1c70dc5199e328934e89a3024c5e642d589a20b52321c6af1f0905d619781748c7708c483f437d80320a441be90388c270dac7d2459383964f4229ec1cb2461130601c8f80897f33fc9f243e384e24cd21bfc36b221d0b562fd82d4849b070c126435fa0b63f12139c13d21dd06760b9808682ef4c5c052c32503021e3a013c6a72175008e0d98320802f3f741f18177002e0dfc43a4017833a009c0bb81df0046005c139827921aa029467b427396de12fa0cec027033a09d413984c0833b05dc0ce90d50ff906760bb837d01aa14f2013c17706fa008c00b802721aa0674052835f0a7b1fe41bfd325113d0d7e0f18d08804f009c13881e503c605dc817837d0046005c29e80a5101a0abc684402783c6077c013835f1bda09c42c98b6f06fd164e0f1802706be392a29ed0d502ed009e013827103ca078c0bb902f0a7a164c1b98335109514f61be90df10d20ac40f18e4a804f09c40f281e302ee40bc1be8023002e029429e88650fe6184c2c980270c8621b2309c1e31a1914f61af84be89830df40ef81e103c637bc6f682931bd106de28e824482ef13041f18875036e13040bb90df112113060bb90df07c607441b78335113e23cc0dbc37d03be078c1588b9482ef184c0bb86670d86067442b863b114505de33881df03ca05dc17c82f7004e109c26041778cce19c4a09861311e61a641be854d1f2e201447780b7039a0dc4356867f02ee291c41841778a7a0df41b681e503c606dc1ab835502ee23aa338c6670c260cd40ce8853113e18ee1b1863a8c27199c4108613066a23f2309c6c3121a0e14a0989550ce2184c47e46c383ca0784196831a8ce3211c0e4838512b21a741be82b30a9a02dc0f281e3064a19c448f8fdd01c2253c19a853c8ce31a741be854d06da07940f181b706ae0d544a381778c7205dc2468fa48ccf06741be81df03c61fe45ca88748c7709c40118017014a12fa309c1e503be0cdc95f8bb3281117462eb8674804f07940ef833906820bdc17c85d1004d164e44f88e106be214a2a7c1df03c20ea49ec453da62e1e3c39587970f16122c1b585eb0d8e290c470834b0f39133e73983491c9d0df61be81e103c6457c9f682a6897f077c0f18d1b19f20dfe1398d0c86fb0df41f1889a86fb12fc461837f105a133c46b832510f20df445f81df03c60cd46ff827b1cad133e43c8271097e230c1be81e50046078400b833f17aa02946818d37060634aa25fc4bf065a21e225fc1e503c20c6e18d83190d0a17321bfd439117d0df645f837f06fa231c0f281df117e0be417b84bf11b60d8442744bf8bae4afc01343e383be078c144437f866a21e21bec1e503c60dee1aa81b128ee0d5a0dbc191036d0de6345868513720d6215fc69f25c906062f5813b0dbe1cac3e6815d0d8e183c08a914482b715a44e741558b2213a4019804d03b20c0c43f87090e0e1c0c3ad86cb0e461e6c92891b500de4a0c15f854f0172056c0aa818121ed0d7630c86250d250cc604a908a857309dc15c4241996e32ec2cb8cd8836f07940f1865d06b9067699b89dc80fb11dc2388651091100a63559046803300641c2801908ae0064229844f005201f44138883110e223c09d81cb274a046c426402980320cc40144183850a092209fc1f1048102c62c7840d22dd01f6191802986ee0062012c63d0c761e6a00fc5eb0ccd00660c180b1003e133c25f80190bb612240124019805201f400f84cf097e00642f081b711c5006603e8029033a006435281830b2606dc48c813f290224443c583a70ebe411c47c88c8804b0dec1be8f19081a3c7a00cc37906f60df46a8802500320dfa1bcc0b1004a00641bd840f06f233a41bfc0a7033a0f8c0144379803e12fc88a82f305ea0dec1bc8271141a33ec1418d3c86f306741bf837906f634bc75f8df9117603a406a81fb19650dfe058837f00fa0dec8fd8cfb1c02209445d419d816201f400f84cf097e0dec1be8f110c260dfc2078f171b9e178488a82f51d8e382c775828323f5060e00f837b0a7a067433881831e2519c61ef80288c270dec1be86128a7b00a4058801f099e12fc1bd837d0bb614f41ef8613881a3c4229ec37b1e2e129c78f41b78ca6408209fc787005300a41be837b00fa246c84a89430b26007c435817f027e252c222901f127a11743c2877d08aa2a54421413f80520df41bd807d123642544a1886b02fe02c42c9801f09361a7c241813f081e1f5a09fc37b06fa3c62014c13f036e00a429e41b78ce206da014c671027e02c41be861315a600a408a85930d3a01f40ce88391232216c0bb87d68c2719ac30992cf1071184e00f86128ce304fc29e837d06f6425400f8fdd090500a600f80290032120c22a812e8c270dec24184a71d3914f61bd8e9e84ab1aa4337413f8b2614f409f853b0fb904fe2c9853d06fa01f42f485eb0c26179c1bc8fdd027e19c44528905087606e47fe825523ee0acc86a88928ce3))) (q (q (ReplayFast.packedGroup 6 0x6cc0da831f055a1b8c1d284fb1e660abe13f82710496230c45b88c905620abc15a8b8314fe2dc43f38b7c856316541588963064a26b2464c26510a122de3f8913904cd21ae13f827101063e4c89b81d125e60cb419a837501da1a0c0608f3304ce09ac1ac84bb099642347a647f584e22324055427784560a043fa88b710d609dc72f467182fa19c22cac98113ae278c4f485951365232613f8043148e3f74138913703a2435425b89b1065a0cd41ba820b0d0612ec056911b1ed63ebc430814d07ee12141408eec91830e9c07948b784ee327a457c5891a9d220e6a0886b91920ac446047f584ee3882115c27f04e208ac26c8233206204dc19494672826409a31dd025070114e600b86a50e8a19ba1f1c68306b1098631b90cc8457220c31d827f04e209841158abd115e3ccc9fe88d30036260a115c261110618ec11583878abe4ff2115cfdd04fe09c4985822b27520dbc1b8838703621a0c35683632206230c45b8ba11a8222dc2bb860b27f22be44358ae2845709fc1388f3307c60e1c3548375036208ac10182050022004c25c84bb242e51cc136422b8d520bc41718329200e19bc297826d0026006c05784b904550f8e1f1828104fe09c47ab82f105c60ce419491031e8635046738d431a5634ec29c84130b5e07743fa4261910609c47998261104a0a044418d3c84c3220c13f822f1186098431d8215282645341b886ad2661098613f822f110618ec13882611e66230ca09836f270206c40d986850d061ab446888d70dc5225e00b86a50fde1602130c27f110609c410c82171e660a841308ffb050234f2130c89704c21fc246bc281116d234617593f9063a463a461c2811a6d22de45b8d4084eb34dc13a8d0a84c306241304883a7ae18ee13f827111ae0a04138863b11a2230c89b81d1110603b406080c324463cca46dc485091219549de48d9887e10cc443c07d0905220e13f827120660c041188f61110e3d5c1718d4319ce220c69548d789b208cc1d387e291a708bc1149223044a12e400983291e99234631d827f04e2230c7de8feb226e12e419482269187230c13f463b8c760ea4138827f1f26230c0218fbd034650ba31dc27f04e22344469863b20662356194913691a709fc46883af11864b82468c0c501de031413f801704e2010c46882312066039c3f184bb03464aa402c9071028643d40c481be84c3098442848d184e20ebc27c88d120e20d7c224817891a309c413f88cb808644d2428c01703f22142461c22f226d09fe465827f050209dc6f688c307ba380a465c2710156232a467c43320312336297835c919709fc96a48c991820ad497342d785ae1352463c6a928a9231642f84d491870a0413f8e049183013427280330e02140c15792f8917f11241cd40ef83a203ba45dc04d09ca475245bc60b1a8522c627b822c915f504c55e48ad820a00aa455c67f14fa2872454c555220d229e5cc8d20914b1a143478584914744ec8d048a18d5e3ffa2d3c5a705b9227e171828e831b063444dc18900552266355851b208d19661d8865927d20f5a1bcc2c506f1225e12f818d215e0aaa449c3c52031224602f805b037d223e142923c911710749bc48898b1e0fc2443c03f28312216316834491074b4443dc72510f31d448c2487589ca47ca3a3c4131fce1d1a438c021026510a62148f3490d300f4434486f96b23792436c5f726ed21ae320836120991a261dc83b70a5a11ca02ec68900b9015e34480568f971a243e5435d8d120d72434c68925f9219e34494608c3b1a2430e48658d12487204bc689012d1d96344876490c71a2494c48618d1227022d0c6890b41217e344939090bb1a2479c485b8d124aca42cc689255d169e34485a68f071a243c1410b8d12042a152c68905491ef634487bc8c3f1a2430f46178d12185a349c6891f3517b63448f5a885f1a2434941bf8d1206fa1f5c3eb0bda10ba42bc4292879215637b86b923a1214e25e852090a32ca426a484f850a499c25d820a909b163c8cd484b85e245921bfc4c50bc10ae62bb82b8830b06141bf4849a62621fa423c03123b5178e21185e2908b004487c48438c524452420c4d904662c8241fc4ef1159047e01b811e90771e440a488328b9f04f4096449389261a9c32987ca8b9b1a942c2437986520de44bb831d0d0617322e0c5cf0b82135241cc6a50fde161240ac4d9102920de2c886650a4e16e43e0870d0e3a47d22a8c55122ed0fc607e840f07e120d626b862b24fd19760c8865d24660d644128f952129161e2ae83db0b0d20ce0e680de906307144db482f8f2640ea416c6e5271d018626b85e280bb018402e482b8d4240a2413c1910cba44ec20283588fef1aa43fb4825813e14c4135482381a215a44f844f78d1213da410c0cf0055207e19c93a8903b167440dc3d9200d205e0bf81c708c1205611d8fce8de310848bd40018002002c090438d8de20e321f9c0fd07e5204e328866e853f155414f46378d1e1a1c31b41d783ae464a406d31110fd1f2e278937c8eeb184420a87750f95006600c93508b7b00642de450980321422402c0192201200600c89ba8fff0064a0d45bf803216fa3fec01927a9195600c86548ff70064a01418b8032062a02cc01900b1143600c850c8a23006428847f9803242623a2c0190e891fce00c8dde8fe300645c347ef8032) (ReplayFast.packedGroup 6 0x22ba00ccb831756077c01f805500f22a4c0e883750d0602bc14680190752353a057c03f015e12ec1d48059a8ba03ba02acfdd05c600fc1d289dd1246278c80b8059010e0a3402a8bb31a9e354c1f288110cee2cb25d9d44f16412eae5c1805713ba0eb41d4828f17434aec6ae4b99a4ee3e325cad3f3243d20469f98810970f16241464b83875234825bec9cf08d210ba5b7c467080d0d461a882e1a39a0b823fcc2590ff12d6682d8ffb0ced2d1e22c8f77283e482202cc1a500b24c3a59dcac705192cb65bf83d6958f2b1c8d04b21a43e4fcc8d04ac7a7e6490a429c4c510a50bde7278eab1ce6366c71c82f71d1d29f65308a7d14c92af61598ab0951b511c57f4a7d94ba447c4f54a7995ea2c0457c93bb1401283630a83d4855b1dec15649f18d5243aa4f4d24b2409279e244936a8ff3088426a45ff8bfe1fe24f1c015202127761d4926884c3146c130496b8d2e25aa3f6c1c30fd9275e29f930291c30a844704747806e1d1a40ec41d103920168af88049003005c40049c180ae50823ffc4bb0ffd26ee02b8b948f0f005c3c34729802e1ca215bc057056d0aee02b82ba91bb1a7446e49b9850a2cea13bc28504ed19662b08658936b167c940483585ce20d24d6c01709a92606017915492f707648eb448786da121a4b5c325266502360ed808c8dd30dac37447ed827a3dfa2c9c69f0b251f660f287ec858f1f641634963802e1fba4adc419230125661e992e0834b015c0d242f786921b0a164c2c905ed008e01190ca9247004c7cc42d783120b5a00cc531124600624abc28903622ca48d249399b6e104c77049098b3e24e23d8c31d0fb2050a18cc90903c20c622a1c7b10a85255612e82888ff31f643fc47af8f5e150a16bc01705ae0d6a143c589050d254e4a388df2179254633a88139026120a4a7c5d30e790b5e12e82d706b123f647e82fc929b1624144494ba3220912140c18b005612141404511802e144431590209293026c1374947a74212124a2c145086601924a1c28d077a354a286c50d085d142628d922d0d4a454c28482610f7a16f24a0ccd302b2376249fc13921b222ca24bc497085d24f6355850892771a9433949398b3a044a49bc0170e1108161138205044924d62af84f2926702741db46938d260b82498c51309a91fa658e867f0fd22822497c85f22f124b6328842e925712f498e83209253458c1d284fa8c6f15642ad85c10c6d249e27b8226924b050c01581bf021a0c82491c18b27c51d865628ac7155e1d8456645fd8bfa13ea1cac5fd0729248623a8477082e401248fccc719164b7c658491d802e16f433747c98972130c3e480ae9237130c1cd47238e4650c2488cb471221246625c84c50bb5245e6f982831d1d2456027804d1c61244e2c88e16840b12e48de4203840a080c25d80130771244613482670976004c057490f80ae392413e8e7a921b015c693479580ae1e5468d490b864a262a484c5ff0639241e29984d4920b21647d5490380f24222480c4d91f79237634f869717c504960ac81248d2710bc34988dc824f049c01548ff8d1623fa204c10b081123fe29985fe91fb45fc21548f38d4a1602478c86101590ac600d82b091df099c134801309763d32436c6ad10d923b642f85e10972180a475c891044923a63448d5291cb469c16e48e1836a2382471c0eb01ca06fa470d3c70986217246fc489090a105c84a486f90de104c79648dd8cae135224bc4970bfa135246bcb93064a28f21cac39509f5234e33f8b8926ae2eba1fcc67f147a44ac5c9414d8b56042c1fc814c91a30d7c1d748c98c161542461c41923e122de20784131ac9220e085900490d733cc2068cec8feb446492146e388263b9a2ffc5ff0bf61352319c18b08e9189e296842e8c4312ec87a461b8c36189c21743e3821616aa158c02102990a06085842a84ff1884319842e84ef50ac25d8fbc84eb00cc9a6422b82c605ac0df4179a6da34e202bc27f04e209d402b8feb1ec204dc140405784ea09fc138827700ae05e47e380131e6609ac133852f0456504c86582e3259108ae987940703470ce489b417980ae09dc13f827104ea3ccc140803f015e12ec0d1826904d64ff404d930f226e074417183e306e9015e13b8275045609fc13880571e66165419c82b102f21abca2a459586de0dc40da90c285633f1c00982e3067205e4a0382ad28aa09b40dd83e280af09c413f822b04ea09dc1588281007e02bc0d182ad037606d41b7833700ad0ac600b80c5055a068c3bd80af002600fc85292f3165109de13880ab04ea09fc13880431f8e3ef425d822b056250ac13b80e91cb50ac60d182ad0552031431742138c16084a157c39d1f6d09d6115827f04e2291c15884d90476147428f913706de0dc40bc81b1036606d43428683055a0c7c157820b1e9a004c00a8595266209d22cad2b504d60d6415ac4cb05b90abe158827f047644dc9eb8f331fba291c13f8271056208ec28e913727520dbc0d883710d0608ac28f8179036a0ab40d98685063e1b8c9eb850f056a099c00d82ae856b147c0bc82ad0a1e4a8c46488b707460192158ca4704561fd443582b1056a504c1b7837103661a14356831f2662230a15ac27f04720a06115828118f6220c68142b18fea21ac5238fdd04560cd49929381048e504c1b786850d061a1c356807b0362)) (q (ReplayFast.packedGroup 6 0x37c647b8df09bef23dc6fb4cb784ae32da73bcda11d62391473b47fd802e47943fe4f9982e60062041c0830103020400c49d18bd627427c2ca3912ca0acc50e4f8195822c0415989969eff0dec1ad865705b93dc620e91809edf0a9c9f682a8858f46841634f63a89246827b0ca8113de4d5c5444cb786fa0a9a47ec217005517f647e90750bf905de0e58176973b2e14516935717390c1e1838a8906c22f0a183c67f093a32dc3c7878b06921cac39a830707f243cc54048d391a625a242ed2f310b9252e196894a907720ec24e4abd957a2b6a65bc49d196e1e2c9ab873517262a048558b8496b70cb45ad4f5b8d3e183a7acd2c7157d3d5e1b4933a90eb21d43e34087810e0eba7aad05b243e19da685c1e30542085c12b8d0a86570cac9704f47861a46a279ecb25143e040408188e2965b2cb42f04f399b02371c64592f71aed033e1e883cf019e429a79ac43308093cbe8c883ae9e5b08bc7e14f1f82de01149ed4f1982de4f6a195c32b23213c4688583e48d831b049094e5da46a3fcc08083209c6f3a4c510ce371986397497b8efa8e530aa439482a70d1e1a341be8105144113ce1be82aa844b48cc90383ba80b74b8411284f300b60f5a3d0c54d0f4120861e583ae8197032c4104f01a05e3ff40c489b49dd723dc70945fda4760bf227dc68709f50e661cc85fc9acb4a3c6b245b38b660e02438c01310e13b9e8c181ea9dc3050c1904cf98d1a33e272fc01d242d27362d0900887b348cc4e6835706aa16941ec47e5939a48cc3f2446d821e11b272dc36d20d92b86579836115c1395e5e18a8906c22e72727c68b0d1e125a708c40f1c2139265458bc706c22e7a71cc67f163a2c4c5758a089bc33cbc209840d1bc138869e0867e90d722dc4354e05886a10ba701c01b139d343602684e51a1938061ed8f709bf707347ef460d8d3e48bc34f860c930303ec4c04df98762120a6f7c0370066322a6f6c7090cdd258e35289630b09180e21c86029bd306942c24de3874e34826efc73d0b0935961e481be9aa3189c7d14d3ba35a37ca5d9c09f17651c06149870099ff33fc8e846e38dc636ea697c961134e268c575899a813302641dd4a5d94ca0c9452e4d2b95562a9c4fa8aad0e5e2a6a68dc4250911346625e8f4c92bb07340e3895c9a1b400c2814d098b86174c26a4ab5893e3d1c4198a3b016e2ad267fd3b50f5533ee43080a6992b07fc26e4b6f80863fd23d7c7af07012ba602c82dc94fb015c68c4a79954e295c5568a9d12b33d24884493f90b21352494d1ad1929180e21787cb0c0524961df925c80db00cc0364769806600dc64445ed8bda1da2095c9592031049e09581269227224483e410d821a0d6a483c53f25c523fe30a83ce9137108c244425f86ae0d6412f889a90d306fc0858b6e88131214204842a890f070c2434783922637ea22ece11081a385a1cac56924150bce0bf845c810f0f4c80c4019875a006203cc18b08ed006604380790032039c830414d8caa11ca057c68f11fd01e60578079068a24a2084c4b9209101e605780190076053417983a5010e03a403c80e701c6028443480170eb6050c0858495037e33ec25f893321aa3f74084845908160a048b38a7885e7053400c803b010e03a403c80e701c6028400b8fd50eb6050c3428495124a488474e414d99fe2eec057c087226e02bc00c808701c6039c03c803b05de0b94179801706522a4c1ba87830bda458c34286830d0e00ac3fe812f10c20ac40a6839509ba241a057c0af125344dc04340af8032021c07480af074a038c07380790076019c1918d0d01420ca47ea8a9321aa3f7434a86850d0e005c49493e50eb6042c6848459081624fc68985c70bb2108c144901b14f3248c706493f8816005c3ad80f50142437c14081bf027229e48ca931914fa065c811893f209e1b745748abb0ebe02fc83c4d0d815e015c03383291fba4812057c087015e44da685c059005502be0438a930032038c073807901d20ca48b18cff0142005c3ad8059015e344c1448bb31d3902be00c808700f22a4c1948cff1faa1a0c34380e701c6005c3ad810b00b21a1417e85ab03fe0a1400b916301d20e9449484d50a4602ba684c145074a10ea67fc08700f200647b58017003203a43fe8e9c99f70e949044cf9872a1c22043c019007646340434cb7947a27bc3f38a2c97c72c749d78a089777015c54c4ba1a18e07aa491c05711ed14b631383b48213050c24a848480b3043408481be80330ea400c40558c4e0eea00ccd4f00322774690805500b212ec837828f0a5a14a45dd452d80ae2e82294c5290a5a187ca0340559a42248c6a7801913ba015480b944f05ed015669089dd00aa0a3c98740559a420e9402b801900aa0a2c54c4bcd9e823c3a409c81309112eee9c2940700b12eaea2b8a00925b1aa44964b2da25a217a313c5290c4d27a69b5846315a5278e2318402915f00dc6704691881623da30dc62d1fd114be30285048a5737cc7558f411b350bde568898905662aba163c3d1079e44640da81bd0d2103be297852b0c3502be17b8ea880ff378c798401987522e0c1d280191f2e27740338d4f115e02bc9c2807f00f24bd454980ef00b21a1441280c109760b1c3f189e8815f0e946a780af115f0dc41b7828d0d0e06d41ea8588815f4c3c0d28055055606d41b74055a232) (q (ReplayFast.packedGroup 6 0x487c02d4bbd882620da5c5ccad0faa37d2570d39516452ad600a8d1894bf2b8452f498d83c2018c01549499dd2330c70349339c322ef466d48ed91da10ba04ec09d07710dfe25c837e924f393c21d40bd8d0a1a2c05e90d28573249c8e48c9b198a327c27282b8925732a4712804d124f472465445dd9e023fbc2ee48df95a214ec56a406d80da00cc8e544fb89f61352235c46b1265197690a865d0909236e66e8bbd1c3522969798f9311d51f860df8059013519b657493c7021917f62b78d4a8b57453c57c45859c4638b441b8e1e8a8b3a4c7578e75106e3942296cae315660acc4c6419195b64d5c57c40238322005c21280230d4a19b41fec74526cd008e1fe851d0b06008c0c883fd0a3a109422885fd0d5e270450f8d2480470ff428e802287fb064420d8425089a113c22885fd08160ff400b86af0b06161428987e1068a005c35785850b06144c39e82d3020a3d9c45290cb03623dd429643fd8bfa11442278191084a0e9c9fe83fd034a02ac69243fd874e4ff4357904722a60d1450f8845051e429c72e419183220ff4382878887fb0ff40c885fd0b0614743578f67114a1134205852d8a5a12146a78b6f015609c477543fd802e06442c185130bfa113c22886af0a2a2294217873d089a0ff42158ab50b0614741a288a5002e144c3578515085e1cf42d582d30ab2190c2a28b6f0dad15162c1851d0d5e3d9c28a88a5085e15142c489cf0516004c7fa45458b06144c285902c83231abc0c883a726ce19ba0c8c19101561abc1d3904722a606444e0844f07b60f7c2fe8545065a236c32e84850a5a3a7a46dc5fd07be06441d386af208e4ff42ac82691e6629ac9758b1517162c722a2c6af1382151420b8d248a8b10ac2a288df090a162491945458d5e411c9fe855904d2151449344f589ea0e6a1dec043041106461d380238752113c1ef80170d5e4ff482387050ab6008ca168191252a46345ad81f511b63a7a0c8d3fd285a1c149b38d2521960a340d883bd128d008e1d393fd0ab21abc8239153089e11442fe8017068a064426e87fb051e463485386d705a6008a0c8c5fd08a2113c1a283a70d5e411c9fe915326ce064414291e5231a010c86590a7041206c40d9892a83230e9c9fe870507be064435e84851aa506461d393fd0e0a4d9c1ef8949246606441de93a292930e9c9fe87050ab21abc823936707be0a341de8949274517f635785fc9223257492645fd8bfa244455ac0ab0b0a069469049538392396a488c451066a0e9c48884dd089e0f7c2fe801712a6106c17287e127f9254e26e82fd0d5e005c44b87fb27fa411c16680ab1c3a33d44a94957839a2ad24a9c9f514ae2a9c555906b155924462fe80ab066a0e9c9b382e3089e0f6c1ef85fd27fa15142ac855f1222249e7998aab130a2a7c9908aa68d0332746548caf106e32922fec9dd066a17f41d380170a26254c2fe83a70a260b8c20580170c861e2486586810362356c268892692a7190c1478789219615644ab873c92871abc7b349279de63ca476788371cc917f6138856d0816160c1ed839d0bfa249c6fb89291be247443d487510f8d249e00b81ff05c64ff42ac86810e7a1f841fe83b51d3d17f62c183db089a10fc49382890b120a3c45e908b05fa0a249b3902127fa0ca48f2855f0bfa026c4a94927802e40e4177842b05c607fc2c1840b27fa249c39e89431c7e0ff47dd4e3f9aa63bb41428ca19942337471f8f309943328471f8ed5106e39a2650cca1106e32e271fc8751c7d40e617181ff002e1a049fe4927a6ce4ff435783290abe249a5cccb99256140de7ee8458961f2c3c4d34bad975a4722587c057161e2d42702c4651c0940ce33f8a09163a4d5c589502f83260d12816c01711b7432c0d888daa05321540f5502588ae00623a6c74d07010b5e01082d704dd3c7e22884570bbd036e0e480da89f71a1427d4d0398f6350443a8d02850f3ebc1434dfb82d201040b08cfa860f19fc7b08b9d060e0d8434f8bc2941b1e7c8454945a86a0bfa1c9c393141921d60198874927b015c6fd47fda31a1ff21a8c2e51e3d026e04d8350855b005c156483784fa20da2b2d45f00310e662b2839891c306ec47044c9899224f23ffc0170ffd22b60f288ac850306c41404181864a060248ec011128923b634288ec91b3111446c45498d46247212fc2cd04bd151e2a385490f310e7e28784d480cb0e7c032501f8a1e0ebc27c82449e5f3cbc122501986e251441b7501392ba1282808c057162226a41598b529e6b106c79a4a5d94ba27aa661d23f19850d8e58c8a8706c62ed216dc01324b5043616e810d05b5402633f8b23141229ac58c8b13272a2dca801c05714d20acc5384d0180ae340458f4fff820210ea7aac8ab26560acc9974ad995f62b6419289fe96b33d549f98b589ff300bc8d5841323953fde5048b1d16264e2c9e2495d839625727f3c6a926f53f86a2488249fbf182c7a545fb898a17ec0a3437d86fa1dec1554fd9881a389a267c4cf1d1d3f3e96187489c9f1a147274fc5873e0f5a7e1c8f71c2d3ed66b283e491fb095c47e485b808a216a7d5c3a922610b6602c82d88ef342dc1a243cf872615941e7405b9e8619dc02d40cf87a64b8406744318bd204f43bc84309e330b9478c45e5842e17927d2c5e504593e7600a920f098a485a7cdcfdd0911) (ReplayFast.packedGroup 6 0x22844c44227a1be257c2c183db131e437c9d68227070e261a113d0df1322081634f9399262905de0bb86ab032316042ac84c926ce15220bbd0df12e21aac2c0855d131e411c4c38997275a4e6c4c8413980622892089c69f02ed03b62c88ee6813707140cc4097920e4bba02fd14308b1016654d8aab13ea05dc5534053a1aa02fc029832901362a4c0e882e307c20dd4341805f25e62da407692d30932025c799805880bf081446f80d51ed63ef40218277097a02b447892ed012a024415883f7090a10fc203886f00be151204dc3e100a602fc17e832911be0af4695805701aa0e7415c405991be437c4fa8aab153a2a6c5568a57152e2aa454f869d0bd619040be813b090d014e1f080530652005c05f8fd50d061aa40e88f91051e229444f828d0182030c0fe8bb307f600aa029c0bf064603940758329152643541ba86950d0a0164171828506f60e74029405f8912297c5104053850a028407580e501460f741f0801711be014c22c8489028a10ec471810b08da1d6c089820d00be4dac2a2405f80be1224776405381ca035420580530d022eb48e480470fb5014e20580a101ca028c00b8053027206e41408fb7041a017e86f805f0b5615dc04d413991c604e446f90df01aa16ac04d857700be23bc500409b893a1e3c3e6809b0cca14ec3088afe81372b7c9728b0280a7102c07580e500a61f6c11388eb008e130c04e80d5239232fa02fc8df21be28040c88afe80b3028400b82fd09ba0a2402c805f0eb6026c170805d12aa2ca427d4355889e04c2189c68528a50aee34f8312817f02fc1b188c0817f0d8c0798409066a0d8c05f88df07c2074486a837501da4bcc34180c1018e0aec0228f4d1fe612ec083943307fe23a215dc1d106c64bcc0768f9321aa0cb42048335017e0aec3ca824509861314215943326020d549758d3c885723847c8440986c60cd405f828f1e6e237c7f9923507c243541468bb303a20dd434183fb87fe354a1f1c42f062222c21b1c3e312f202fc19a88df164a041c25b836287c70cd405f88df1e790e5e9f5858886c7237c16d91ef021b1a2478940bf817e230486a80bf021a0cd41b1823b07c6015c1cb43e3a1be2c8c29d8b1e872f37cc74782830a550d8e86a80bf04760a240518fdd002e04340e88375096e3e7c34185890f360ffc78943138d422d42183d2591af104361d380bf865a043405f8fb31e5d081e278820685b337cc655923f1d310aee42e8244817f0e740e890d51fba02fc1968bd3066a0434122820d11be0354819805705730ae420589e6817f0434147832d03a22f4c19a810d048a08340f0832301ca028c14483750d0a1a0c26e82bb017e0b6418987e0817f07441ba86831fba435413890df01aa02fc4088359129206243ad80471716236c4998665253502fe46f8307017d0aee0f08d0b11fa0f8c3c340bf91be19fc7b08b9d02fa0f7446f90df0cfe3d845ce88dd1bd62e9c5af8a37177e2f0c5c684910a9602fc0e18f56857324a48d6902a80bf078402c82890fc2017c3ad410d866a0432157c4a726d5044e0a283971f6d043632e8043045e077c191836303a22f4c1968fdd21aa0dd434a86830d0e50940868f4d097212ec25e942b0cda0dec1578979116603c43cd83fb02250abe20580d500a60abc02b82b8855f237c86f8b2316262c7c58a8a09160a2c7433f880f06d617ac320854d09163ee2086c1d117a6010c0ef8285055e0aec0e880f1087e0ebc086842b1d39043686a81d106ea1a0c4bc80f11fba102c21f83af1f4e10ac2628947021a328215dc40b01aa24ac8ca8f39057600dc3a642af83a20dd434394250d2a43547ee82ae857316148f08680855f014c07280a108120ae40dc82af05010ae6471813908160f7446f90df122a28dc15c8a2f14aa27cc9cd8a26922b237c06a83071cae23be827812d005e01348e342b9946e28bc24e878b0ebe23e429d8a2880a7102c06a839d0572245464d8053197910ae06180c7123650ca204d23301421214215810b0eb624742048fcb0b4a0d5a1b1c65d045e07445e9832d21aa3f74477848903a20dd434a90d501aa2e5c9b5836312552e5e46f8057201123be86a8fdd03be0354142848911de4dac65691e11c5523be06a8fdd21aa122471b81d106ea1a0c46f88ef12d22e5c1ad837b03120af43ad8047176a47246484bb5a6e22ebc33f872f17692e5e5438b9706c22ed2477d0df00fe21bc1ec88838aee39221fdc3fb277d10de21b88828de71994757465d8cba349464f865d08560f9c0ef8b6925e6237c02b81d1066a2f4c7ee80ed0932030421f8ded0de607cc3f4465d993e102c079822f01aa129c681892b1be20cd41968f9321aa19744778f3325d5340e07984a7193e102c11780571be20694a128335065a435432e92eb1a0537c607984a703be2da497981f3051a074486a83751f221264341879b0b120ffa35bc04f0d6d1c3e14980530e1d37b61db8d52993f0cd464f4d4b886a01f268cc4a71025327e07983e1073a327c5ea88df08b22da4979832303a20cb47c9837501da1a1421d8f95012e3ccc7fb4c9f81e60f74146858907c2327a661c6291985336e5d8853b1769330e4299178812f4f1ca1f809680c301843348616995f005c26e8dec91bf453419b90d5148e437c46f4c9fa1aa32762448d52854f08bc14282a680b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c36688ab1dba1d3c3db849d02ad22ae0ac8072893b03a417880531e423bbc30286650b75055e01b83810e9e1edc3a48f1d1e2a03a46668ea1094e12740ab88ab0846105c7908f1b23be3bba455d0df175e2ec454388e707ba127c2b88117174a1e2c05d90d0893b03a466680d500da013c1ce8f0484a701044558253020612748f248ab8082058a258c8db0961204600b88aa8b57078c2d545a78d1e169a3dcc94b04910df600b837c844b1ee411247f99fba20423eac1e30ff118de4fa88df1309146e28d833b0c6d0a7e14f880d212d1bce0e58f44873f114458c42dd8a2e0e7a10ecf3b09aa087416e42db85b622b20e7d18708c6132ca068407254a042a0b2cddd1bca129c1d48c93073a37340e781651b460e86019857726962494154416599e637540b28d730086437c9ee41659bba05940e7c3a71bcd05966d1805702ca073c6494165874205946e643a1875a0e820b2c1651ae60eb46f3856d1b461a0601c805720510aa69c99218839f15b467f839d1b9904e60278031027207ac3ea91af19fe072437a869d23764ee20b2cda3075a379c0b281a5039e4ff434041cf846205940e78fe11ba9073e1188d7b0472368c0b281a5075a379c6c782a90526368c02b94130aee2c320b2cda302ca08c46bd83ad1bce13942bb85030f461c347a880091b1e0a1467941658032237c8a68565039e064c7ee8165097637746ea8fb51bc919c601d93288c231094845804102c61e7a21bc59d086d038607080aa8ac71bcc74940e181c2291c0f88a1e828f158c30840e1850a23e447e82ef03fe0ba40a380e0863310943cf4147828e0dbc26181b30631038647e82e905de23e47e688f1050a3f7451f93a906f640641b7837103621a0c33880e115b2242c4778aff1eb22652485c9f714024b1c4af48ef864a242c55892c715b5038673d8e8901c2199457346719f0219c4477833120a6478a338c67114ba0d84296467194ba14b4338945a920f2af44c548fd91f2287a0a3c371203248d4342814691f305bc8a648f1a82605bc1778a1e815f02bc81a45f38d0a1a2c34785f284a7109409740038f461ea438686cb04a6000c03848efa60a3b62475d1a304dd238607380e30bd92376770832101462da242dc1b10376216a46dc0c501e123068d68e12916319fc58e8023163522ae0c68ffc914b4cb452d45a78d0a0c3c2d3416391be05ac0b18cfa9143237c098489f85de04c23adc0570fa9011e06a82710eb6011c3ea47e9a58a05647c380728eff45d48e8921922ee1dfc8da47e19cf21fa476b85770fc237f473c87e91dae015c0f486f70d724744762839d1da1215642a933e90bb013c09c47e190ba227c3f08ebd1cf2015c1b78371275206c4341835925d5227e42e87e11d6634d41428e791caa227c76b8b6f046638bc1498377229a406418d88aa913f1f84759885d1cf215dca09836f06ee0dc48a681b30d0a0c74995485d90ba34d216ac1df03fe07f412b82d50ff1217642e87e105f60cc4765485da26e1f863f08d35008621dc42e8ed690ef08ec7fa485d8fc21d3442e90df017e39e42bb8ad090bb34d402193dd1d951f863f08d34901f118c90f47e18fc23b5c3f4c3a71da11f863a684fd00860bbc7688ecb012a029c3bdd40f00a51d3611c8f988e1f08d47cc46d3847202fa340c057257519ce86f80aa8cdb015401088668be710bc1ae8bc10be5197642f89c68c2f18541f246118c9e426a2d5c77b16fd164e38288f28b0f0a8414445859f8a1c2a2b5c50f0e123f922a3c43f1781151634288768a5719ac33485cb10b2148227dc66b0cd2217c49f44f18cea19cc1bf84db0e11137634e8430893b0404471442b806231da208d18303d9008e50481cb0d3e126c302889d085a17a409e8023163e10ac98b87e917221cb496e8a41025a1e2c208858f009e00bc07e875f0f020f0436286d30f8201bc7b98e27093a48643ae8759001e1dbc0bd907707e512762a59106878303f401786b50a8e486405d83c08857008c58f8a9914120c94589867b160a0c8c98b8791029210ac89b899888570acc215402395321a7c504860521be26640e592ab0f1e1f3424e83230e5a164c2d680231631127686f89990d5e161c58b92ab0f161d7c24d8e390cf623e458244999962199465d4487897a12e472f920e8837437c011425f842e086412f84d48813102420d89ec8813295c2048a730d5a4e0453544099fba1024537446d829e0062204c40914ad106e20d853b216e29d2204c46d08122bac536867b090e400c89b8972890f1024a09446d881211b4a098a7088db11b44f6853b098e29d2236c40915d61024536867b14d211b44b9853b06e629d2236cfe3262d10ae05b88328837064c5384409866a29aa1fdc69f0d362d52078c8df003203c21aac3550d424dca1aacaf90d3a2bea102c3550082011414780450082081467a83fb007a4bcc0e88b69093203cc7c98aab152e2a7c46f89f514ae070c86f8aa90d3a045419183e1154e4a9c2e793c507062a8c54d92090652106c876420587f601040e8803d25e62da424c80450f2a00f40208f93104a237c55589f5152e2a7c9088205154d0fee01e83f791be0cd47b480be86ab237c19c835486c72f542ef80be8573149c12942b189d21c3a140c56b1659089e2be8617125d05de86f822702ee2652113c22721be) (ReplayFast.packedGroup 6 0xb8c17887e10aae19941a7874d00120bbc2928f890c0a014c699866d8086184e9ee800e8a4b0b8c17887e10aae19941a7874d00120bbc2928c790c26014c3028f888c27010c9ee8cb28adf105c0e7452580120b8c17887e10aae1994292834f1f12181430984a70add184e1a7874d05e20bbc029456f8aae0b8c17887e10012104c01783810e961ae433287410966467c7c48605069e0b8c17887e10012104c01783810e921ad41ce8e7122ee486421683bf07ca106c19b84588aaf0d3c17182f10fc21d340048ebb1962155c271839d1d69155e209802f07021d2c35c919f1cdd14961718eb905c60bc43f0866505c600243a682f10fc23b5465c802f08261d041c084b30e961ae48cf8e74869f0b8c76782e305e21f8400484130e9a0ebc8c287490e9e1dac3db834f1d9a10cc0d787850fc2104c0078cb51d3a138643a8e3c869f03f47138ed30cbe116c8f441af882e278c01093de82bf104c2c885b90cc245ac34b871d25a217ac722813b0e8e070c96c817d0c420a5c66281af02be0d3c36e86bb23350a5e3a38e4503861c7496c817d25a2164407d81dd082600dc0d7834f0a4e1e6414b866d09c2184a14bc04901161aca0d7c5eb06d604ec07d81dd006e1ce439d87370e561f340d787b524de4d1c05d84e10ade149414b85568f0b08bc095473f8aee3aba310c4130c411aee27091608cdb290c3e993468c4303ec2c891fe8c3f16442944543998e1d1c65845298d760e02291c4630d7a19b223cc2850c4102b621691b880130bbc0048ceb05de0b8c0048ce3015a0bc40b2879f08f2337c41b840b10d633bc2538463090511e617782e30012338c23c80ad05e205943cf8665243e14a4291886a8a53116c0b285b90f821dac8fc8ced0a47118c677449d9ff620949f987f488f3002417882ef02ca0b8c2c88ce2815b00241778ce88013002417882ef02ca1e7c05682e3093a11e46d38d850a4e0d2433281db0e7e0d9224ec00900860bc417781650f3e02b4171800f1b4e1274274c285226912766c2852703b61eb490d939683b71c3438e81da88f308ec7e041db8b2247d2087c9b90da63efa004c2ef021e00246ec41d3a1be029a004c009021e076c078c4631f7602540219067014e120c0f880c703a603c20edc2e311ce043c0ed82f105de05943cf8d87106e11e46eb410f85e20bbc0b281db0b22077417188e700121e7c33280ad0646127408788370b721f0438e876b039e362492b93b123f245c422d91171f763e8c3c283c50a461cac6c1879909d22f82087c2ef05e202b43cf800905c6239c0ed849d02ca103408781cf1b11043e17882ef02ca103404a80ad0f3e002417188e703b612742c881dd0086077c2938529230e118c265940d2372101c0a292a5021e06fa294c2f105de05943cf8665015a36741ce8dcb074e378427185771ef512760b286650cea127443783d91b160d2459a81f115cd127641b8d8a83b70bbc1718dad05de0bc417180091b5212746c8929511ce35fc29381db012a11a429481cf1b5514a617182ef05e205943cf8665015a077c2c78e270a861f042b685770f3236bc26f823b09b214a430f885309a912766d881cf1b590026205879f05e20bbc0b282e311ce002424e88371b1a0e9c6c3449d85de0b8c0048daf074e36a2004c2e311ce102c3cf82f105de0594004849d1b21002617188e708160bc417781650f3e02b42bb88ab1afe149c9cb87ad0f661c347a88751001235d438787c7190d22ae20586650b2220dc2dc85430f82148c3b58fa308b647e46c484631b151e7e17882ef02ca0b8c3cf8dc31156236c6e345438a8616e2473c2850a622e5487a48db9b4a16440ee88db0a46149c7d18d8127e60a1487a48db9b8a36542bb839d1b82138c87091d091570bbc434c3a71b89219611c80188f3f0bbc67347418b7241043e340ad85de1d0402b8ce10086024c13880ac8e83015c1778d9504fa35f230bc1a90f1a1b94541449d906e35f2186c30d136909463b9876b0dfe1f0412881ea886f08ac0974367a1aa025a158c1630f3e3e2a149c0a7117a02aa128c5411c4d055e25384171a321aa4244400f801e3552057c4ad27ed003e78e8f15094e003c46f801704a6374c05591e5231a09c40ab8e0f008626e40538e611d420224048808f0a4e21941ce845108963c1424484830ca201e41588921239e101472084c5097a1c140578fa482af09c41b3814f0846441478d859d2385003e78a8f1d04a6374c0ab80ab23ca463413884a707523334149800f1e42108c44d84830cd619a41288e0f03d21bf43658271006e23dc207811b1e3616748028433236a3c12128c0170086136c03c859d200a10d43fd8617085d003e78a8f1d02ae0a4c1d48ccd015609c41298dd3006e104c7778f410cca383c02189b9014e3984750808903b6149c1ce83810f5e3c143a48753009e1c34366800f04a2045c159807285270a4c77743679e823c82149c2531ba602ac1d48ccd0526383c253827103d21bec3a08f411e42226c32f83668527010c4dc80a71cc23bbc04784371dba127452d8ea1045e0a9c720829314ed127617882e31e422ef4764443782b227bc0f889ea82af3c5478e82531ba603ac07281570816104c2078f211e36167421b886882af3c5478e82531d42015c0ab88f71c1d055e6e980d51e2a03a466680370702)) (q (ReplayFast.packedGroup 6 0x1e4c3c5848b0d3a0c9439785eb02764d5c9a391611ea60b8c3f584e50c7a1b0a214c20d0f9d0db68a9836c87ff14748a9436d8d4a14342c042d1802a0b443d843678896101217ec8df03260bda17dc59d11850bc60b7881885af105c525425b800608bc2438208831b0d640c681b90376019210dc7d90436096a082c10508510a5614a82fc81cb371407283a9191509d600b84d504de195c16b40e584ea35b40728d9510d2371c2bb8ce71372370c6c082fb00061c046bb918d045e0bc217dcce71b86025413a8d6d00860f0a178c3bd097212ec23c822884eb09d402b8d9484eb21a46e392c116c60bea072c0e505e209d464590431b8909d6178827101ca35b46e2828901aa07ec6e0918b1b85039606a88691b8e36542bb80e504ea322a072c0e511be0064369913681cb03944348dc6869f08cc81340e585e2035400b834f191637bc67380a301420a146ca8d8126964bdc6e08d771b8637144c68893078a3eec07280eb028a12521a7cd13226d09d613a82fb9b820e746e242f19b2a035400b8083191637141788d6d1b86339c04a80431362238c0a282fb1b8e04dc89b42fb806615dc9a588bb1b82224c6bb42f181aa37141ce8dc1009e1d6a09bc23b026d0bbea1482b684b7097412d85fe85c70db43d0406587560192061c8bd12ce0a3a03ac1b50186010c03a81df0f3606f40dd8909000618b47eb8fec8187000c02188770186038c06380e5037602fc10484b9097650cc1d7839b11b23c4a03ac1b506de054400181df00861e6c08280e301ca03040da80bf00ea082425c84b111be503c7ea83450d0a2372160cea91d0246cc75542b99d52138c74c429580060bea134c5070f561bfc0f4426784d20b04133427f8bd63d6a127c59d22e50896334866b09ed08060f0873d0abe17ec49a41fd8866473a0d7c60b22e904de0018136833b50b49fe4177807e06720afc003109600549204157877a0a320a8c00302de3da2087c3a70c8503c62d3859f106a26d4920866b0cd210bc3b18904811b0e9c6a74009a1be237c500400380060d3c004815f069e000c2c882b9001209041b08746811710cc0d74053972a3fea001c00305e2014c6948043014e0254751405380a60bc4001839d1d55014e17880530e9a0bbc045808d040207fc178800320ce3a8a046c2f100a61d3400182b9069e0bbc74d8eb109c63abc045810f1ca60d2429390851d463ab40ab841701e1022e3bd80f280a7437c001874d05e208ec1d18635280e48341d393e501e63ebc75140038e9a0bc40ef8053047613641d186350006437c1d39027280e483407987e311664f9402180a11f5e3edc0158fdd1faa435434183ff1e51000e178834f03ba002407d808b005e000c029823b07460e9c02b898503fa357c78780a701121ada029c08d0086000c02b8009011600bc17880530c2615dc9a588bb01b207c411789a5245638ea06cc1771325014e178808b000602343a6800905de0c8c86f88df0da602a405080d9001e3cc4795846900a64a5413f40d9805e15dc9a58a631402046c577844d087e113c1aa8af508622bfa054d0df06cd0236001808b00120bc404682f1073a357a046c02f1ad24d2c6a640038572022c1a7800905e202346af83a71ad215dc6ab839d1a9a000c154943b1a290236046804301aa0bc41d393dd1e2d023606a804305e202349ee8f20811b022c17880d51372010c15c8009069e0b8c0548e67073a02347358e63094e4a549fe83a0815315dc06a89b900860d24001808d073a160c78b8095015207c41128ae2811b4f7478340038a4e0d242bb80d701b2015c017804f23a21e8c001870d0d6a02340a8824f24320db414a90f685730ae4178874d09320bbc77b8d431dfa3bc40218095252a11a413f8053014d126617882b9074e3bda23cd05b1f5d0ae60048413069e022c00482978b2200bc15c8529052e197c629905918a2129c9cf42b9989e0a5e2c8802f0a5246145db86630cc21d2414b874a84e70f147d7415f90f64b62045c2f10e9a022c663834f0b222fac00482e305de0c8c2a1891f230a391412087490ea61d3c3a581c30cc61c7436d87b725a2057c27e8f6c81170d3c004808b0b221994120c037082614a2045c08b0e9a0bc4641804319ba335c667809508c60edc1ee80a68247010c274408b8e9a0b8c17882ef0482323c24c8cd919061d341788bf917f600241a780fb05c60c8c23c82c30e4e1dcc8b8808b1946239c667408b81f60b0c39087110e4a1b6413e85271e9e0ae40908123284e022c0e1827288f30d3c3a682f1068e0d2423c8ca289330bbc178874d191e1994178874d05c6090400485b910f21f1223cc2f108f2043a1a7c74d00120b8c178834f0476139c24c87e1006e104c63c8f890a52240430284b5048209c43d78cb90ada1b7465944e780120b8c17887e1069e0c8c2ab86bb074630f461f8413005e0e043a486b509fa3ad4027838b071e154c25984e7176e47f429446bb80120b8c17887e1082600bc1c087490ed6155c44486b5069e08ec3328f890a52181425a84b30d760e3c7608d2d120209c43d7856d1d7e3b0c36ed407230d1aee1d1834e8aaf10b417182f10fc20024209802f07021d3c3db85570cca477c17182f10fc2002420985290b160d3c1d38ecf1d9a105c8dc8ec68aaf0b8c1a783a71d6d14962538484869f) (ReplayFast.packedGroup 6 0x1dc0638bf5039e2fba10dc3a900ed079629785e081cf017420c807701ce017426b80c7001e073c63940e7a3121d7437f805d09b6039c6138c4d050607a2073d1890eba1bfc02e84db083201dc06381cf18560ea48ce8bf480ef00140638c6500ee12ec62f918718cd01de0028c6501ce005c03b80c681cf01740028c65083216741c180c7075e18a48c08c5f012a319c23180e723710016002840f08160794128838a83cb086c0f282ed04e61ad427187a3233e305a176c0c700ba010408282530a02310a082c0c700ba310463382ed02090796063805d03ca010419982530a023102199c05d18e6310c26b884283cb079460f421b87360ccc063803b00ba05b41d4821b18810e6e0638bf117ce094c5fa43338752307a10dc2ed27b5001600287490d6a086a002c48d091e09441f78005070109463b687570437462410d8273028a0e9c5f8421b87520eb463441e5874e30920b4d1ed0771058692982ed0b3e3cfc0f284db1f9a46fc022944310b64454199821b1ff905168c4827317ed031e605839d180a05845f2803304e61d7436680c7029e46d2063cc0b04a201746058c0f073a30140b08be504e61d643b784a7018e2ff42138145181a05a422c92091e7e30041c5c59701fe0fd20b4c48f0c0a15420b0c3a91815031e60780c708460172063cc0f018e103c60681459816129c02e859d180e293423191b900421204073c4350cd60152063cc0b018e2f940738c05075630441c5904a818f031c60280e7873a302a063c2730d6a1d248254081814e05840b4886080bb0e6c23580e7018e020402e8145181e0384615848b0dea1ad413980e889173f4c629439b818e303c073839b01c230ac0208c61265209c447b439b818e11ac02e839b184511ae063846b01010fb661280e11859039e06380e7018e0fb220fc8df21410fb646f805d07da10340a28c0f18da010485043ed806602041ce8c5b04e63df41c0439b873603a4040439b84e63df48c240e9873a316a073c081181e03a45fa40c7818e020412980c701020ea4040805d05ae4164073839d07d9039e02e82d720b20204253839b01ce15bc61040e788264614073841f0e910e6e02e82d7183a104c1cd441f8d6a09cc5f9439b81020e6c1d3800e87db0204253805d1836316420980e718a90b5e019803717cd031e0638bfd006e01742098081073a30141cd8251874e3042073c48d0916105c2318bd6818f031c6068c0300ba10341f6876b0f824772063cc071806107c040848d0916118c407941f24021af45ff83d9180216841a484ad17a1020602e8c0b18ce02042068c650826307c020816320a50206633805d1816020461480c718ca039c62f91870996479416b40e798be118c7dd808b097d031e01c825107d902066338c0b00ba02045f88033018e416463240c78086317c04a8463014e3eec0638f9e8103302c02e8543183e154c63281df00ef317c04a87fd01c6039c040810b00ed154e1f6876b0f82477c62745439816020c0704541884a16844e68e05202912ce1c090450e9612cc3d244919f2e1222235c3a917e90e6e1c0838b9efa46220a2c413184501760a28c2f03be304c02e8c62828b051461d42738922123c9db414598d609cc0a2839d18b909ee02b81ea84e72fec609803b18d603a41398c63012a31d4845856f02ca31c40f4840f0dea1dac9e1427384e209ec3178c30828b015c01c8491091e013c0f59277071503ae2bb868080bb0254635804300ba3e0c5fd405d98d631d40218095014e0354075854118ba0f14139846b0986238c02e8145073515060198491091e013c932838a8a43010c67d451193ae2c7c2a08bc68a1b135c3148520888b07c414443538d1a11a438541d5956e0e141a981d50326288a0eac353088a2dd40ea90ca888b22e40a783530a86111455b851d0a1a067428845438646504c1a9c35316ed144674083a7073a11641d48e871cfa10b431f8ca686a72adc1a98a4714450d4e1a989af156e2de40e48fdd16ea40ec28693a915d62dec53d8b6716ba0de43688b6c8a1b0cd45ae43c18baa17143c342818106437c1b986a9017e24bc25b828086a70d4c86a90df19b50d4e5499133156d0a860e5813d0bd21a742518b91209e1e3c3c5804f0f9a1d7c09e85e903962e44871869d224229042e7904f0b1e00bc1e0931a84bf4f3409c4191844242b2064c2190191063612f818d0d524ea40c88323032622341a28003112e0a241fe84fd16822bec86581b113fe29843548fe5204221642d685d50bae406c576888702360f9c3ba425f8ce62a9c44683fd28261e5493d9020831b51945674189831209240c48183247a024c0c68247178a23340f1826b043217020c6c1890306024c0f185df123247b487a826b049207e40fb885106a6097c12341898c524fbc2cc859b0bbe135c94891ed123214348a6809303120a1409f894500824da4080810304ea0a840df81d12115062604981e321ea2ca44bb81b1037606242f68945206207dc3f889b9031a240a286c62909ae2464a0985208a030bb493a44e9857a16b408a8294855b44b42d041399ad6365c6d081391909032606482ac89cf431428044b18632422a24cc1c326a911e60098478892b0af42d68294890f17142ea84d488f3008465b44318bca20120c8c51103210296052824c85c744243c787cd0a9a))) (q (q (ReplayFast.packedGroup 6 0x479c0a78cab00320b541a5c34b1c5115c630584b28adf0e048d6874f1be61edc17482f51ce63aac2c8800323b23a022abc6c10f8d0ede75283ad076e155c6f9840f2359155e26c8003047613fe1de8d20876f3a9420780fd19560e268f38e80825737cc95886fd07123a043658df3022a32ac124812502b246ac4238ea71d3238a4219808b02550e266f992b109fe3aac37a86b5235a102c753840f1d4a0e942ce8e9905723a7469091b908c6025421683b7077e0e2227fc4131a750cce1918cab005e056419982491be64ac437e86cb07460f4e8da8e9886670d2c7148233032f32ac0ac8e73064603ec08a91e71c8a103c2058ea71d563a942ce804b0602065c128842d064f46e474e4197919e10cc8c891b907a5012e73980fb02b23a3c0178c370092047436a8731064d01260ac802f032e065402486c90e660c9a024c07100e601240258332869739cc07d830309fe32ac0178159009a0d2c362807089ff39cc27f8df306064ac42ab86f489ff08f47548e7309fe084c75544ff89fa0c8c10682470486159c7398303109213fa2b3c4db1d4e08c471482391d0208f42078ea50ace18149d48f708acf3aa4739830309ca155c3d185048aaf3d4443f84ff874a3a62160c23d04720e1416093a9139511ce20b848e85ab020c80b40b1807202c210fc21f05a90a6e8cd829a88e34ea42ef4469a71a04c407242d7942e25845038ee3142902e605c82d6888f11cc238868d012a4f943444365862a2ba2163d119058d0d2e7a8871d23d64432185c00310ed00ee01d803f051d0aa6001828e850715dc007416986160a0c3b48dbd02d21d2c35c8db71b262f24154430b874e36da154c39d1b650a0e1d48db6842311e4a27416987020844205816519ca36d46dd8db7012a11a494a839d06ba129c1d48db319120e9c6de8d930aee0e8415488f3077e05a2108c5ad081636e43718ce51b6a073c6db405980ae2a6451f8bbb00b2015c4c28fdd154e0734223856d22061a7498781a520761e2c39a82110652154c1bc8aad153a10241b4864106c241cc2b8817d0616179c1394211888e016402b89851fba2a9c81d878f0f9a1cac3cb878b039a15b4881869d261e0a4454d836b0bd650e497f89f5057e3d4c88f912b0d8e04ec2b984ff00d2035c108812d04e60d94141870706961c8a02cc1d106de07441ba869511be3f7402b8a990652000c02c44479fba015c2ab8aa9088e2a622abc057154e2aa40c989f51556159c54d85eb25fe1abc0d28557249d159e02b8567155a154c54c456780ae197c54c837906523e5c53c455789fa16022a9c3292751154621f8b3e818f046c06345438d5a4dfa297c6690cd610ba280c42308350bb684782ec895b0f6c4a1448f880a32047ca4225844a25f2246c04505ea04d2245c4731eba25f432a4481a0aa135c3528dde88d7114400c41259d0232ac6cd81251d4900a62b38029282509a645289f8805318b428c802921be463422386ab0b02157447a9367002e113c13489b90086029c68c80910c660d6c3b042698d5614642c0844f07be18b4339855d11ea09c4302856d0e0a12247068269001d1006166829487fb08bc97043f5802e1cf43494105934e266c08289a2810301040408a1e82c7058c690422989ee08a21f7c0170e790fb61fe893a8757504c2954005800a254a1cdc0050bf90e3e0028754871700145214365800a1ba21a4c00522c10cce00286ee8617001487442ed800a1baa16bc0050d7d0a0e00286ec84e700143ce42519d02366c15c8cab1d324f2c1c7421b963a2c144cc8ee3163d07962018ab50801051629c859281c7038c1228075048d04164b081cb166e17ac192813b0d3e1b7c39587cd22460c2c9a3899900ce083427e8985066a091a074c605093634ba073c0e701d2015c196898481d303a408d814f01ce102c02b94630652435409885df15c20592074c0e700ae03a446f832d13e903a6197896081cf0c8c02b80e70646015c07481051b7e04ec19a8b12820b0cd402b8b1c81d30cf402b83351411039e31b8aa7227e2a6a063c6a126b636fa03bc419239d017626b88c4800b001403b8c5701ce031c02e8c5b0846094c0f24077873a039c0748c29028a311c063805d00ee319412781fd183e1fa406a91e480ef01dc60f810525621dc41c541fd883207f20a2c0e7073a051460f807718ca319c0458c5e828b0e7402e816f10ae319a074c0e7000a01740a280e90846086c62b8c1f00ee31942ce84332372317a10dc05d08460014063839d03cb306c03b8c59039e3152074c00501d2319a0a2c0c700ba109c07082f51141039e00280e717da0e745f840e7800a0e941d48c5680ef103c9e487c680df414c46f908a800b00140378c3900ee0ea45f982730d6a1e8c5e483a718dd01be03b83a901ce01740f2814517ee1d7436686ff00de4ac462582fb185907961d3807680df013c01980c700de46ac95880d507d9039e073805d0832167427191890d6a1e8c10d81e504a246243ae86ff05064ac45f4428384a246243ae86ff00ba106403b80c7233a30ac0e78c2684a3462435a87a30eba1d0c36680e700ba1064063848f05f60bd4175821b05ae0944027828301ca30642a8860500de47448c080d50a7e197c4dc836506923052141d1890eba1b3402e841900ee031c8d58c49039e3112128c05d0832) (ReplayFast.packedGroup 6 0xd602b8000805f138c5d04001805e012c01a800119563a640278df3007a058c7534001805e00f47538417019e01dc02483a301960002024c03d1d4e105c01780771d56033c7408049006a32ac61b8e9900e208cc71481551ce60ba423940719d3200f47538417005e01dc75580351956033c74081071d52232421689e31d3900be056803d1d4e105c6cd8049006a01c47408333080a10cc74c842d1956056401781430d8a094435a82331f1a38a2056c035195600f475384171b3601240388e81066610142198e99009e056489e8df280e3366c07a8df301fe4ac437e875100e246147554071809208dc714803d1d4e105c2ce83a31d3a02b403840ff9b3603d4025815081eb012401a823b02c1033e022811080ef041c24640499d4e00d401e81210816012403b80f51d56041c1d18e99195630dc07f85a50b5239cc08e86350892146422b861d1d02278c829815502d638a4a0080cf1cb20a3208ec0ff0092214c08e816b80ee012401a8cab007a0e8c74c804f1be6058e6909053029e44f208ec07700922054a0940ff807a01dc9008e9c81eb167431484d7010e1bc41d593ee80ef0124090840b007a366c75384131d56167431484d701fd01c65cc8e9880930124025c04b0079012603880491b3604842098eaa809304840388163006a32ac74c8d9b005e102c01e8c3705f63a041288159235610b43648077080a188c07a8e73023a3a3c0248303032e38a20b1cd9b02a33aa46f9803519563a64017803d07ce467416c86f50dfa1bdc35a86cb0d721dfa038c15100e2058c0208d2082c7021c755816f02a237cc01a803d0242102c6558f191d1e39cc8ce85910df61edc0b1843302d619942da416b8816181481b4163806a32ac7548df3233a1bdc35c86fd0d961bd435a8031007a0f9c74c877f05b1054601e804502223aa47e68eab0242102c01e803519563a040658e9902c623240a88e72819701140ef8ea9081600f40658ea682c73f3475585911d52182c74c81af0f4e1edc2da86651d1d04860008035195604846cd80331a763f348058eab05d23a3c73981258cca187a090c035195604840ac8e81000234ec00184d909fd000601a8ea9000234ea090c03d006a32ac01781250c46048407d8e7302d6058c202416b807a105c7534163889627f20a8c42d080904963a78035195600bc1c040ffa2f2176c4b1852a807b03fc01e840b1a7500f6752803d1d56103469d80ff806a03fc6cd80011d52348440a913701c103fe1db803502c100f6752803d02c603fc0a880351d0204940b0c0011d5104960b08e73219e38a41d1871f1d3103fe0b18ea51be604946cd80710c52135c88a8e7301fe165c95886f50e3a0b0c1a384cf07460b1c2c48e9c824b00d46f98163022a04920b1c03d1d4a021c0a8c40f1b3500f601e8d9b010e054431491ad1be60bd42384151806a3aa40008070810f05bc043403d9d4a03f401a8cab007a0e220a1c3d3195500f601a91ad1be600040018ea904762b2201ac14302e6006411c8df3235a00f46cd840b0826103c7538eab1d4a1674193814302e6006411c8df3007a366c01a81ed0dea1ad42078ea50e1e38a421684331f1a3a620a1ce81007a366c1d68ea9028639cc0a88eab0c164b7a0a8ce81007a366c0a18e7301f60eb40388ea902a2058c00c814f2046102c2078ea71d4a1674225832682c700dc2b3856e82a3136c01f820924e20d2a0a1c3ad00e2050c755926d05d60b020a1c03d1b360eb47548071006e1604209856e807b05b41d6803d1d56109c043807102570bd40984087884e50f201ec16d075a3aa40438df3007a245c348408780320b5411c8e291d02084c73982e90b0100f601e83a51d320eb415c8df300e213043878f190d6a3d447148e7324a2489c2c8829a80e3348404380711d4e05b421288e10961021e690812b00e23aa46f98143010e0eba0a1ccab1d0238a48e087c708160104158412b995601340278e291d32021e1248f4325c2018c0f080711d3a3a9c6908425012a010419888ad0286058c3188f77280a1162038c12b1b35012e74e808b1d4d000665584fd075e0e0c02587c700021d243a9874f0e3a1dac36d87b7010e366c0a880711ce6188414b40718f8e1d4c36687490ed63d441918033057a3cb40b58e291d4a07642ab804d24aa03f49ff888923921acc03880b7039206120b5c0031f2a3cb418092131c510546755815108463a9a0a8ceab05f63a943168003064613f48f8858b07e2160c5d8910509ba19fa043c04b000205bc44f84251d4d012e27e83af03be102c0258d9b008a021c755840d1d4e3a94065811180060bc2065c433020e100c2338f351ce63aac74082131c52233c0658436810f011420581df05ea3f3426d8161026a17cc0a88021003a040c08087b1048e46447538087224a19ac81f816b0549021e2f185df0b3611241ca835c809713f41d78cab0826103c7558ea505f607f474081111ce6065c02583031c51000665580331d021f1c3a986db0d9a021c6cd8159000201c2043c4fd075e3a0465587c7238238a427c80630e921dac019856f03be01142b88eab237e093c26d84271d4a05842f98e7322e247e4216845b026a008408087df06be021c12c83ba826b109c09a45819d0246cc16090248adf15bc6cd91ad1be6000c74085711d560bac73980fb2046)) (q (ReplayFast.packedGroup 6 0x142c352851d00060c2c5b78015051a03c40e5857d07b606bc02e858908fa051c0778760855b147402c90df0156378a12dc3a70ab21e220e5c30b0026000c00b862b0b9a1eec2408b7f02c7167ca39415d8aee015c07e413d88a20d9a08cc6291232143206fc5911ef102ee001825b00223e72002c00508a6009a002c02725e22d2c204800501be285c08d81c301fa269424f878d0f221b940a48fa8804f102400280df142e046c0e181cb168a04f45a8802716960aec25090510f1a0c8c1928b1f0dca2cac1bc8b3302fa066c04d8b5306e62692013cb5101be285c00281cb168a17a4204811b038604f441487ed02ba0fa43708b490fa22c9c0138b52800b10240e58b4501be285c09e80fd017604644d292db16a20c9458f8b2b15520de433d8b33161a05f4002411981760c8c08c8b4b270a102419180df142e070c0e58b4516a20aec2f484a1064a1e2c58f8b2b15522a4c1b98379096e2c345a98b33167215541a44119963e2aa4358880a81772cfc22680df142e10240e58b45169602ec5a98119055a2d4208cd1090f1e1e2c3c0877d249204642f4853d0b5e2a547c783f30ede1d3c1c040bb967e2c7c5a5840903962d1406f8a17038604f445a865f02c62d240bf844f16a20aec2f486cf09421fac15b924f0f16046408b86df0efa1d7c83d915107d616e402788070f82118405d867c855b1ab45188b1e81bf10242288b3f03962d1422a8b4b055a2d4c06f880912b22d244138b32855b4afc58f41cb8be22c7c0e58f9703960afc5a9840906520ce45958b510c920ab20e5cb1f03960cd455441cb857e2d4c5a5840905622cfc58f844116a209343c587350f1e1f3439586df0d36072c595912b268e516410684fd00ce091c55441cb83963dda158c409057e2d4c0e186f302361e34372819b16662c7c204811b057e2d4c0e18379165625ac15842bf963e207c99e8b51163e10242a8811b00a21e3c3c686df0dca0ae4595832906f20dcc59989a502fa026a15cc32509310ade3c78050856311245a842ad887a2cfa07ec0fd2679072e15e82c521e62cca07ec059070a016496b914d16a2285c02c80fd15d62caa07ecb51142e072c2508b1f06f24ea42048b331e922d4a06fc40b09361222069c00105160162065c0cb01a5037628e942d06d902d63288fe4816703f42048aa7038e01641588985016611f43288aa1055a02d406f8a3b035602dc54f87d7152e15a434f86a102d62aa430e93fc816b071c47d40b3953210245538aad22121e440a4878d0dca1e3c395869b0562261407e805917362a84888883101ba06ac0d680b5016e02cc0198a9d0fae0de49f98a9b057a11444fa8159022e0c2418285ef12f50ac686f8aa921aa4ba207ec48501fa43544c240fd81fa120a156c11b13ea4afc54c40fd88122a9455381c701fa19e4945876681fb2a9c55281c710e6016425287910292037c06e80b5016600cc0e384a50f161e040bf87d708160bcc07e93a6854b33842098d2885370b4c4aa80f4852f228c90f427ba35640048e841e38056085c402416d802e05b2062c1e3018909462d18364849f0cd49c34177847205da0d4c4b9035103be32d80ee806300c413d422780420b4210fc4d9069d01de2108076843b000c99341e183c208720efc1df09e108265ad8248840b15d41cd41fd866a0d8a0f6c4d709f50766001821e835f15fc113406180c245e20d4c4c50725065e46f8dfa80b7416c02d90fc82d705ac7ee8afa82d705cc555816b160629940cb8aff21be265449e9109035620b43c6419782d614ec581417382d62c0c0d48a6502e62b940be816b16060d8434d90df0c8a26520b9c1af032e0c8c858817314062afc0b58b030d36299444a8995258e2bfc33f837900061abc8658add12aa06c409d8b2920a203d457893450ff506be0b590df160606a629d8afe832f42c40cb91371329065e55f92c728262bfa0b9cabf11be2654963819315fd05ae86a899502e6065c555816b15fe42c47ac419780ae05cc0b58aff14ca071c86a899520761e343c8867f0dca052495f80df140606ac5418af10bae48520c2c2a9275105ce532817315e22b940be816b15fe071c251878d0dca2a0c85b8a0282e72b940b58aff14ca20ac3c5867f0f02058c88b8af682d7064ca098323112a05ac0b693fd0cfe175c29c416d8e0a170c4a7416b940629945788151838e05420b1c65108fa1fda0b0c78f0f1a1b7c372815d035206620a8cdbf0c2e127a0a1c84502220b6a090c0830ff901266928d210092347a088c0450221047627284e682170114085811180820a3a085c10b2752011402c8f9700823eac68d8d5a8217016419f864702163f74012410b80b20cd41028d0081ff015c58740f58a1624c2077c25d06ad039e01c8cfc81a70ab420340cb81a6042a012c059066a0cf4196833f0646015c0658b1f00ae2c8c148867f0d32015c5898b1d17c622740738a0906d617ac98b80ef24aa13943c585730e06009413940efa62e1e3c3e682bf1625032e02c833f065a0cf4065820d01cf015c81940cb8d520694a2a40c581de16f2056c1a500b2509450580831f2641c4062818f0522035415b871b0ea2015c2048123285e00b406582370159032e02c824901ce0e02056c05902463eaa038c68726b1012e0018feb247a1b4a024c5890a62359201ec0590001) (q (ReplayFast.packedGroup 6 0x4240b988df21be0354549913711aa0c8c001828907ba092c8a4931702261e2c4408ad715621c4c3af82a1053d053686f9133001244cc1f0914e821344cc86f8008812f44cc86f8096813b46c408483b5013a0532132cee50aee3a12032c1f100c9086e85a8130825f04bc92f8fff08b1082e78f8f6883ef00042c1828f02b907b6124816a83b74c3400040e98a4e03a20e5d0bd085d06f630386090c160e3a0d4cb9f15162f1c4ac8bbe831f106c0a9415ba1aa020c05f81fd203e01749d983ae81ff017417f40fd8aee391a074c27903b501968a681308057150c27e84d9043e04dc7cb802b1e9a082c1b8836f226e165400980150d0a06c40d9831f00ca510415a826a80cb3ccc10d402b826e3e5c2a1821f09b20dc48a693a906de44dc2ca86850d0606c40d9802b280243241ac80fd01c2500410f8137063e3ccc0328027804e4d9407f80e90566281c5758b0681fb0c7c125806500ae03f48089365081234bc3f3857880cb0e9c000402b826e0dbc0da81b303620dc43418543043e165489b8017052a056c165835b059a26e4412818f280e09940fb802b00ca353a0c7c4d905ba1f2426a415b852a150c10f813706e21a141b781b3063e16541338543043e04dc2ca9137229a3e5c95180ab1e6613f41d382d718fa34e40ac8cea82af055c144415382620ab208cc15b040d03c651b811b1511034606885848183111c16240618cd63fa202ec629074e0e8c00b8fdd0232108c03091190182226c24186690cd6118c32c885900ba121c2ae82c7198503061d383a300c204642118fdd002e135c47f83d10b3a06ec44340619fba018406081190536108c26b8629091219ac9c0818e818304642118fdd01e21222030c11900c20a6c2c483a70182072c14640c182323f7444d866b05360e9c6f4800080c3030408c858902a63ebc47a80ab099601820a9c3a70232054c2c48017051a06a40f681a5000106a608c84230c524c945e041539fba226c08cc3a71ab6030405583a705a2135c16c8d5b018218a44ad8fdd07460464000815305860a0422291b082a744640a981a1052e0f540dd844520aa177c8d88fa0823309c41d382d105b2356c0608629002e1434a03811908160a040d481b5037a148477542d9874e356c3c484ad11ea3c4a168c01705a21d1449d42d1874e18a426b86a905a214342758d5b09da3c4c4968d5085a3005c26b856a858f068400042c5897e3eea060d0df07460e9c31484d7018213aca03829b283a356c140cfaf1e2503061d683a71f6618a40009137066a030414085de839f10740e742c38b1208b61f28f12832f416c116402d8a2e0e9c16186750a8a1c1490a84d9097613bc1478289117a0eb48d2802d05f20a540cb806f211618c44bc92610ca211f423b8549072d00b626c828f0e0a173445e86750a8a197c13882c521aa1aa47ee892d014e19bc4099221005a18e42058fc31c16296c0048acf159a45b422f42c5a1aa4632161d215257a4ea2078c0f128250b0651f838515910aee00482b7856e2f7c9928bb0856f0e145ee8a910576277c5238a4917620cd47ee8bd915d642e415b8bca857f17ac1928f5a85772a4446f8a491fba2f6486a8bdf176228fc89b8bdd0652000c0528bca856f0de45e742b1843243f2156ce2104d2059212ac28f0559070e74f8faf1a49067e3578e00804b016401283351a01058600b80f48253136c17583bc80132b445318009038628040948aef02c20d84571837915b6192451f816a82c300240948aef038628047ee8af90de61e34372819e80132c043548ad1103e05ac1b8832314c604a45778fdd15f2070c500811b0012264c0e481610941070ea1c8ad0825304a41918255229a2802094c2551402113457c81c31602298c884878f0f9a1cac227816b15a225640948ae308860de457a8adb250a125487d4255889a2be40e18b0114c644243c787cd0dbe113c0b5869b15a22564571837915b617ac3978325057213a430741c3889e070c2288a00838705ac32f93a9064600244c9844d15f244743c7877d039a102c21f8af50e5a438c52091511c4e48dc8e84009a2964354580869b0012298c0e19137281e05ac1268ad10f1e0ca4001818115b5029634b81c3014908fe0ae800e819712a4255842f08ca032a0d3c70904a9063e211818e82a744640a9418f8bbe069c2ef810d8bc216742cd8fdd110e3f92060c3a7047e0ac44bc84b7017e063c211841901820432158c44d08160e8c1d382370476147402b82b7223200943ff847907720ac215bc51f03420e9c11d851d1a020adc11d83a7074625341ea81b51fae0a245908835075a02fc228844f087e113400083a30a3a0cb468081a104760c8c27e894d07aa06d4144837516423e1433f8695057a27447af891117190ade2058057056323dc705429b8846135c661852b02310186211844500c1072e47a8788835f0a2415641978006065c147410f83260e9c0a382ad051222f4147810f002e14741a286af06ea1e240d88b7f053613420a3c10f0a3a000c18584d916de004c1d382ad0a3214740c98515051a0d1435783750f1206c42ac8b7f07de0b4c4ec40f1855a005c352850b0a72051c14480f10abe096402e40f1855a051c14790df23ca0a2445e801707da14e4289851d074e173441c8b7f01e251ca0a3c017055a0fb43a285390a26) (ReplayFast.packedGroup 6 0x21c067818701ce0d141808d5f06a2001a032c0d3007e00640a780df08160194095817880cb028c06f840b01a6019401f40a381be00fc0698045029e3f3405140df803234e419280d3007e03a47e68d5f02f2402c17480079a7e34c400380de81d300fc0698d5b084a03a4032c05d00c903a6000858324060ada069cceb1ab600fc06980e901da039c17d840f1ab103b606980e9007e136c21180190c0a053c69c832502b231f416a8d05074a351c424880d081e10b46ac888b08b23dc42338463268103a601f80191abe104c0738d3902f2056411e8c7c81cf08e411d822f18fa357400088751a09034e01f80190c0a053c2368c7d02b234e400183450602034c6af841301ce34c405d8d050aae35741d18d47230a1d247a8887e81cf357c20980190c0a053c63e81591a7200fc0018345060200dc31d92d081a700fc2368c7d02b234e4001842305f635642078ac8813f0e8c6a3403f807e034c6af8d3f0cca039c67e81ef1a9e1bec3db8fd91ab21bf436c86f50e3a005c000828f1ab6069420b941f1a6218840748ceb1a22042c0838825013e078a069c05d017d00fe01f805d00f700042c19203001100fe67e88a711ee356c6a78187101e034a00cc07b0032017401f8d130c5a03b40b5403f803201746ae807b029e34e401f82d51a0a139428287a31ea200041d28d47005e21fc1818d3105d619fa01fc035003201ec67e805d1aba039c0f586f70d7245d4058401980f60eb403d814f007e219400c80ed81ce33f46ae82350002229c6829203023900fe6ae8d5f00f6053c69c80ed19fa00fc16a8d051fbe084c3d487a71a621d443db918519d60ba440c814c81db46dc058c3a51a8d01ee0a78c7d00f603b469c815919d602c46ad8d5d18fa33f401990a31a0a46dc6a380632332137c8d6840b002e03c40c38d4f03da186431288bf0c4e0f341e585c106ba21c41a940f18116353a058ccfd00ba467437d87b7016203c4698814d01fa356a0a6cd5f1ab2061c2db40fd884a3d92078c05d1abe00cc2c8814d082102c602e8d5f19fa467437d87b70cfe34fc67e88a70cca02c42dd8d590816353c8b484631ab503b603d8c7d006602fc02e86351abe03c467e867f05ca34fc4538d310cca03b2078c07b017e01746af8cfd19d600d47a040bf83ee357203dcc7d006601ec6af80bf01e2357407e8ceb019e35640c3858f0b6605363328d3e81fb461496f874b1a621ae47a58d05017708bc05d40f1817e000c31a867e817f053c03d8c7d1a72056467580bf018203c42a1816a81e3053c03d8c7d1a72056467580bf00cb1474032802a818310946ad40bf98fa357c02280a10147102c92f81868143357401984b280f731f40a7807b1a7205646758427025501ee31680030cfd00e628e803c805f115c1d7802f0106006403d817706ed00be22b83af0032420c227860500720ebc0418057014215dc28382bb0f561bfc0f48e0b19fa384c5068289005e203c70840a19c2a3c9c0078d5d11ee28340178289081e203c791403988ae0ebc00c90830106057411f86711ab900be6ed8d711b9200e4017407583e2161c1e04073a7523f5c14681b505120aac02192790e0901be02e8248808f025c04180bf008e01bc03a8c9880df011c041809700de079c6648cd3101e0a22037c083012e011c1388cd100de025c66b840d11ed01be0418047012e334404b8001008e020c86f805d19aa248c004840f01fa3232023c0e3012e00cc05f80a311be09c40a6815b008e01bc039805d0746109454280a11c2e11743c1853b0a51028604b80d503f6068c47b4073812e020c4bc80bf1e260e8c04b80c080df02fc051841e808f011c0ad814d017e0284138806f00e6017486f83a30c6a501c04b80d501e205cc8c38e0b03f62f320b9c09701aa384c0fd8f0a81e3373c95b8dd880e701bc0ad814d017e025c041827100ba01cc1d180f1128205646e78463058901be023815b029a025c041897921be03541388fb31f3e0744489806f00ba18d4a0394331c160c1c47b406f817e028405183c2808f05cc0ad805d029a02fc04b80e30066028405188df008e385c29d8e13084a01bc542845d0f0614a2023c0970106056c08492cd017e035413888f703f6011c08383a303473c242068f0e82e7020c0ad8109029a025c06a827102e60e8c078807302b235c40fd8dc880e7025c06a807324721b346b88e170ea646120b9c05d02b70534041809702e6056c1244173812e038c000814d261a09c406a925902e6020c0f486f90e320bbc1d741738aee390a0a6c0bf010601d605080a3012e3e7c03a83c281c7437c071800881fb44dc04183f681c702fc0418097226e04241d78fb31f3e056c1fe80e281e3025c06a8edb12724c2205fc083012e03ca04ec0f1175d025e86a90df013a025c288409da26e4354041814d03fa102c04b940f017e46c41ee82710846027447b8172813b025ca0790d50106053405f91b107ba07f421181c30832153c205832d074e437c26d822f013a354c447800f1dda17747248ccb10ea03f20a6c3dd21aa09c4a078097010605342ef91b10816106421188f702e6212c00980a325e623a20b9c8bd077238320a6c8df012e4354a07815302d6437c004832307c2035421f887d159e27e41508aca8227120c49684888213017405f4097a1aa44cc0d18097029a))))) (q (q (q (ReplayFast.packedGroup 6 0x276074805128221fe4297830f1369014602880ab01d24904076805d006a1aa47eb90b70366027419f832d0296010c427822f03ea029c04a81990d1e151c4d582fb087506660a3868b0a6605120a3c147085d052e06188bd051223ac122409d83e617d445e828900e2072a028c44b029602ac074805d1fae06d444282a701860a24a268245054608640958051086a24b42e4405181563f740a58fd7036622140da82a700ba030c1228289054600d4028852f12fe074a028cfdd1fae06d4153944d00ba030c12282190256083419f81c10b5a00d419185e70cfe2e747b0817d03ee1f443c986e700a202740cc41f79ea63d6c5df414b815603a492080350c024e740a58215044207cc2258fdd0d523eb47eb8073117a06d412c82a3025614bc49681d3282e219c02f870a83e7010c42541ef963a4b1c58241ed87220f5a0f4d2291e8d079e7068dd110aa3c0a082c4a700c901361d783df0a02122200bc0170099012e00b804a806300c408241e3806228320edc0310525009e0188026804b00c401241d380620b0a0e8c0310e2d032e01880ca839f005c24341a7802e069a040c031010106de00b848a818700c406141a3802e146a0c6c01705b9062e0188906830f005c2f940e1806203820bcc0311e2105de00b892682e700c4296416d8062340203cc01700f105760188f5482b700c44b3415780622eaa0aac0311f010536018945a828f005c67c4145802e393a093c017024d04c6018895c8257005c684412580620bda08ec0311519042600b8496820f00c419840fd8062422a07ac0170b7d03ce00b818a81e3005c93940ed80624632075c0170c2903a601891e481cf005c3ee40a78062029a055c0310155038e018880281bf00c44b640dd806226f206cc0311391035601889be81a700c44e140cf80622592062c031130903060188986817f00c44c440bb806225c2058c031133902b601889a8815300c44cc40a3806225ba050c03113c1027e01889c4812f00c44af408b80622682042c031133d020e018897480fb00c44cb407b806226ca032c03107c9018e018822c80c3449c23a404d8d561fea025c50901b9011e02282e924e900fe63d803f005e33040258c97195203ac023404b997e010c660809727b9011e1ce8cbc807f0e9c660403d83ce1e5201cd3a9028a00d400b805d070e00e48658fdd03624d9c479828f051a3f942ae855b0ab205b426d80c509aa4ab42ce8ac7110d00e60a28039007a49ec01a8794807b00e40a2805d070e00d419a88f30f2a136c7a6801313063cca01cc039028a017435289c1032600d400b88f30ab615646848131279a338201cc14500ba005c3f988f2806b00e402e8034807314e401ac5930ce600e484188f3252a156c1ff87bd21be46348f2936716121a948238035002e3424241803d03ea07cc3fd859d00f100f686f80c3117a0a240db92cb04de0c349f9403980721a94339904704ee23cc382889709b6055a01cc03f21be00d435290471c02160c1ef802902d600f4a0990cb0326164c0c688970a0206c480982690b5a00e4241807d0f1e0f9c3bb8415124500fe2c1929511e500f601a858304a6005c47987ef282614046b7819304d100e686f856d12ae036201ac675267201744794033887213d2018c033226e038c0418097006204240ed9137008e020c04b804b01e500ce01981e701c6011c041809721be03540188001015a33540ae875b009e1ee47864033812e011c89b8083021200f2018c047015100be77a8d41012e3a5477d800f012a422c072803700ae00bc0188efe805f00bc7a08e088063073c77c840f07021d4c37f8967014e331402180311c1100be6a080970cd90066792840d0826375a008c0190b06004400b94130c861e242a1805d0ab2043c0a380f528ca0a5414488bd059a0b3c17040118032004486f86111e26025402081d280230a3c0088582803300e42c140118a32504c001810e800f001c1d68d5d0162004467e80eb0001001e01a8c7d002233f4003885d1a8e00441d180be8023001c0088d5d000200640178c7d00660ebc2c1803f03e2480c6868d05045e018c69c8061042a0194026932b08960e52032c019005e31f40088d5d000e00cc00092031a1a3414117837680c300bc63e80111aba001c01980010b06480c6868d051ab6353c1d782072322013422784530bee044a026c019005e31f40088d5d000e00cc0008583007e480c6868d05045e356c6a783af011607c40268d5f02f2061c050404d8846018432e403f802235740ae8000805f0e9400c8001010a08e402b8011000e00bc01f8a1902f2136c8df8ceb1ab644142118d592752460201fc019010a08e469c82310002004400381f12106480c9958a5327520c6c4e58178803301ec008c01100320c2c009823b0006001c0008d4f13f2513c17e401180322054675805d1abe104c1858011000e02ec41f8d31060216447d84019803201746af401980320eb463e40199a7200646758ff9013d006669c8c09075a31f402e8d5f0032102c0c383a31a8e00fc68281551a620ba4247403f846621041748019081601746ad818709b2150c10f8539040215042548488803301746af83ad18fa00cc00c88411a7e0ba40928d3080330eb463e8033000e34140268fc9075a1f1c63e400781a6030401f806500060064302814f01a6) (ReplayFast.packedGroup 6 0xf642bb81a881eb19d438285451fba044a079c1f100220aec06681d505660372066cf6f045e406205dc071050a006c078809d1ede01cc0a9409d80360a14001901880e350e4523801b050a0ef425c84bd1ede01c481e81410d0e033204cc545022502360f883850bbe1aa40ef4045808a0002025d14d025d011602584d9008a0c2c07083a300ba356c6a78425008e02747e380990466023204ec011009603846a784d9013a006c07890270421027602580e1008a356c6a78425013a08cc1088425008e038459d409d89b20c2c1d1805d2232006c28781a70921026600d851f074600440a280571f2e2d1c013408d893a1ca2025c001009600446ad842500ba042c147814504360264012403d807a012c5c1403d809600e601c803d085631dc694805d1a4e07ac0008b63073a347201cc08d0072094c0838e9c8073023401c809d081a020668f80811a45027600882bb0a7e23da046c04b1a4900e620591ac806b025402180a680631b348da401790be19740b993888023004401a808d002200d400b80bb1a3d004625680350b1203cc145819300220f7ca0980f5074e005c04e803906720ca41c38031154e2a7c54b83fb115103d600b858901e600d4145809d153103ce00b94130006162410180350519027604e80351e6502762568588806b00d41d48583075a00d601a83a72826027401a404d8eca0ca44314035802e0e1c00d94130b060e74256803527fa01342ac81c280530a1417f4017a826420c00b8029006a14749b380f5008603b40d583df01e6067474f40f593ba005c0258035210606bc28e856d095a0e74055804d04e20a242c481e68097010407081da802f14741c384ad002e03d42c484d30a3a4ff44e7828d002600e4a098f4d09b6106c02540f593ba14749fe8e030411005e00b8d1e8097005c58484891a49005e32390cd0aba1aac0bb8017170e191c130804b099243342ac80f51612327200bc6470d5605dc841851d068606e431689e5089e0e746ab8d450c8e18142b681af0a0e1e8c27187a90ea21aac0bb851d002e162c86681a30ab213248cd8d0f230a052c0888ce88373191c866855d0d562e1c0bb40f38912121420d80f300c106be28e9413095a06bc84183ff03720d0c19d86ab113200a422781bb1a4e359c0078b7d0b12148c4388cf11a0e358c20781d48377420c0148f36837314740ce84ad0a3a349c9fe88f5001d06be339851d1a4e06949fe41ab812a029a097c37706e21a1409741a1a0b6006a0cfc5610a6506669478d6527f606fa0c7c5e9172206b40a1418b82e619fa0c0c6d1207505de02c851d138105ce0b786a3089e114c4a8416f8c5a0dda0b0c0651b9d03462b480d0805b135c01641578342006a064c0c9135905560a78468829b180c217414b804209d20a3c41323cd047e209811e828b291c02c4143a1ae20ca099c3c7104104963eb81ab107504765e38a8b12b22e7a088c111026502ee1c3801a814b029c021828880e342c47b792632031006e02c80bb032601c400d8143028e02949fe8559033e00e42b680f1023a272c143922b00ae186c0f3800e823b00e40c7401b814a02ec0a393fd0ab2016486581b303621abc0788071205e454c9b38321003608a2038c0a5028e02ec0388058821f2ca482f89ac80e3000c14788bd0512454c35793fd28ca156c0388b7f05ce0b2c1668c9507e902ee09280bb02ae3f740a680f1023a051c194812d031502eea1c8124814b043c092810f028e0174078940700b2000c14488bd04de48540aa943906523f7408e8145001205340ab818b0566029405d410f828e03c402c810f000622f414780fd028e0174078810f00060164147828904b646942008160828f05140a382b3282600220a3c14501e205ac7ee941306e245340a3814d00121a1434180bb02ae0b8c0c5812512ee25640b94147a75201f200dc01b01da27620a2c0f102d63f7455d8145024a3f7455d80c101e205ac0a2943902ae4c5c3c58735025a2af4194855306f20dc41b7815502e61a1452c81b30c8205f41b090e7069904b698b878f0f9a1cac34f832502761b1c13f84e90259051634f80c1039a064c01c941313ee2b0452c824d155e1e3ca32800303022ac2078c3770c6a18b44368341147e0c8c52d8ac313f204ec22782c11b7e3f7456740ef958a2b5452d8959159d027631a810f0006144c04e805d01de0a543c4855907de06bc166855f234903be0018254813b017404e9413102a106c0f18254813b05bca0940999ab612a4266408188c64804265928f256e0264115831880eb00ec2eb85cb1fba4fd202dc0c3015500ee01d800301560a24028c0ab00a200ec2eb85c50baa024c2d5805b0cd219ac29781090a623f742418fd70362352a02dc0930156014401d805d1fca1a0c85e86511fba434c04985d50b8a16ac0558035028e074c3ea807500b5014601d85d705ce17142ea805d006a401c329881b27e60d5c80680ef037205dc90f81cf028a0cac0788399092614bc031403b80a200ec021888f01da204201dc0510ca6017401a81db01da03a4055803b14660a24040824503d20d6459081bb013a0f8c33586a703da074a04ec65306b206e412282890d1e4ce472c881d12fd020601a8051015628cc04e933912aa09c40ed803b010203a43fc90b7136a049402e85ad064626ac41e82690271)) (q (ReplayFast.packedGroup 6 0x19ac07c810508fa05bc0908095020e3f7433480f70a5e217c0a6843902ea1162019c66b0cd217542e2810501560254019885920360102019c66b01f2041409080ed012a005c33483af0f9603dc0e7852f076200ca082c017000d03e690f810501f20a32082c0170156001a07cc09500810046008811c8057004401540f780220462013c011004d03d600882ba80130044004400580220012079c01102a903be008851081d700441aa40e9802205b2073c0111c91037e0088e58819b004406f40cb80222a2a05ec011171d02ee0088b9e815f004452240a780222d82052c011144d02860088ba8813f004452740998022027a048c0111471023e0088bbe811300444f9407b80222e02032c01100f5014e0088b7080a300445e3404d802229fa01ac01116d500b60088a54804b00445dc4017894e005c012802d015601743ca80b30486091400a8b82805b00442538065004a43f400b802d0a5e0a3c14480e916424ea403a85a6802f00440828035004a00b4297804d098613b49478017094e3ccc1468050802f009401686690cd63d8c90f93f908fa005a028c16f0166108c1bf8003217d013626d866b005a217c4d683b1094e49f2012c66b0cd213dc01285d7039e129c0088df900c90096016852f017a0092020c0a505190096016852f004a0c449d44025802200b4335866909ee05bc0268065078a023c497865d11da009402980c3051e03b4028926a804b00440268065078a00b4334816f0cd623b4225852f10be13dc5e083c9011e022432e928f04a245f486092a521ba1e5400e83a927520094020408981122c82047c16f0cd624bc32e866909ee14bc2d689bb05124ea485b8323010e0c44807801504bd022618a88e4809b05bc5e0802d0a5e19ac947866909ee11ec257921f076a06644488317032d00b600883c7005a1af2020c011010e017419185ad00ca0f14099813908460f8c9e682e716b100b623d8064802b0044012400f801e005402093a9005a175c3548705052a19bc329804c80c7002c144402d8022003c009800b1fba006405e86a900aa102c0168423267223044f88178805b002c228817327520d1403186a90cde193438288c7051208843ea802d195d018e354866f0c9e485400586d68033194423e8fe4801f076c005c0430032002c007806308fe002c00780e9011201fc0088009017e2b3c9638aae80c719d42e89164801f3f7400c800b001e07d40008011008606ac053808f00ca05e410780ea801f3f74008800f001605cc074808902ae010c053808f035605e2007c00b01d2022400d8043050a06ac00c800f00c502260058019050a010c27980e70e09018e0b981f500c60df4107843080c7055c03185c3034d003e021828501d206ac00c80e10972130c26284df079e0df400d818d0022102c226800f02c200dc1c0874b0d720a0c2814063926e14cc4d6400b801607c414280a10a76018c00892331fba06a2031c0110112006420580910016018c1178239007e010c185802f1fba026443a8e35074238cc1e28e308143018c00880910112002c0f8804306164a6c017409d802205e204cc01100ca3eec66484e1001d0246044800b03e20a1404c80638086029c0448285001603341c2815706e21a0c7ee81ab00220244047809d0e16251c031409d8022023c0bc40998086029c04880e906160cb47bf8011008606ac441800e8113010c04481ab1d190226000800b03e20a1402181ab1d3e0224046c4a7000102260088065090a01e482d92331c9214ec06c92c716c901e60088bc30a762efa036c01114a214ec527406180220742005c00b00320a1404e83bd16de12e400d905b00c211340064061887e11ac468400d80220192005c04301c2002c0d58d9880170184005804303563a8a005c06100f2002c3328271050a00642058043006e01b404681ab186a003491980e9014e02241c087af04823e243a4858b0b1a1c3416f92b9000615340de8e7e801b00342928000811b06ac726406d896a0902006c04303563a7a005c019050a09c474b808d005e010c1858e7b1c960384072840b075a30cc01f81590f8e051c08f8749001a002c07b80f90e1a4ae403680b7038a0bb2046c2851c963a5c07080e5003246143a480011d26105c748839d109a138c745407980c2006414280e1052a11341bd80ee80c3006402191650b8e04a442584db08160a1407080a701da06ac0748089011e02441be801b1fba15941b7837103661a14341831d00c21f6c2428d9f1cea3a1465689811c55006603c801909b60a1402180a7035602440468173013207c4086409980f20064021801b22ca2004954408d80223f74244808d0342018a03fc003275101e602181ab1d3a3f7400c84db050a010c74f80110912120c057866900ca03a40768079033e473c2ce80eb021101c633a8705013100660088285003201c403f82bb0176158c0508fdd17b6050c05b8af3019a075205dc0191f3601fe02186750e0a15140d58e9d094e044a038c019050a010c07080710cea1c142a280e9014e13cc089801115a60abc9e980ca80e3038400c8f9b26d5006605d838501ea0a1403880bb01e607c406680e11fba01fc1b8836f0d0a1a0c0d881b306b604440088939003205743f2831c8223004422c80e109120e7437185f902b901fe00880e100860c2c244886f00fe) (ReplayFast.packedGroup 6 0x1de49d440518076296c01d8023216200fc0088061158900960129356807700fc008903b0f1a1b943c7872b039a007c02b803b148e014402d4061839a0602028c01f0c0a234c01190b1173a08647b089b707f21aa49d48073045e08dc12c812b195d00ee02b803f002240ec3c58051003e00ec02dc05b0cfd00ee1b5803f0bd64d5c01d4057803e015c02dc44f0581015e106836b007e004481d878b0522007c33f85eb004a00ec028c33d0b2900ee01190fd2162007c01f80110d4228b44b48a2f0a960d241398a3d0c96231c4ed8a34804b17ac1b5903b0f1e1f3439586df0f161a843639459057e4d1c2c892550e0e1edc10285b880470044009803f015240ec3c5875f00762824012867f004601445899357041a015c148936321fa4a4c58b40578022004c0f780a880a3004c008803f015200ec0128a99116240ec3c587130cf60cb46408b0501d243c2012c013004900ee00f8013073d009600f844f1631007e012803f0106073400f8341216e19fc547914d06460cbc4e9401f804a296c00f83850cfd007e01f802513de0044041903b0f1e1f3401d8a7714b619ec5408f61003e0c9413f820d151e16b438288c6807700940098409002200fc9a9878b0e260094041803b1fb50096012867f00a20e1405f4051807e014400881c721c90146012867f0682004402b80510a762d9202bc0250315014601f81c70022128c3c686e5002614ec5918a3d21622a0c0be8ba2809300440b9853b01b100ee1258036804b0124a3f8049004a00fc0e3801109461e3c3bb840b00a200ec20584830ca21aa485b837512a206c42d6801708ee0f9c134841480771aa401f81c70022015c02d8fe5006e2544328921f0b5a354c396803b1595016e05580151a49015e13283a71dbd014635490931fce004401f80c714550126008853b007e009400880d917264b1c5b2867b00872b54017c53b0021009630280110816009401785df0912010c305873e8087102c0178489004a13f4008803f038e4c7c56a8151147a0cf4132402f807e071c00884a30f1e1f34a3f827f0b5a102c0384025802200fc0e384a30f1e1f342f5830108161a84972860d064616b42d8802f15aa291c46b4011802200fc0098005004a19fc34f8009148e00dc048824b262e1e2c024820d019602640e68043014e42c433d90fd017602f4050836902fa04ec05c404380860262024d3170f161c4c04c9357017a19ec05380b70531010e05b883a804b0e14004401180120e1433f803f002600140218009148e024498b87910292004402b803f0026001402180510092002452380910132004406593170f1a1b940358069225e2754943802502b2045c0bd93f303ae0af439780bd065a37fc0058d368093010c009800500b619fc0248091148e039c858801a80b70e1407840498026001401b8043007e02640e693170f1e1e5c36f805b00ce002406580e7009242c412e836f06e22bac0d881b30d0a1a0c05e8359253e0c7c11382d303c206349b0405b807e4c5c3c881490026001402180e700af026485880a7016e036a021c03f013207349d48173216e0c8c33f809101961a7c98b878f0f221e5c36f81490086012482781ad01b5012604c80d700120cb405e82b9032a0e2a021c0cb216e02440b9867f007e03cc8978019004900fe0098b1d159e023c03c8037007e00342c480010506145c02e850f034d00fe0098b1d159e01e401b824b1512034c01f833d146e0724047804300922d7c05b909c8093004c58e8acf006e1aa4047803f067e19fc34e832d171a0cf451b825921fa0ac411b822f195e16b40958b73175d010e047803f159e0cfc33f869d065a2e3419e8a3700c215dc21490fc807f023c9d4853b178500de031828c8063004c002402f8d523e5c4a8402b80560ea4003402b8156002c02d4013812a09c400991bf01c201fc07b842501d9004e0158271005e004c077402b806e00ac0018030806f00ac0018a7c805f00bc138802b006e48f402b8a7d02e2059c0248f32806f09c40018a7d1196243a017c02b04e200bc10e8a7d0063048c487402f84e200bc09b80570002053c2258451073a00fc73b8043006e00c48828eac806f00bc225845104e204dc02b8001073a00fc0a78e770086000c0f280370fc203ec81189e91d4500de138844b005e114409b805700020e7401f814f1cee010c018c14f00ae00dc8c28e450ea632940188e708087015c1388003190a05946c88d9703ba1644271804315a607944f48d98808703d43e38537203900fe02b8451027a2b4c076402f80ae053c01581691d123914736813d220a3a0a015c271005e0174015402f805e09f407c804304e2419c09180571c9900be082805701ca3a2c01783a9000100be0178109007d041602b839d000103e602b810501f20e74690410580ae041c082810d170631da086c90d021314fc13d410780ae3382082c0571bc503e602b8d1c808b0e9c02240f781ee015c07c840d0102349207cc057054903de02b8d28802709c4055801300ff015c692401381ee108c03f80f704e202ac3ca84db1e9a004c799816f178217840b1826c81ef01fc13880ab00ae197c81f88af1a520a9407684170a52163c691407f84e202ac03f40ed8a7e03d203fc07f0f29025613880ab0f290046008808e8083002c1464017802e01740828121075e))) (q (q (ReplayFast.packedGroup 5 0x1a8400e8ac10d5200642eb8ab90cde18e440b401d802e0754227816b14b203040e68009005e2acc1bc8ab1004a50e44fb4017802e27dc00dd4390021005e06080090d42296400d800d82360492001c04d1e92014a000c0110002000c02c83350019000e00180010216076c147400d800600ac022824880070034008800322990036008800300560004006801d002e016200ec003005604fc00e400d804200441748003001a0004085802703e207fc020801b04ae09640ec8f4306e2012c8508313024e088c4d6402780020164119801103f20694009800500420ba4001800d01c2042c9c0837706de42843428683062606c40d9831d06b2009c06482172032098c093805f2405008600880031f2d00762ca801a802f0114123400d884e0bd426d818700ee0384000810b026a0084081800d036e354c02a83bb0c4a2f02006c427008e0004085808705ea136c0c381350202007402e802b1f9a091c8df82250fbe082c00b852f006e208c06f4001801a00040708d24801b000401e8df48003023400080e11a4200341ce83bf008a00040708d27084a011c68b81dd005602042cb8c771a3a138c0279219071a1ad429a91d2800300ac0008253007233da01dc003002100ce0158248804748cc41293f0802b0bfc00840078062004c9d5849b003e02ac00380230a7614fc50d8a13258e281c0b98a190076010c24d80ab000e00341d983b1081210fc5078011002a00cc95b80b48067103c45b80331ac1005624d801f002a4ea2021c00d078a0efc22c840b08fa352401583a718fe359c7e787c68047008c01fc53f0811008e00f86a102fe008c3eb403b8a7e126c00f80ab000e00340e6867701a20e0c1c88283031e2842011d03b0f161e0488282f2803f008c00f80a2805f44243c687c30dca1e2c39a864106c243cc0cd8ff109d20042011c6a900224e0404b401f8a76033200ac005002a285434e812480233f74011802f01b200ec33f803f003e03740718011275242dc19180cf054210fc06a403b8092008e011803b002200fc01b824b1fb620bc38a403b805e00ec5b281730cfe015c50e8aaf1fce010a02bc03b005e42dc5b240518566153438a87bf053a15ec10684fd0056091a021c03b003e004401f802516ad00ee01d8051008500ee028801f15924ea40118051001e00ec85886a9051e00dc7eb8259036606d402b86670e0a487c04e8d4e80af04ac0af819080a319ec01dc023003e00ec5c48051172605cc35490b727523f5c1a281b500ae1c144638219045e08dc65740578ba6170c3c34051807e004481d803b0f1a1b940e6802321622e144db8a80807700ec0288ad502e6) (ReplayFast.packedGroup 4 0x2ab40048afd21624b1c001400f8a760022006c011000e00347ee86a9030a003c4a88075275100367ee800d00262a9a006c009007e004c02c8fdd02e603ac05980c50ba20034550400780123f744ff8131000e27ac00989f5216227ec0178a0527521aa4008818500ea003c4a8400780063f7400a800700262a9c009801f0189001e00b84c7002a001a00bc015000e0d0400a8031002a3f747e88015002e000c0128013000600540a2801d08961144058808500461024404808a804b004c96380ac802f000c00a81451fba005c29d8013015a007605b8142802f153422584510026102459e8b4f169a2cc45a185b10d3211ba00ac015148e005a00cc82f00a1005e7ee80170032000c004801d003f4b1c004401d8a7601f200cd14f0011005e85b80159fba000c00a89ff00124b1c00f401580063f740108017013e04c4016803700224bec0f883350112024c07e815b210e0054124836f031202bc2ec850f0362043a00bc01f258e01b2001cfdd002e0e14001801d0031000e001801d8022007400b4003804a000c0098b10804b005c010d3250021000e001853b00c9007619a81f125f622f407e80c300de093a001c1cd1e8a005c008853b00f6000c1bc9439066a00d457580a48033004c5854017802e3f7455d40178022005c0ea8a590012)) (q (ReplayFast.packedGroup 3 0x2bac00c80030029000600980010009007e00080c4803b0004056401780022d3a00ac001165d003e0008b548017286c000c01500ba0004007800a802b00ac01b80090016060c00a400b8012002a008c033000d00260048010801b00340084015a5f60042007c24f0021000e33d800280130cd4004400d800203fa005d14d000d002619b8007801214ec0068a67001a003c00a8ae7002205f47ee807d00262ab40048afd000e40ec3c686e5258e026c5418003002e04545798a3f006e002c0b5812d15be0ca42ca8029059217643ea4017955a000c51f8037051e0aa40b58595025a076456f4015801a003c7ee807d0026) (q (ReplayFast.packedGroup 1 0x4c00180210a760072001c01b000e00040098009000a00ec9d4800d002e002c00786a10005003629d80008013001401d8376800b002400680108007) (ReplayFast.packedGroup 0 0x1fba004c001801f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29610 : (runProg 6 (evenMask 217) (s29610,get4 s29610 0) p29610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6369 := (m.poolC false [23, 36] [30] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h38 h54 h78 h88 h94 h96 h100 h102 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u37 := (R u54 (R u38 (R u34 Z1930 34) 38) 54)
  have u40 := (R u54 (R u38 (R u34 Z1936 34) 38) 54)
  have u46 := (R u54 (R u38 (R u34 Z1941 34) 38) 54)
  have u6 := (R u54 (R u38 (R u34 Z1943 34) 38) 54)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u54 (R u49 (R u34 Z2547 34) 49) 54)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s29610 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z910,(R Z4934 u20 20),Z910,Z910⟩,⟨Z2130,(R Z6051 u6 6),Z2130,Z2130⟩,⟨(R u127 Z3063 127),(R Z7230 u37 37),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4201 u20 20),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u54 Z1091 54),(R (R Z5102 u26 26) u78 78),(R u54 Z1091 54),(R u54 Z1091 54)⟩,⟨(R Z2395 u102 102),(R Z6728 u6 6),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3247 63),(R (R Z7505 u40 40) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4424,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5311 u20 20),Z1341,Z1341⟩,⟨(R (R Z2669 u20 20) u50 50),(R Z6916 u6 6),(R (R Z2669 u20 20) u50 50),(R (R Z2669 u20 20) u50 50)⟩,⟨Z3498,(R (R Z7769 u37 37) u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z630 15),(R Z4765 u78 78),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u50 50),Z5506,(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u50 50),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u50 50)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7071 u94 94),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,Z4958,Z961,Z961⟩,⟨Z2172,Z6147,Z2172,Z2172⟩,⟨(R u108 Z3107 108),(R Z7296 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z276,(R Z4260 u26 26),Z276,Z276⟩,⟨Z1167,(R Z5201 u20 20),Z1167,Z1167⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6785 u37 37),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3272 63),(R (R Z7543 u37 37) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4512,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1393 u95 95),(R Z5338 u26 26),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2695,(R (R (R Z6952 u6 6) u40 40) u88 88),Z2695,Z2695⟩,⟨Z3557,(R Z7816 u37 37),Z3557,Z3557⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),Z4794,(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨(R u100 Z1851 100),(R Z5530 u26 26),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2952 113),(R Z7092 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4108,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1017 u88 88),Z4988,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u108 Z2271 108),(R Z6423 u40 40),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3128 63),(R Z7374 u37 37),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4316 u26 26),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R Z5221 u20 20),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2529 113),(R (R Z6832 u40 40) u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,Z7599,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z544 79),Z4696,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1439 96),Z5401,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u54 (R u38 Z2773 38) 54),(R (R Z6989 u6 6) u94 94),(R u54 (R u38 Z2773 38) 54),(R u54 (R u38 Z2773 38) 54)⟩,Z3602⟩,⟨⟨Z758,(R Z4821 u26 26),Z758,Z758⟩,⟨(R (R Z2001 u37 37) u40 40),(R Z5582 u26 26),(R (R Z2001 u37 37) u40 40),(R (R Z2001 u37 37) u40 40)⟩,⟨Z2995,(R Z7119 u94 94),Z2995,Z2995⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4168 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1064,(R (R Z5069 u20 20) u78 78),Z1064,Z1064⟩,⟨(R (R Z2319 u37 37) u46 46),(R (R Z6615 u37 37) u46 46),(R (R Z2319 u37 37) u46 46),(R (R Z2319 u37 37) u46 46)⟩,⟨(R u54 Z3182 54),(R Z7465 u37 37),(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R (R Z379 u6 6) u40 40),(R Z4374 u26 26),(R (R Z379 u6 6) u40 40),(R (R Z379 u6 6) u40 40)⟩,⟨Z1287,(R Z5251 u20 20),Z1287,Z1287⟩,⟨(R u49 Z2595 49),(R (R Z6887 u6 6) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3437,(R Z7672 u40 40),Z3437,Z3437⟩⟩,⟨⟨Z594,Z4735,Z594,Z594⟩,⟨Z1510,(R Z5428 u26 26),Z1510,Z1510⟩,⟨(R u127 Z2846 127),(R (R Z7023 u6 6) u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3682⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4888,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z2074 100),Z5869,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3015,Z7160,Z3015,Z3015⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4000,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z914,(R Z4938 u26 26),Z914,Z914⟩,⟨Z2135,(R (R Z6073 u6 6) u40 40),Z2135,Z2135⟩,⟨Z3084,(R Z7245 u94 94),Z3084,Z3084⟩⟩,⟨⟨Z194,(R Z4232 u20 20),Z194,Z194⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R Z5111 u26 26) u78 78),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6736,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3251 127),(R Z7511 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4456,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,Z5315,Z1364,Z1364⟩,⟨Z2678,(R (R Z6932 u6 6) u88 88),Z2678,Z2678⟩,⟨Z3505,(R Z7776 u40 40),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4770 u20 20) u26 26),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5514 u26 26),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2911 u88 88) u118 118),Z7076,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,Z4965,Z966,Z966⟩,⟨Z2181,(R Z6207 u40 40),Z2181,Z2181⟩,⟨(R u108 Z3111 108),(R (R Z7313 u40 40) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z296 u102 102),Z4284,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5205 u20 20),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2492 108),(R (R Z6795 u88 88) u94 94),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7549 u40 40) u88 88),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z501,Z4636,Z501,Z501⟩,⟨(R u96 Z1421 96),Z5348,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2738 113),(R (R Z6958 u6 6) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R (R Z7829 u40 40) u46 46),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z731 15),Z4798,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5563 u26 26),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u113 Z2958 113),(R Z7100 u40 40),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4120,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1022 u88 88),Z5039,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6479 u46 46),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3139 63),(R Z7399 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4324,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1265,(R (R Z5228 u20 20) u26 26),Z1265,Z1265⟩,⟨(R u113 Z2533 113),(R (R Z6856 u37 37) u40 40),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3355,(R Z7609 u37 37),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z556 79),Z4708,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,Z5409,Z1452,Z1452⟩,⟨(R u63 Z2811 63),(R (R Z7005 u6 6) u46 46),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3632⟩,⟨⟨(R u15 Z763 15),(R Z4825 u26 26),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2007,(R Z5586 u26 26),Z2007,Z2007⟩,⟨Z3002,(R Z7138 u40 40),Z3002,Z3002⟩,Z3858⟩⟩,⟨⟨⟨Z146,(R Z4178 u78 78),Z146,Z146⟩,⟨Z1071,(R Z5073 u78 78),Z1071,Z1071⟩,⟨Z2329,(R Z6643 u40 40),Z2329,Z2329⟩,⟨Z3209,(R Z7483 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z392,(R Z4400 u26 26),Z392,Z392⟩,⟨Z1322,(R Z5288 u20 20),Z1322,Z1322⟩,⟨(R u49 Z2610 49),(R (R Z6893 u6 6) u37 37),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R (R Z7701 u46 46) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z603,Z4744,Z603,Z603⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5439,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2852 127),(R Z7035 u6 6),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3688⟩,⟨⟨(R (R (R Z886 u20 20) u26 26) u50 50),Z4902,(R (R (R Z886 u20 20) u26 26) u50 50),(R (R (R Z886 u20 20) u26 26) u50 50)⟩,⟨Z2084,Z5963,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R Z7177 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),Z4946,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2146,(R Z6091 u6 6),Z2146,Z2146⟩,⟨(R Z3095 u44 44),(R Z7272 u40 40),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4242 u20 20),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,(R Z5175 u78 78),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6744 u46 46),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z7516 u88 88) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4484,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,Z5326,Z1376,Z1376⟩,⟨Z2684,(R (R Z6939 u6 6) u40 40),Z2684,Z2684⟩,⟨Z3521,(R (R Z7797 u37 37) u40 40),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z660 79),(R Z4780 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1796 100),(R Z5519 u26 26),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2921 49),(R Z7082 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4066 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R Z4972 u26 26),Z999,Z999⟩,⟨(R Z2214 u44 44),Z6347,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3115,(R Z7344 u94 94),Z3115,Z3115⟩⟩,⟨⟨Z300,Z4298,Z300,Z300⟩,⟨Z1186,(R Z5209 u20 20),Z1186,Z1186⟩,⟨Z2504,(R Z6807 u94 94),Z2504,Z2504⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7565 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R Z508 u78 78),Z4656,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u96 Z1427 96),Z5359,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2745 113),(R (R Z6964 u6 6) u40 40),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3582,(R Z7850 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z742 79),Z4809,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,(R Z5569 u26 26),Z1911,Z1911⟩,⟨Z2977,Z7106,Z2977,Z2977⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4132 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1046,Z5053,Z1046,Z1046⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6511 u94 94),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3153 127),(R (R Z7407 u46 46) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4352,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1273,(R (R Z5232 u20 20) u26 26),Z1273,Z1273⟩,⟨(R u113 Z2538 113),(R Z6863 u40 40),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,(R Z7617 u40 40),Z3395,Z3395⟩⟩,⟨⟨Z567,Z4720,Z567,Z567⟩,⟨Z1490,Z5415,Z1490,Z1490⟩,⟨(R u63 Z2821 63),(R (R Z7010 u6 6) u37 37),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3639⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4837,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2025,Z5698,Z2025,Z2025⟩,⟨Z3007,(R (R Z7148 u37 37) u46 46),Z3007,Z3007⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4188 u78 78),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1076,(R Z5085 u78 78),Z1076,Z1076⟩,⟨Z2343,Z6671,Z2343,Z2343⟩,⟨(R Z3226 u94 94),(R Z7492 u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4408 u26 26),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1329,(R Z5296 u20 20),Z1329,Z1329⟩,⟨(R u113 Z2632 113),(R Z6898 u6 6),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R (R Z7711 u37 37) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4751 u20 20) u78 78),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z5451,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u54 Z2863 54),(R Z7046 u40 40),(R u54 Z2863 54),(R u54 Z2863 54)⟩,Z3704⟩,⟨⟨Z901,(R Z4914 u78 78),Z901,Z901⟩,⟨(R Z2107 u33 33),(R Z6003 u40 40),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z3037 63),(R Z7206 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,Z4950,Z950,Z950⟩,⟨(R u108 Z2165 108),Z6119,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3100 108),(R Z7287 u46 46),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4252 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1150,(R (R Z5194 u20 20) u26 26),Z1150,Z1150⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6757 u40 40),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7532 u40 40) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z470,Z4500,Z470,Z470⟩,⟨(R Z1388 u95 95),(R Z5333 u26 26),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u100 Z2690 100),(R (R Z6947 u6 6) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3547,(R (R Z7804 u37 37) u46 46),Z3547,Z3547⟩⟩,⟨⟨(R (R Z693 u6 6) u46 46),(R Z4785 u26 26),(R (R Z693 u6 6) u46 46),(R (R Z693 u6 6) u46 46)⟩,⟨Z1808,(R Z5526 u26 26),Z1808,Z1808⟩,⟨(R u113 Z2940 113),(R (R Z7087 u37 37) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4092,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1010,(R Z4976 u26 26),Z1010,Z1010⟩,⟨(R u108 Z2223 108),(R Z6379 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,(R Z7363 u40 40),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),Z4304,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1205 u20 20),(R Z5217 u20 20),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u113 Z2525 113),(R Z6814 u46 46),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R (R Z7584 u46 46) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨(R u96 Z1433 96),Z5394,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u54 Z2762 54),(R (R Z6975 u6 6) u40 40),(R u54 Z2762 54),(R u54 Z2762 54)⟩,Z3593⟩,⟨⟨(R u79 Z747 79),(R Z4814 u26 26),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),(R Z5578 u26 26),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2990 u26 26) u50 50),Z7112,(R (R Z2990 u26 26) u50 50),(R (R Z2990 u26 26) u50 50)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4140 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1053,(R (R Z5058 u20 20) u78 78),Z1053,Z1053⟩,⟨(R u108 Z2291 108),Z6579,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3164 127),(R (R Z7436 u37 37) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z370,Z4364,Z370,Z370⟩,⟨Z1282,(R Z5243 u20 20),Z1282,Z1282⟩,⟨(R u113 Z2571 113),Z6873,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3418,(R (R Z7639 u46 46) u94 94),Z3418,Z3418⟩⟩,⟨⟨Z579,Z4730,Z579,Z579⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5419 u26 26),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u127 Z2834 127),(R (R Z7016 u6 6) u40 40),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4848,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z2061 100),Z5847,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3011,(R (R Z7154 u40 40) u46 46),Z3011,Z3011⟩,Z3873⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4194 u20 20),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1081,(R Z5089 u78 78),Z1081,Z1081⟩,⟨Z2375,(R Z6718 u6 6),Z2375,Z2375⟩,⟨(R u63 Z3232 63),(R Z7500 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4414 u26 26),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1336 u94 94),(R Z5307 u20 20),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2636 113),(R (R Z6906 u6 6) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,(R Z7720 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z619 15),(R Z4756 u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5492,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u54 Z2874 54),Z7062,(R u54 Z2874 54),(R u54 Z2874 54)⟩,Z3716⟩,⟨⟨Z905,(R (R Z4923 u20 20) u26 26),Z905,Z905⟩,⟨Z2112,Z6025,Z2112,Z2112⟩,⟨(R u127 Z3056 127),(R Z7219 u37 37),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3982 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3993 u26 26),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z911,(R Z4935 u20 20),Z911,Z911⟩,⟨Z2131,(R (R Z6059 u6 6) u94 94),Z2131,Z2131⟩,⟨Z3068,(R (R Z7240 u37 37) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u100 Z186 100),(R Z4204 u20 20),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u54 Z1094 54),(R (R Z5103 u26 26) u78 78),(R u54 Z1094 54),(R u54 Z1094 54)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6730 u6 6),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3248 127),(R Z7506 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4440,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5312 u20 20),Z1343,Z1343⟩,⟨(R (R (R Z2670 u20 20) u36 36) u50 50),(R (R Z6921 u6 6) u94 94),(R (R (R Z2670 u20 20) u36 36) u50 50),(R (R (R Z2670 u20 20) u36 36) u50 50)⟩,⟨Z3500,(R (R Z7772 u37 37) u46 46),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z632 15),(R Z4767 u78 78),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1765,Z5507,Z1765,Z1765⟩,⟨(R (R Z2908 u88 88) u118 118),Z7073,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4048,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z962,Z4959,Z962,Z962⟩,⟨(R u108 Z2174 108),(R Z6155 u46 46),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3108,(R Z7307 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z285,Z4262,Z285,Z285⟩,⟨Z1168,(R Z5202 u20 20),Z1168,Z1168⟩,⟨(R (R Z2478 u40 40) u46 46),Z6792,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3291 127),(R (R Z7545 u37 37) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4624,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1394,(R Z5339 u26 26),Z1394,Z1394⟩,⟨Z2700,(R (R Z6953 u6 6) u88 88),Z2700,Z2700⟩,⟨Z3559,(R Z7820 u40 40),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z726 15),Z4795,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5531 u26 26),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2953 113),(R Z7094 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4112,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1018 u88 88),Z4995,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u108 Z2272 108),(R Z6435 u46 46),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3136 63),(R Z7380 u40 40),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4318,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R (R Z5222 u20 20) u26 26),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2530 113),(R (R Z6835 u46 46) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3341,(R Z7601 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z550 79),Z4700,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1440,Z5404,Z1440,Z1440⟩,⟨(R u54 (R Z2775 u50 50) 54),(R (R Z6991 u6 6) u94 94),(R u54 (R Z2775 u50 50) 54),(R u54 (R Z2775 u50 50) 54)⟩,Z3604⟩,⟨⟨(R u15 Z759 15),(R Z4822 u26 26),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2002 u40 40),(R Z5583 u26 26),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2997,(R (R Z7120 u37 37) u94 94),Z2997,Z2997⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4172 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1065,(R (R Z5070 u20 20) u78 78),Z1065,Z1065⟩,⟨Z2326,(R Z6627 u37 37),Z2326,Z2326⟩,⟨(R u54 Z3188 54),(R Z7467 u37 37),(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨Z380,(R Z4376 u26 26),Z380,Z380⟩,⟨Z1316,(R Z5255 u20 20),Z1316,Z1316⟩,⟨(R u49 Z2597 49),(R Z6888 u6 6),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,Z7677,Z3451,Z3451⟩⟩,⟨⟨(R u108 Z595 108),Z4736,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1520,(R Z5429 u26 26),Z1520,Z1520⟩,⟨(R u127 Z2847 127),(R Z7024 u6 6),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3683⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4898,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z2075 100),Z5870,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3016,(R Z7167 u46 46),Z3016,Z3016⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4001,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z915,Z4939,Z915,Z915⟩,⟨Z2136,(R (R Z6075 u6 6) u40 40),Z2136,Z2136⟩,⟨Z3086,(R (R Z7265 u37 37) u40 40),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z206 1),(R Z4236 u20 20),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5112 u26 26) u78 78),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6737 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7513 u88 88) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4460,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,Z5323,Z1366,Z1366⟩,⟨(R u100 Z2679 100),(R Z6934 u6 6),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3506,(R (R Z7778 u40 40) u46 46),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z657 79),(R Z4771 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z5515 u26 26),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2912,(R Z7078 u46 46),Z2912,Z2912⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4060,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,(R Z4966 u26 26),Z967,Z967⟩,⟨(R Z2187 u98 98),(R Z6219 u46 46),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3112,(R (R Z7316 u46 46) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4288,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5206 u20 20),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2493 108),(R (R Z6799 u40 40) u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3295 127),(R (R Z7551 u40 40) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z505,Z4640,Z505,Z505⟩,⟨Z1422,Z5349,Z1422,Z1422⟩,⟨(R u113 Z2739 113),(R (R Z6960 u6 6) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R Z7831 u40 40),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z732 15),(R Z4799 u26 26),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1863 100),(R Z5564 u26 26),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2961,Z7101,Z2961,Z2961⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4122 u20 20) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,Z5040,Z1023,Z1023⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6483,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3140 63),(R (R Z7400 u88 88) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4340,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1267,(R (R Z5229 u20 20) u26 26),Z1267,Z1267⟩,⟨(R u113 Z2534 113),(R (R Z6859 u37 37) u46 46),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z7611 u37 37),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z557 79),Z4712,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1466,Z5412,Z1466,Z1466⟩,⟨(R u63 Z2814 63),(R Z7006 u6 6),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3633⟩,⟨⟨(R u15 Z765 15),Z4826,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2015,Z5635,Z2015,Z2015⟩,⟨Z3004,Z7139,Z3004,Z3004⟩,Z3859⟩⟩,⟨⟨⟨Z152,(R Z4180 u78 78),Z152,Z152⟩,⟨Z1072,(R (R Z5074 u26 26) u78 78),Z1072,Z1072⟩,⟨Z2330,(R Z6651 u40 40),Z2330,Z2330⟩,⟨Z3215,(R Z7485 u46 46),Z3215,Z3215⟩⟩,⟨⟨Z394,(R Z4402 u26 26),Z394,Z394⟩,⟨Z1323,(R Z5289 u20 20),Z1323,Z1323⟩,⟨(R u113 Z2621 113),(R (R Z6894 u6 6) u40 40),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3462,(R (R (R Z7705 u37 37) u40 40) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u108 Z604 108),Z4747,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5440,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2855,(R Z7039 u88 88),Z2855,Z2855⟩,Z3697⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R (R Z4904 u20 20) u78 78),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z2095,(R Z5987 u94 94),Z2095,Z2095⟩,⟨(R u63 Z3025 63),(R Z7188 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z3902 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4024,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),Z4947,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u34 Z2156 34),(R Z6099 u6 6),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3096 u44 44),(R (R Z7274 u40 40) u46 46),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4244 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1130,(R Z5187 u78 78),Z1130,Z1130⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6747,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R (R Z7518 u46 46) u88 88) u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z455,Z4488,Z455,Z455⟩,⟨Z1381,(R Z5327 u26 26),Z1381,Z1381⟩,⟨(R u100 Z2685 100),(R Z6943 u6 6),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3536,(R (R (R Z7799 u37 37) u40 40) u46 46),Z3536,Z3536⟩⟩,⟨⟨(R Z669 u78 78),(R Z4781 u20 20),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u100 Z1797 100),(R Z5520 u26 26),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2926 49),(R Z7083 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4068 u26 26),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1000,(R Z4973 u26 26),Z1000,Z1000⟩,⟨(R u108 Z2217 108),(R (R Z6357 u88 88) u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3116 108),(R (R Z7345 u37 37) u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z302 15),Z4300,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1192,(R Z5210 u20 20),Z1192,Z1192⟩,⟨(R u49 Z2515 49),(R Z6810 u37 37),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,Z7577,Z3317,Z3317⟩⟩,⟨⟨Z509,Z4660,Z509,Z509⟩,⟨Z1429,Z5360,Z1429,Z1429⟩,⟨(R Z2750 u118 118),(R Z6968 u6 6),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3585⟩,⟨⟨(R u79 Z743 79),Z4810,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,(R Z5570 u26 26),Z1912,Z1912⟩,⟨(R Z2986 u50 50),Z7109,(R Z2986 u50 50),(R Z2986 u50 50)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4134 u26 26) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,Z5054,Z1048,Z1048⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z6519 u46 46) u94 94),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3154 127),(R Z7410 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z349,Z4356,Z349,Z349⟩,⟨Z1274,(R (R Z5233 u20 20) u26 26),Z1274,Z1274⟩,⟨(R u113 Z2539 113),(R (R Z6865 u40 40) u46 46),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3412,Z7622,Z3412,Z3412⟩⟩,⟨⟨Z568,Z4724,Z568,Z568⟩,⟨Z1493,Z5416,Z1493,Z1493⟩,⟨(R u63 Z2823 63),(R (R (R Z7012 u6 6) u37 37) u46 46),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3641⟩,⟨⟨(R u79 Z793 79),Z4841,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2027,Z5702,Z2027,Z2027⟩,⟨Z3008,(R Z7149 u37 37),Z3008,Z3008⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4189 u20 20),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1077,(R Z5086 u78 78),Z1077,Z1077⟩,⟨Z2344,(R Z6691 u46 46),Z2344,Z2344⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7494 u40 40) u88 88),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4410 u26 26),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1330,(R Z5297 u20 20),Z1330,Z1330⟩,⟨(R u113 Z2633 113),(R Z6900 u6 6),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R (R (R Z7714 u40 40) u46 46) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u108 Z611 108),(R Z4752 u78 78),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5484,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2866,Z7052,Z2866,Z2866⟩,Z3706⟩,⟨⟨Z902,(R Z4918 u78 78),Z902,Z902⟩,⟨(R Z2108 u33 33),Z6007,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z3049 127),(R (R Z7208 u40 40) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4036,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,Z4951,Z951,Z951⟩,⟨(R u108 Z2166 108),Z6135,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3101,(R Z7289 u46 46),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z237 65),Z4254,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1153,(R Z5195 u20 20),Z1153,Z1153⟩,⟨Z2454,(R Z6768 u94 94),Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R Z7538 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z472,Z4504,Z472,Z472⟩,⟨(R Z1389 u95 95),(R Z5334 u26 26),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2691,(R (R (R Z6948 u6 6) u88 88) u94 94),Z2691,Z2691⟩,⟨Z3550,(R Z7805 u37 37),Z3550,Z3550⟩⟩,⟨⟨(R Z694 u46 46),Z4786,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1817,(R Z5527 u26 26),Z1817,Z1817⟩,⟨(R u113 Z2943 113),(R (R Z7088 u40 40) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4098,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1011,(R Z4977 u26 26),Z1011,Z1011⟩,⟨Z2241,(R Z6399 u88 88),Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z7369,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4312,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5218 u20 20),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u113 Z2526 113),Z6817,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R Z7585 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z518 15),Z4680,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1435,Z5395,Z1435,Z1435⟩,⟨(R u54 (R u38 Z2767 38) 54),(R (R Z6983 u6 6) u94 94),(R u54 (R u38 Z2767 38) 54),(R u54 (R u38 Z2767 38) 54)⟩,Z3595⟩,⟨⟨(R u79 Z748 79),(R Z4818 u26 26),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),(R Z5579 u26 26),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2991 u26 26) u50 50),(R Z7114 u46 46),(R (R Z2991 u26 26) u50 50),(R (R Z2991 u26 26) u50 50)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4144 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1057,(R (R (R Z5059 u20 20) u26 26) u78 78),Z1057,Z1057⟩,⟨Z2295,(R Z6587 u46 46),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z7437 u40 40) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z4366,(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1283,(R Z5244 u20 20),Z1283,Z1283⟩,⟨(R u113 Z2576 113),(R Z6878 u46 46),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3420,(R Z7653 u40 40),Z3420,Z3420⟩⟩,⟨⟨Z582,Z4732,Z582,Z582⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5423 u26 26),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u127 Z2837 127),(R (R (R Z7018 u6 6) u40 40) u46 46),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4879,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z2062 100),Z5849,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3012,(R Z7155 u40 40),Z3012,Z3012⟩,Z3874⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4196 u20 20),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u54 Z1083 54),(R Z5095 u78 78),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2377,(R (R Z6720 u6 6) u94 94),Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R (R Z7501 u88 88) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4416 u26 26),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1337 u94 94),(R Z5308 u20 20),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2645,(R (R Z6909 u6 6) u37 37),Z2645,Z2645⟩,⟨Z3493,(R (R Z7727 u46 46) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z620 15),(R Z4761 u78 78),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5493,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2884 u40 40),Z7067,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3718⟩,⟨⟨Z906,(R Z4925 u20 20),Z906,Z906⟩,⟨Z2113,Z6027,Z2113,Z2113⟩,⟨(R u127 Z3057 127),(R Z7220 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3984 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3994 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z912,(R Z4936 u20 20),Z912,Z912⟩,⟨Z2133,(R Z6067 u6 6),Z2133,Z2133⟩,⟨Z3071,(R (R Z7241 u40 40) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u100 Z187 100),(R Z4208 u20 20),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1108,(R (R Z5107 u26 26) u78 78),Z1108,Z1108⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6734 u88 88),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3249 127),(R (R Z7508 u46 46) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4448,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R Z5313 u26 26),Z1362,Z1362⟩,⟨(R (R (R Z2671 u20 20) u36 36) u50 50),(R (R Z6925 u6 6) u40 40),(R (R (R Z2671 u20 20) u36 36) u50 50),(R (R (R Z2671 u20 20) u36 36) u50 50)⟩,⟨Z3501,(R Z7773 u37 37),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z633 15),(R Z4768 u20 20),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1782,(R Z5509 u26 26),Z1782,Z1782⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7074 u37 37),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4052 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z964,Z4962,Z964,Z964⟩,⟨(R u108 Z2175 108),Z6159,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3109 108),(R (R Z7309 u88 88) u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z294 u78 78),Z4264,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1174,(R Z5203 u20 20),Z1174,Z1174⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6793 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3292 127),(R (R Z7546 u40 40) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4628,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1404,Z5344,Z1404,Z1404⟩,⟨(R u54 (R u49 Z2701 49) 54),(R (R (R Z6955 u6 6) u46 46) u88 88),(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,⟨Z3560,(R Z7822 u40 40),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z727 15),Z4796,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5559 u26 26),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2955 113),(R Z7096 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1019 u88 88),Z4999,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6463 u37 37),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3137 63),Z7387,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4320,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1262,(R (R Z5223 u20 20) u26 26),Z1262,Z1262⟩,⟨(R u113 Z2531 113),(R Z6836 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,Z7604,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z551 79),Z4704,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1444,Z5405,Z1444,Z1444⟩,⟨Z2806,(R (R Z7001 u6 6) u37 37),Z2806,Z2806⟩,Z3613⟩,⟨⟨(R u15 Z760 15),(R Z4823 u26 26),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2004,(R Z5584 u26 26),Z2004,Z2004⟩,⟨Z2998,(R (R Z7121 u40 40) u94 94),Z2998,Z2998⟩,Z3848⟩⟩,⟨⟨⟨Z139,(R Z4174 u78 78),Z139,Z139⟩,⟨Z1069,(R (R Z5071 u20 20) u78 78),Z1069,Z1069⟩,⟨Z2327,(R Z6631 u40 40),Z2327,Z2327⟩,⟨(R u54 Z3195 54),(R (R Z7470 u40 40) u46 46),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨Z383,(R Z4392 u26 26),Z383,Z383⟩,⟨Z1317,(R Z5256 u20 20),Z1317,Z1317⟩,⟨(R u49 Z2598 49),(R Z6889 u6 6),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R Z7682 u46 46),Z3452,Z3452⟩⟩,⟨⟨Z599,(R Z4737 u26 26),Z599,Z599⟩,⟨(R (R Z1522 u26 26) u32 32),(R Z5430 u26 26),(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R u127 Z2849 127),(R Z7026 u6 6),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4900,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2080 u102 102),(R Z5955 u6 6),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3017,(R Z7169 u46 46),Z3017,Z3017⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4002,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z4944,Z917,Z917⟩,⟨(R u34 Z2144 34),(R Z6079 u6 6),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z3092 u44 44),(R (R Z7268 u37 37) u46 46),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4238 u20 20),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5113 u26 26) u78 78),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6741 u40 40),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R Z7514 u37 37) u88 88) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4466,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,Z5324,Z1369,Z1369⟩,⟨Z2680,(R (R Z6935 u6 6) u94 94),Z2680,Z2680⟩,⟨Z3517,(R Z7779 u40 40),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z658 79),(R Z4772 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5517 u26 26),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u49 Z2917 49),Z7079,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3759⟩⟩,⟨⟨⟨Z35,Z4062,Z35,Z35⟩,⟨Z969,(R Z4967 u26 26),Z969,Z969⟩,⟨Z2189,Z6223,Z2189,Z2189⟩,⟨(R u108 Z3113 108),(R Z7319 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4292,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5207 u20 20),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2494,(R (R Z6802 u46 46) u88 88),Z2494,Z2494⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7556 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R Z506 u78 78),Z4644,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u96 Z1425 96),Z5350,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2743 113),(R Z6962 u6 6),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,(R Z7839 u46 46),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z735 15),Z4800,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5565 u26 26),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2965,(R Z7103 u46 46),Z2965,Z2965⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4124 u20 20) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,Z5041,Z1025,Z1025⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z6503 u37 37) u94 94),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3151 127),(R (R Z7403 u37 37) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4344,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1268,(R (R Z5230 u20 20) u26 26),Z1268,Z1268⟩,⟨(R u113 Z2535 113),(R Z6860 u37 37),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R Z7612 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z562,Z4716,Z562,Z562⟩,⟨Z1470,Z5413,Z1470,Z1470⟩,⟨(R u63 Z2815 63),(R Z7008 u6 6),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3635⟩,⟨⟨(R u15 Z767 15),Z4832,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2016,Z5647,Z2016,Z2016⟩,⟨Z3005,Z7144,Z3005,Z3005⟩,Z3860⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4182 u78 78),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1074,(R Z5075 u78 78),Z1074,Z1074⟩,⟨Z2339,(R Z6659 u46 46),Z2339,Z2339⟩,⟨(R Z3224 u118 118),(R Z7489 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4404 u26 26),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1324,(R Z5294 u20 20),Z1324,Z1324⟩,⟨(R u113 Z2622 113),(R Z6895 u6 6),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3463,(R (R (R Z7708 u37 37) u46 46) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u108 Z606 108),Z4748,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5447,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2859,(R Z7042 u94 94),Z2859,Z2859⟩,Z3699⟩,⟨⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R Z4905 u78 78),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨(R Z2104 u33 33),Z5995,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z3030 63),(R Z7191 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z3918 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z4948,Z948,Z948⟩,⟨(R (R Z2159 u44 44) u46 46),Z6111,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3097 u44 44),(R Z7275 u40 40),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4246 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,(R Z5190 u78 78),Z1133,Z1133⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6750 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R (R Z7519 u88 88) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z459,Z4492,Z459,Z459⟩,⟨Z1382,(R Z5328 u26 26),Z1382,Z1382⟩,⟨Z2686,(R Z6945 u6 6),Z2686,Z2686⟩,⟨Z3542,(R (R Z7800 u37 37) u40 40),Z3542,Z3542⟩⟩,⟨⟨Z677,(R Z4782 u20 20),Z677,Z677⟩,⟨(R u100 Z1799 100),(R Z5524 u26 26),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2930 49),(R (R Z7084 u88 88) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,(R Z4974 u26 26),Z1004,Z1004⟩,⟨(R u108 Z2218 108),(R (R Z6369 u37 37) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3117 108),(R (R Z7346 u40 40) u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z305 15),Z4301,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1198,(R Z5214 u20 20),Z1198,Z1198⟩,⟨(R u49 Z2518 49),(R Z6811 u40 40),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z7579 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z510 u78 78),Z4664,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 Z1431 96),Z5362,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u54 (R u38 Z2756 38) 54),(R Z6970 u6 6),(R u54 (R u38 Z2756 38) 54),(R u54 (R u38 Z2756 38) 54)⟩,Z3589⟩,⟨⟨(R u79 Z744 79),Z4811,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1918 u102 102),(R Z5571 u26 26),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2987 u26 26) u50 50),(R Z7110 u37 37),(R (R Z2987 u26 26) u50 50),(R (R Z2987 u26 26) u50 50)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4136 u26 26) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1051,Z5055,Z1051,Z1051⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6571 u37 37),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3162 127),Z7422,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,Z4360,Z353,Z353⟩,⟨Z1277,(R (R Z5234 u20 20) u26 26),Z1277,Z1277⟩,⟨(R u113 Z2540 113),(R Z6866 u40 40),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3413,(R Z7627 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z573,Z4726,Z573,Z573⟩,⟨(R (R Z1494 u94 94) u95 95),Z5417,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u63 Z2826 63),(R (R Z7013 u6 6) u37 37),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3642⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4845,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2028,Z5705,Z2028,Z2028⟩,⟨Z3009,(R Z7151 u37 37),Z3009,Z3009⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4190 u20 20),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1078,(R Z5087 u78 78),Z1078,Z1078⟩,⟨Z2345,(R Z6699 u46 46),Z2345,Z2345⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7497 u46 46) u88 88),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z406,(R Z4412 u26 26),Z406,Z406⟩,⟨Z1334,(R Z5300 u20 20),Z1334,Z1334⟩,⟨(R u113 Z2634 113),(R Z6902 u6 6),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R (R Z7715 u40 40) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z612,(R (R Z4754 u26 26) u78 78),Z612,Z612⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5490,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u54 Z2870 54),Z7055,(R u54 Z2870 54),(R u54 Z2870 54)⟩,Z3708⟩,⟨⟨Z903,(R Z4921 u20 20),Z903,Z903⟩,⟨(R Z2109 u33 33),(R Z6015 u46 46),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3050 127),(R (R Z7211 u46 46) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R Z4952 u26 26),Z952,Z952⟩,⟨Z2168,(R Z6139 u37 37),Z2168,Z2168⟩,⟨(R u108 Z3105 108),Z7291,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4257 u26 26),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1154,(R Z5196 u20 20),Z1154,Z1154⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6779 u88 88),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3269 63),(R (R (R Z7539 u37 37) u40 40) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4508,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1390 u95 95),(R Z5336 u26 26),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u100 Z2692 100),(R (R Z6950 u6 6) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3553,(R (R Z7812 u37 37) u46 46),Z3553,Z3553⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),Z4792,(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5528 u26 26),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2946 113),(R Z7089 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1012,(R Z4978 u26 26),Z1012,Z1012⟩,⟨(R u108 Z2269 108),(R Z6405 u94 94),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3126 63),(R (R Z7370 u37 37) u40 40),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4313 u26 26),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1235,(R Z5219 u20 20),Z1235,Z1235⟩,⟨(R u113 Z2527 113),(R Z6830 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R Z7587 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z519 15),Z4684,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1437 96),Z5399,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u54 Z2768 54),(R (R (R Z6984 u6 6) u37 37) u94 94),(R u54 Z2768 54),(R u54 Z2768 54)⟩,Z3596⟩,⟨⟨(R u79 Z751 79),(R Z4819 u26 26),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R Z5580 u26 26),Z1923,Z1923⟩,⟨Z2992,Z7115,Z2992,Z2992⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4160 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1058,(R (R Z5060 u20 20) u78 78),Z1058,Z1058⟩,⟨(R (R Z2317 u37 37) u46 46),Z6599,(R (R Z2317 u37 37) u46 46),(R (R Z2317 u37 37) u46 46)⟩,⟨(R u127 Z3166 127),(R (R Z7440 u46 46) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z376 u6 6) u40 40),Z4368,(R (R Z376 u6 6) u40 40),(R (R Z376 u6 6) u40 40)⟩,⟨Z1285,(R Z5245 u20 20),Z1285,Z1285⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6880 u46 46),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3432,(R Z7664 u37 37),Z3432,Z3432⟩⟩,⟨⟨(R Z588 u44 44),(R Z4733 u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1499 u95 95),(R Z5424 u26 26),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 Z2840 127),(R (R Z7019 u6 6) u40 40),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4882,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z2063 100),Z5850,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3013,(R Z7157 u40 40),Z3013,Z3013⟩,Z3875⟩⟩,⟨⟨⟨Z179,(R (R Z4197 u20 20) u26 26),Z179,Z179⟩,⟨(R u54 Z1085 54),(R Z5098 u78 78),(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨Z2380,(R (R Z6724 u6 6) u40 40),Z2380,Z2380⟩,⟨(R u63 Z3238 63),(R Z7503 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4418 u26 26),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1339 u94 94),(R Z5309 u20 20),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2647,(R (R Z6910 u6 6) u40 40),Z2647,Z2647⟩,⟨Z3495,(R (R Z7729 u46 46) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z621 15),(R Z4762 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5503,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2891,(R Z7068 u88 88),Z2891,Z2891⟩,Z3719⟩,⟨⟨Z907,(R Z4930 u20 20),Z907,Z907⟩,⟨Z2115,(R Z6031 u6 6),Z2115,Z2115⟩,⟨(R u127 Z3061 127),Z7226,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3996 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,Z4937,Z913,Z913⟩,⟨Z2134,(R (R Z6071 u6 6) u37 37),Z2134,Z2134⟩,⟨Z3075,(R (R Z7244 u46 46) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z188,(R Z4228 u20 20),Z188,Z188⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5108 u26 26) u78 78),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6735,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3250 127),(R Z7509 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4452,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,Z5314,Z1363,Z1363⟩,⟨(R (R (R Z2673 u20 20) u36 36) u50 50),(R Z6929 u6 6),(R (R (R Z2673 u20 20) u36 36) u50 50),(R (R (R Z2673 u20 20) u36 36) u50 50)⟩,⟨Z3503,(R Z7775 u37 37),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z634 15),(R Z4769 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,(R Z5513 u26 26),Z1783,Z1783⟩,⟨(R Z2910 u88 88),(R Z7075 u40 40),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4056 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z965,Z4963,Z965,Z965⟩,⟨(R u108 Z2178 108),(R Z6203 u37 37),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3110,(R Z7311 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4268,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5204 u20 20),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2491 108),(R Z6794 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3293 127),(R (R (R Z7548 u40 40) u46 46) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z495,Z4632,Z495,Z495⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),Z5346,(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,⟨(R u54 (R u49 Z2707 49) 54),(R (R Z6956 u6 6) u88 88),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,⟨Z3561,(R (R Z7827 u40 40) u46 46),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z728 15),Z4797,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5562 u26 26),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u113 Z2956 113),(R Z7099 u37 37),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3797⟩⟩,⟨⟨⟨Z88,Z4118,Z88,Z88⟩,⟨(R Z1021 u88 88),Z5038,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 Z2275 108),(R Z6467 u40 40),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3138 63),(R Z7392 u46 46),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4322,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1264,(R (R Z5227 u20 20) u26 26),Z1264,Z1264⟩,⟨(R u113 Z2532 113),(R Z6838 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R (R Z7605 u37 37) u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z555 79),Z4706,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,Z5406,Z1447,Z1447⟩,⟨(R u63 Z2808 63),(R (R Z7002 u6 6) u40 40),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3620⟩,⟨⟨(R u15 Z762 15),(R Z4824 u26 26),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2006,(R Z5585 u26 26),Z2006,Z2006⟩,⟨Z3001,(R Z7125 u94 94),Z3001,Z3001⟩,Z3854⟩⟩,⟨⟨⟨Z141,(R Z4176 u78 78),Z141,Z141⟩,⟨Z1070,(R (R Z5072 u20 20) u78 78),Z1070,Z1070⟩,⟨Z2328,(R (R Z6639 u40 40) u46 46),Z2328,Z2328⟩,⟨(R Z3200 u46 46),(R Z7473 u40 40),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z390,(R Z4393 u26 26),Z390,Z390⟩,⟨Z1318,(R Z5257 u20 20),Z1318,Z1318⟩,⟨(R u49 Z2608 49),(R (R Z6890 u6 6) u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3456,(R Z7684 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u108 Z601 108),Z4738,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1526 u26 26) u32 32),Z5436,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u127 Z2850 127),(R (R Z7031 u6 6) u46 46),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3686⟩,⟨⟨Z864,Z4901,Z864,Z864⟩,⟨Z2083,Z5959,Z2083,Z2083⟩,⟨Z3018,Z7171,Z3018,Z3018⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4004,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z935,Z4945,Z935,Z935⟩,⟨(R u34 Z2145 34),(R (R Z6087 u6 6) u46 46),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z3094 u44 44),(R Z7269 u37 37),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4240 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z5114 u26 26) u78 78),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6742,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R (R (R Z7515 u40 40) u88 88) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4468,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,Z5325,Z1371,Z1371⟩,⟨(R u100 Z2683 100),(R (R Z6938 u6 6) u37 37),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3519,(R Z7781 u40 40),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z659 79),(R Z4776 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z5518 u26 26),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u49 Z2920 49),Z7081,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4064,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,(R Z4971 u26 26),Z998,Z998⟩,⟨(R Z2212 u44 44),Z6231,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3114 108),Z7331,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4296,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1185,(R (R Z5208 u20 20) u26 26),Z1185,Z1185⟩,⟨Z2495,(R Z6805 u88 88),Z2495,Z2495⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7563 u46 46) u88 88),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4648,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u96 Z1426 96),Z5351,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2744 113),(R (R Z6963 u6 6) u37 37),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3579,Z7841,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z741 15),Z4806,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R Z5568 u26 26),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨Z2966,Z7104,Z2966,Z2966⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4130 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1045,Z5051,Z1045,Z1045⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z6507 u40 40) u94 94),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3152 127),(R (R Z7404 u40 40) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4348,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1271,(R (R Z5231 u20 20) u26 26),Z1271,Z1271⟩,⟨(R u113 Z2537 113),(R Z6862 u37 37),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R (R Z7614 u40 40) u46 46),Z3392,Z3392⟩⟩,⟨⟨Z565,Z4718,Z565,Z565⟩,⟨Z1471,Z5414,Z1471,Z1471⟩,⟨(R u63 Z2820 63),(R (R (R Z7009 u6 6) u37 37) u40 40),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3637⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4834,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2024,Z5690,Z2024,Z2024⟩,⟨Z3006,(R (R Z7145 u37 37) u40 40),Z3006,Z3006⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4184 u78 78),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1075,(R Z5084 u78 78),Z1075,Z1075⟩,⟨Z2342,Z6663,Z2342,Z2342⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7490 u88 88) u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4406 u26 26),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1328,(R Z5295 u20 20),Z1328,Z1328⟩,⟨(R u113 Z2624 113),(R (R Z6897 u6 6) u46 46),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3464,(R (R Z7709 u37 37) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u108 Z607 108),Z4750,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5450,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u54 Z2860 54),(R Z7045 u37 37),(R u54 Z2860 54),(R u54 Z2860 54)⟩,Z3703⟩,⟨⟨(R (R Z889 u26 26) u50 50),(R (R Z4907 u26 26) u78 78),(R (R Z889 u26 26) u50 50),(R (R Z889 u26 26) u50 50)⟩,⟨(R Z2105 u33 33),(R Z5999 u37 37),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u63 Z3036 63),(R (R Z7204 u88 88) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z949,Z4949,Z949,Z949⟩,⟨(R u108 Z2163 108),(R Z6115 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3099,(R Z7277 u40 40),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z232 65),(R Z4248 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R Z5193 u20 20),Z1148,Z1148⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6753 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7521 u88 88) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z460,Z4496,Z460,Z460⟩,⟨Z1387,(R Z5332 u26 26),Z1387,Z1387⟩,⟨(R u100 Z2689 100),(R (R Z6946 u6 6) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3545,(R (R Z7802 u37 37) u40 40),Z3545,Z3545⟩⟩,⟨⟨Z683,(R Z4783 u20 20),Z683,Z683⟩,⟨(R u100 Z1800 100),(R Z5525 u26 26),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2932 49),(R Z7086 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4076,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1005,(R Z4975 u26 26),Z1005,Z1005⟩,⟨(R u108 Z2219 108),(R (R Z6373 u40 40) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3119,(R (R Z7349 u46 46) u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z308 15),Z4302,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5215 u20 20),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R u49 (R Z2524 u33 33) 49) u50 50),Z6812,(R (R u49 (R Z2524 u33 33) 49) u50 50),(R (R u49 (R Z2524 u33 33) 49) u50 50)⟩,⟨Z3319,(R (R Z7581 u40 40) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R Z511 u78 78),Z4672,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u96 Z1432 96),Z5393,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u54 Z2757 54),(R (R Z6971 u6 6) u94 94),(R u54 Z2757 54),(R u54 Z2757 54)⟩,Z3591⟩,⟨⟨(R u79 Z746 79),(R Z4813 u26 26),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1919 u102 102),(R Z5576 u26 26),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2989 u26 26) u50 50),(R Z7111 u40 40),(R (R Z2989 u26 26) u50 50),(R (R Z2989 u26 26) u50 50)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4138 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1052,(R (R Z5057 u20 20) u78 78),Z1052,Z1052⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6575 u40 40),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3163 127),(R Z7423 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z359,Z4362,Z359,Z359⟩,⟨Z1280,(R Z5239 u20 20),Z1280,Z1280⟩,⟨(R u113 Z2569 113),(R Z6868 u40 40),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,Z7631,Z3417,Z3417⟩⟩,⟨⟨Z576,Z4728,Z576,Z576⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5418 u26 26),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2829,(R (R Z7015 u6 6) u37 37),Z2829,Z2829⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4846,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,Z5843,Z2029,Z2029⟩,⟨Z3010,(R Z7152 u40 40),Z3010,Z3010⟩,Z3868⟩⟩,⟨⟨⟨Z173,(R Z4192 u20 20),Z173,Z173⟩,⟨(R u54 Z1080 54),(R (R Z5088 u26 26) u78 78),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2347,(R (R Z6717 u6 6) u88 88),Z2347,Z2347⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7498 u88 88),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4413 u26 26),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1335 u94 94),(R Z5305 u20 20),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2635 113),(R (R Z6903 u6 6) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,(R (R Z7717 u40 40) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z618,(R Z4755 u78 78),Z618,Z618⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5491,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u54 Z2872 54),(R Z7057 u94 94),(R u54 Z2872 54),(R u54 Z2872 54)⟩,Z3710⟩,⟨⟨Z904,(R Z4922 u20 20),Z904,Z904⟩,⟨Z2110,Z6019,Z2110,Z2110⟩,⟨(R u127 Z3051 127),(R Z7212 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,Z4953,Z960,Z960⟩,⟨Z2169,(R Z6143 u40 40),Z2169,Z2169⟩,⟨Z3106,(R Z7293 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z239 65),(R Z4258 u26 26),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1155,(R Z5200 u20 20),Z1155,Z1155⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6782 u94 94),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3270 63),(R (R (R Z7542 u37 37) u46 46) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4510,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1392 u95 95),(R Z5337 u26 26),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u100 Z2693 100),(R (R (R Z6951 u6 6) u37 37) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3555,(R (R Z7814 u37 37) u46 46),Z3555,Z3555⟩⟩,⟨⟨(R (R Z696 u6 6) u46 46),Z4793,(R (R Z696 u6 6) u46 46),(R (R Z696 u6 6) u46 46)⟩,⟨(R u100 Z1850 100),(R Z5529 u26 26),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2947 113),(R (R Z7091 u46 46) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,Z4984,Z1016,Z1016⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6407 u94 94),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3127 63),(R (R Z7373 u37 37) u46 46),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4314 u26 26),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1257 u26 26),(R Z5220 u20 20),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u113 Z2528 113),(R (R Z6831 u37 37) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z7597 u37 37),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z531 15),Z4692,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 Z1438 96),Z5400,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u54 (R u38 Z2769 38) 54),(R (R (R Z6985 u6 6) u40 40) u94 94),(R u54 (R u38 Z2769 38) 54),(R u54 (R u38 Z2769 38) 54)⟩,Z3598⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4820 u26 26),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1977,(R Z5581 u26 26),Z1977,Z1977⟩,⟨Z2994,Z7117,Z2994,Z2994⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4164 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,(R (R Z5066 u20 20) u78 78),Z1063,Z1063⟩,⟨(R Z2318 u46 46),(R (R Z6603 u37 37) u40 40),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3177,(R Z7441 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R (R Z377 u6 6) u40 40),(R Z4372 u26 26),(R (R Z377 u6 6) u40 40),(R (R Z377 u6 6) u40 40)⟩,⟨Z1286,(R Z5246 u20 20),Z1286,Z1286⟩,⟨Z2594,(R Z6886 u6 6),Z2594,Z2594⟩,⟨Z3434,(R (R Z7669 u40 40) u46 46),Z3434,Z3434⟩⟩,⟨⟨(R Z590 u44 44),(R Z4734 u20 20),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1508,(R Z5427 u26 26),Z1508,Z1508⟩,⟨(R u127 Z2841 127),(R (R Z7021 u6 6) u40 40),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4886,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z2073 100),Z5851,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3014,(R Z7159 u46 46),Z3014,Z3014⟩,Z3880⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4200 u20 20) u26 26),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u54 Z1089 54),(R Z5099 u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2386,(R (R Z6727 u6 6) u46 46),Z2386,Z2386⟩,⟨(R u63 Z3241 63),(R (R Z7504 u37 37) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4420 u26 26),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1340 u94 94),(R Z5310 u20 20),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2652,(R Z6914 u6 6),Z2652,Z2652⟩,⟨Z3496,(R Z7731 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z622 15),(R Z4764 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 (R u34 Z1730 34) 38),Z5505,(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨Z2902,Z7069,Z2902,Z2902⟩,Z3721⟩,⟨⟨Z908,(R Z4933 u20 20),Z908,Z908⟩,⟨Z2116,(R Z6043 u6 6),Z2116,Z2116⟩,⟨(R u127 Z3062 127),(R Z7227 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3988⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29610 ok29610)
