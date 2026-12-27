import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s39162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023615) (lf 630578719186059272) (lf 57349)) (node (lf 85837127663781805736280084) (lf 963859940656201752) (lf 108857020432452) (lf 85837127663781805736280084)) (node (lf 8657575993) (lf 9150593946049359642640) (lf 8657575993) (lf 8657575993)) (node (lf 7047274535) (lf 9298086856935755857978) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778631) (lf 3522845) (lf 945837291111481364) (lf 10268778631)) (node (lf 319523) (lf 864786796906020910) (lf 319523) (lf 319523)) (node (lf 15839494346) (lf 9298122867041077215256) (lf 15839494346) (lf 15839494346)) (node (lf 139104396091621) (lf 1117015867118256224) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892968591) (lf 3293515) (lf 115454224400420) (lf 13892968591)) (node (lf 25841409253391) (lf 1008919579315667022) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 9150666010240467468316) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250681444) (lf 1099000914557960212) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838675991) (lf 3375481) (lf 1062942977796112426) (lf 5838675991)) (node (lf 1515577) (lf 7600761199080276983824) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 7084369475098456277038) (lf 778331) (lf 778331)) (node (lf 9445854497302812360888) (lf 105015709040696) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335431) (lf 17249050873) (lf 74772159889416) (lf 1335431)) (node (lf 270363) (lf 819744752848519196) (lf 1044950569250865220) (lf 270363)) (node (lf 178127595151426) (lf 864783497632940056) (lf 178127595151426) (lf 178127595151426)) (node (lf 13282196226605860044900) (lf 9298086860234290741312) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885902347) (lf 3326247) (lf 1062930883168206868) (lf 2885902347)) (node (lf 127005338443943) (lf 837769597188259894) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813078204559) (lf 963862689703706652) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 9298276029010826690656) (lf 16175194343) (lf 16175194343))) (node (node (lf 720655664502898824) (lf 3359063) (lf 5906235428) (lf 720655664502898824)) (node (lf 167133284139054) (lf 138552693514364) (lf 167133284139054) (lf 167133284139054)) (node (lf 1549304248956297302) (lf 116560447733814) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980549861) (lf 122608834625572) (lf 16980549861) (lf 16980549861))) (node (node (lf 48930482233365) (lf 3408255) (lf 1044936275599523896) (lf 48930482233365)) (node (lf 136901614297257) (lf 1134999474738790416) (lf 136901614297257) (lf 136901614297257)) (node (lf 140752589668572) (lf 9150449847353957941294) (lf 140752589668572) (lf 140752589668572)) (node (lf 16846315707) (lf 111063492804668) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 891789696731217932) (lf 4630683653)) (node (lf 1269903) (lf 1116982328255512604) (lf 1044956066809086032) (lf 1269903)) (node (lf 15503909063) (lf 954863186761662488) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803241) (lf 9298167925027583557696) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1206973497100812292) (lf 3359031) (lf 93464394285092) (lf 1206973497100812292)) (node (lf 127555698237606) (lf 927848738104918074) (lf 127555698237606) (lf 127555698237606)) (node (lf 12470512453668770955282) (lf 9297942725255005323292) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7584194665) (lf 122604673859592) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161191059) (lf 3375457) (lf 1099005860212703268) (lf 14161191059)) (node (lf 133602945163411) (lf 1135026965952036954) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439131) (lf 963875884648546368) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577880247) (lf 127558314950692) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715631349897) (lf 819744752043212816) (lf 1062950674377605176) (lf 101715631349897)) (node (lf 67624059232307) (lf 8855256889685120040976) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 9298276001523035996206) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658288700) (lf 5906137151) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 76971183210508) (lf 13355786375)) (node (lf 6509830169) (lf 119858043052122) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519691862294538) (lf 8855301930079440338968) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 9150566958536455831630) (lf 16040943819) (lf 16040943819))) (node (node (lf 1286285) (lf 3440961) (lf 1044936275599491108) (lf 1286285)) (node (lf 102816082649227) (lf 963877535526600768) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785941) (lf 7896134290838605381660) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986896979) (lf 1004411577950584844) (lf 7986896979) (lf 7986896979))) (node (node (lf 117108257235091) (lf 3178861) (lf 8117477210822571278374) (lf 117108257235091)) (node (lf 31339772698647) (lf 6420151563962208682000) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853205) (lf 136353670299768) (lf 14832853205) (lf 14832853205)) (node (lf 70926621024313) (lf 1044957720237375526) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14698111123) (lf 1116999919636250640) (lf 945864778902454332) (lf 14698111123)) (node (lf 68723570860061) (lf 8043708236831480463376) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 1080980471016194102) (lf 7047258181) (lf 7047258181)) (node (lf 1056863) (lf 134155384815684) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 548869) (lf 9445859000902036996286) (lf 666607516205088776) (lf 548869)) (node (lf 86322065875085) (lf 1008895936929988632) (lf 111056043720772) (lf 86322065875085)) (node (lf 140750441922744) (lf 756690509505986584) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040927463) (lf 1135023666813173818) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268778629) (lf 3490079) (lf 765693305882492948) (lf 10268778629)) (node (lf 1400995) (lf 116559910821934) (lf 1400995) (lf 1400995)) (node (lf 129757137682572) (lf 8855446045267516456984) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980517101) (lf 1135043459767304312) (lf 16980517101) (lf 16980517101))) (node (node (lf 44531361898509) (lf 3490127) (lf 129749620391972) (lf 44531361898509)) (node (lf 131403384971431) (lf 1135020366734786638) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038389123694614) (lf 837765199477293102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1675407239156768868) (lf 122606955348004) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 12282175639) (lf 3506553) (lf 97861098766386) (lf 12282175639)) (node (lf 66524816023577) (lf 9297861653864642740240) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 9297978763947629002798) (lf 1827035) (lf 1827035)) (node (lf 1153058410180968632) (lf 1004413779926663224) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1335443) (lf 17249018097) (lf 74772696825864) (lf 1335443)) (node (lf 221207) (lf 878307490923020316) (lf 129749620555844) (lf 221207)) (node (lf 1459221259480481796) (lf 1008898685709058072) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361844068098150) (lf 1080980471687282752) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 10403029131) (lf 3457327) (lf 828753594659684388) (lf 10403029131)) (node (lf 100617059360903) (lf 927848737836482614) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998018190) (lf 1116985077034582044) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943791) (lf 12818571332) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170760) (lf 3539287) (lf 134148203872292) (lf 87970662170760)) (node (lf 11289668611578869858322) (lf 1008923975214694486) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398278219) (lf 1116992774421282870) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023543) (lf 6375997476) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 3539327) (lf 909828284765208632) (lf 48932092846089)) (node (lf 16711688377) (lf 7600842263873569800208) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668512) (lf 1080980470479323182) (lf 140752589668512) (lf 140752589668512)) (node (lf 9298289549712696230074) (lf 108864469516356) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 1044912086343516172) (lf 10000375941)) (node (lf 1564823) (lf 95668787241006) (lf 1099008059235991632) (lf 1564823)) (node (lf 15637995657) (lf 9150404799263056248856) (lf 15637995657) (lf 15637995657)) (node (lf 1925227) (lf 963886882314960974) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 3211577) (lf 828760191729549348) (lf 86321394720907)) (node (lf 127555698237576) (lf 981886984287633466) (lf 127555698237576) (lf 127555698237576)) (node (lf 133605361361107) (lf 954865386053386268) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991999184976) (lf 1004418174752014344) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161240211) (lf 3490145) (lf 8117369124431514189862) (lf 14161240211)) (node (lf 16443187379) (lf 1117015860944044099) (lf 16443187379) (lf 16443187379)) (node (lf 9224371956933029675162) (lf 1116998271979421760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9150697582724241866934) (lf 134153237332004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 828746454143238280) (lf 864780748316999696) (lf 9003002001051137835064) (lf 828746454143238280)) (node (lf 67623924949035) (lf 8264979093723850162192) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 9150422830154240180278) (lf 1990887) (lf 1990887)) (node (lf 139105067245805) (lf 120959097602116) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 1062926485121695756) (lf 13355901063)) (node (lf 10805813401) (lf 131952670539811) (lf 10805813401) (lf 10805813401)) (node (lf 13893197963) (lf 7896134288639582126104) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 9150666037728258162766) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301739535) (lf 3178821) (lf 108856349261860) (lf 5301739535)) (node (lf 15906201741) (lf 1008913531800387648) (lf 15906201741) (lf 15906201741)) (node (lf 120960574963860) (lf 981901277469032476) (lf 120960574963860) (lf 120960574963860)) (node (lf 7718199347) (lf 1004400583371014164) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537345173) (lf 3309933) (lf 801734196724121642) (lf 10537345173)) (node (lf 93696104730989123407855638) (lf 7600743184681767469072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 1117010366607327318) (lf 15101305045) (lf 15101305045)) (node (lf 113643749955258445950943288) (lf 105014769451050) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8043618171440365453450) (lf 878287699444989976) (lf 5906235452) (lf 8043618171440365453450)) (node (lf 1564735) (lf 963886878154211344) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 9150593966940080570422) (lf 7315693605) (lf 7315693605)) (node (lf 974911) (lf 122608834773062) (lf 974911) (lf 974911))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067553) (lf 74772159692808) (lf 77978150488493595035746308)) (node (lf 121506840682645) (lf 1080971123154092056) (lf 1098989367538040900) (lf 121506840682645)) (node (lf 1597507) (lf 954848893110288408) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 9298239979323086733370) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342651529) (lf 3227941) (lf 81368424349716) (lf 11342651529)) (node (lf 1315106069256880132) (lf 1008913530592428078) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 61028331806795) (lf 9298239960631389061144) (lf 61028331806795) (lf 61028331806795)) (node (lf 1941733) (lf 8855446079352376918102) (lf 1941733) (lf 1941733))) (node (node (lf 44531361882121) (lf 3244369) (lf 945864778902454308) (lf 44531361882121)) (node (lf 1071961176664260750) (lf 119860996104282) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999917328870719638) (lf 963865989043896366) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549875) (lf 105015708942372) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159239) (lf 3375485) (lf 1044932977064706098) (lf 12282159239)) (node (lf 12953526455) (lf 864783497096069136) (lf 12953526455) (lf 12953526455)) (node (lf 53332555800657) (lf 8855274920576303972398) (lf 53332555800657) (lf 53332555800657)) (node (lf 8389615707) (lf 101160975851576) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 872488965) (lf 17248952513) (lf 1098953083654275080) (lf 872488965)) (node (lf 778263) (lf 963859940924637212) (lf 1098999263142838340) (lf 778263)) (node (lf 56630151012359) (lf 6862972505321892069400) (lf 56630151012359) (lf 56630151012359)) (node (lf 16712016103) (lf 8265105220901695832128) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624270987) (lf 3309873) (lf 91265370996772) (lf 13624270987)) (node (lf 8486285992611741450374) (lf 1080971125167358006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434513) (lf 7084333436405832597532) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 105012487553032) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3293529) (lf 120952453791780) (lf 3422724115)) (node (lf 12550856883) (lf 1117010368419266646) (lf 12550856883) (lf 12550856883)) (node (lf 67626072694859) (lf 116560716169274) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986798647) (lf 5906096164) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054252200188107210760) (lf 878285499884830736) (lf 990893079265837112) (lf 84628054252200188107210760)) (node (lf 106115288604825) (lf 8264925050528321617936) (lf 106115288604825) (lf 106115288604825)) (node (lf 827459) (lf 8855401021365870575662) (lf 827459) (lf 827459)) (node (lf 68727732084797) (lf 122609103093828) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 828739302619283468) (lf 2617319431)) (node (lf 8191210140627507527822) (lf 107214867333178) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15570878600) (lf 8264979098121896673304) (lf 15570878600) (lf 15570878600)) (node (lf 7315742763) (lf 1117009269645836366) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155211) (lf 3391803) (lf 101159096746020) (lf 1155211)) (node (lf 10994736874783047434250) (lf 1080966176089964602) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953375891) (lf 7600923335263932383260) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507124990184) (lf 122604942032908) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 15944596496403) (lf 3309923) (lf 91264028999718) (lf 15944596496403)) (node (lf 16376070322) (lf 1117024659922944112) (lf 16376070322) (lf 16376070322)) (node (lf 68725987057755) (lf 981897979739455566) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440393785) (lf 1004403883113906214) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3959660571) (lf 116561319952400) (lf 5369266236) (lf 3959660571)) (node (lf 138001260044443) (lf 954868683783012368) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 8855301946572114755638) (lf 1925315) (lf 1925315)) (node (lf 139104664527069) (lf 127556167467076) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13745036271621) (lf 3326229) (lf 1098955282677628940) (lf 13745036271621)) (node (lf 10805780625) (lf 136350717116451) (lf 10805780625) (lf 10805780625)) (node (lf 120410416439435) (lf 963886878691082264) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441600868458) (lf 1008923978503028822) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731956875) (lf 3293509) (lf 5906071588) (lf 9731956875)) (node (lf 15839084684) (lf 1116999922857476160) (lf 15839084684) (lf 15839084684)) (node (lf 1761367) (lf 1135023664799907868) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 105013293121556) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 3482023) (lf 828755795830571050) (lf 10537312389)) (node (lf 101717107859607) (lf 8264825971336519286800) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1135026964140097626) (lf 15101304989) (lf 15101304989)) (node (lf 113643749955257345633878072) (lf 1004403883919212594) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51131384569883) (lf 878297595049787416) (lf 134148203872316) (lf 51131384569883)) (node (lf 516143) (lf 1117009265485086736) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 954868686601584698) (lf 15906709733) (lf 15906709733)) (node (lf 2105583) (lf 12818514000) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1335429) (lf 8658034753) (lf 828737102790721544) (lf 1335429)) (node (lf 990879889489084564) (lf 1135014318682636312) (lf 127550328799300) (lf 990879889489084564)) (node (lf 680003) (lf 9297861658262689251352) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 8043708263219759530048) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812045835) (lf 3162407) (lf 81369229721620) (lf 1812045835)) (node (lf 10847144907794593103878) (lf 1080971124630487086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100948774286038799349235726) (lf 837761900137103388) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584210991) (lf 9150593986731289870426) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436088337) (lf 3227987) (lf 945866977925742628) (lf 5436088337)) (node (lf 7583834159) (lf 131955623747696) (lf 7583834159) (lf 7583834159)) (node (lf 66526963769431) (lf 1135002774884286510) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980582645) (lf 12818350116) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 3506557) (lf 101160438956088) (lf 1253401)) (node (lf 106115288719529) (lf 981877087407915024) (lf 106115288719529) (lf 106115288719529)) (node (lf 106390194929471084095537184) (lf 7896071250339426730030) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980599019) (lf 1099000916973879352) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 8559955859918876213260) (lf 1409392645)) (node (lf 1319055) (lf 1008895937198424092) (lf 990900775847395398) (lf 1319055)) (node (lf 12027736550504384708614) (lf 8264925054926368129048) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 8855419045659984740416) (lf 16712016101) (lf 16712016101))) (node (node (lf 7453250302387237781643) (lf 3227955) (lf 828755793682972708) (lf 7453250302387237781643)) (node (lf 128105521160359) (lf 864793387331960867) (lf 128105521160359) (lf 128105521160359)) (node (lf 1513271052884099088) (lf 8043564128240474112028) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584211053) (lf 1004400582565707784) (lf 7584211053) (lf 7584211053))) (node (node (lf 82814444134824463330082835) (lf 3440987) (lf 1044956066809085988) (lf 82814444134824463330082835)) (node (lf 16308986035) (lf 1080983768276009050) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357895706) (lf 1116994973444538426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130791) (lf 120959097602084) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094462601) (lf 92368640958480) (lf 891813887195267128) (lf 101715094462601)) (node (lf 9150449853405433495704) (lf 6863008529720864587792) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 876579) (lf 9150593962542034059310) (lf 876579) (lf 876579)) (node (lf 68727329235005) (lf 14965932100) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4765048839) (lf 3244301) (lf 76971183144972) (lf 4765048839)) (node (lf 4362346525) (lf 14228455459) (lf 4362346525) (lf 4362346525)) (node (lf 50033081278475) (lf 7600923333064909127704) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040960235) (lf 9150548944137946316878) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187981) (lf 3277117) (lf 101160438923300) (lf 1187981)) (node (lf 15772016811) (lf 1135014320964337722) (lf 15772016811) (lf 15772016811)) (node (lf 8929188018558074372242) (lf 8855301932278463594524) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 76972189777932) (lf 1990771) (lf 1990771))) (node (node (lf 1243008891726479364) (lf 3228009) (lf 91265371242534) (lf 1243008891726479364)) (node (lf 16376070292) (lf 1135043456478969976) (lf 16376070292) (lf 16376070292)) (node (lf 123709890978005) (lf 1135020367070330958) (lf 123709890978005) (lf 123709890978005)) (node (lf 66528306077785) (lf 1004413778718703654) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 1008913528579162128) (lf 127550328700988) (lf 10537361547)) (node (lf 1126004372998013082) (lf 9150449830861283524624) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8929278100447367282850) (lf 9150512902146787754038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609606910172) (lf 129749620613188) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1188963496839159814) (lf 3375389) (lf 81367887282196) (lf 1188963496839159814)) (node (lf 15100813457) (lf 138549740724348) (lf 15100813457) (lf 15100813457)) (node (lf 15906611403) (lf 1135023664531472408) (lf 15906611403) (lf 15906611403)) (node (lf 16175177963) (lf 1080983771564343386) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222795) (lf 3293511) (lf 134148203708452) (lf 11745222795)) (node (lf 3154468903) (lf 116562058567758) (lf 3154468903) (lf 3154468903)) (node (lf 65426915254343) (lf 9150566931048665137180) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315699) (lf 105013293219860) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 3277173) (lf 93463857561642) (lf 1237015)) (node (lf 9076653869361651925158) (lf 756690508969115664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 1117024660258488432) (lf 16980353181) (lf 16980353181)) (node (lf 141303956283577) (lf 1004418177570586674) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569877) (lf 864780748853870616) (lf 1062970465587003452) (lf 51131384569877)) (node (lf 1564847) (lf 8855401004873196158992) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 8855301948771138011194) (lf 1892455) (lf 1892455)) (node (lf 2056431) (lf 1099000918718709842) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 90117) (lf 1958111) (lf 630578720528236552) (lf 90117)) (node (lf 85837127663781805736280076) (lf 963877532842246168) (lf 945864778902454340) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 9298167898639304491024) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927751) (lf 1008922877246570554) (lf 7449927751) (lf 7449927751))) (node (node (lf 11342520455) (lf 3359007) (lf 81369766330388) (lf 11342520455)) (node (lf 352291) (lf 864786790463569966) (lf 352291) (lf 352291)) (node (lf 14765605004) (lf 8265123213309972791320) (lf 14765605004) (lf 14765605004)) (node (lf 16175177957) (lf 1135030265627770976) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842263877932630150) (lf 3359055) (lf 5906137124) (lf 7600842263877932630150)) (node (lf 61026049810471) (lf 1080977171206242382) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003799) (lf 9298239962830412316700) (lf 65426781003799) (lf 65426781003799)) (node (lf 1675407239156768882) (lf 105014500835364) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 5838921751) (lf 3408249) (lf 8560280135584721895466) (lf 5838921751)) (node (lf 35737953558553) (lf 954848892573417488) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 954863188238057518) (lf 778327) (lf 778327)) (node (lf 1153058410315284664) (lf 101161445654584) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1597575) (lf 17249050865) (lf 1062924286098374664) (lf 1597575)) (node (lf 270359) (lf 878301993364799516) (lf 1098993765584617540) (lf 270359)) (node (lf 178125514752004) (lf 927833892416241688) (lf 178125514752004) (lf 178125514752004)) (node (lf 13282196226605860044900) (lf 963886881375436864) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033517067) (lf 3162411) (lf 1044916484390387732) (lf 5033517067)) (node (lf 100616656707719) (lf 878304194132918326) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071978770998051014) (lf 981877088213221404) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194319) (lf 9298276037806919712880) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 3408215) (lf 120952453726244) (lf 720655664502898824)) (node (lf 167133283991568) (lf 138552693776508) (lf 167133283991568) (lf 167133283991568)) (node (lf 1549304248486510616) (lf 981884785599922230) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16980549845) (lf 111063492804644) (lf 16980549845) (lf 16980549845))) (node (node (lf 31337759285257) (lf 3441023) (lf 1062950674377441336) (lf 31337759285257)) (node (lf 136901614297241) (lf 6715398548333900709904) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709958095008) (lf 9298023799943902789678) (lf 123709958095008) (lf 123709958095008)) (node (lf 16846250203) (lf 6375997500) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 76971182948364) (lf 4630814725)) (node (lf 1564827) (lf 1116999920441557020) (lf 1062970465587003472) (lf 1564827)) (node (lf 14430036103) (lf 7896026202248525037592) (lf 14430036103) (lf 14430036103)) (node (lf 16175145129) (lf 9150666030031676768320) (lf 16175145129) (lf 16175145129))) (node (node (lf 1206980094371930122) (lf 3424567) (lf 990885382684229668) (lf 1206980094371930122)) (node (lf 127554691580040) (lf 116560716128314) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410953392339) (lf 954863187030097948) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584194641) (lf 891817738707189768) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013723795) (lf 3408225) (lf 1099008059235991588) (lf 12013723795)) (node (lf 133603213598867) (lf 1080987066810892384) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 981890283158061120) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781975) (lf 129755190755364) (lf 16577781975) (lf 16577781975))) (node (node (lf 6789122479188201341064) (lf 878301992559493136) (lf 1044936275599753272) (lf 6789122479188201341064)) (node (lf 33539064422427) (lf 9150404794865009737744) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876163) (lf 7084387493895012302902) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672121417788) (lf 12818513988) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 945832893065232396) (lf 11208351879)) (node (lf 4362346513) (lf 119859855032410) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 9150449835259330035736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 8855446074954330406990) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3506497) (lf 1062950674377408548) (lf 1171471)) (node (lf 129205167055019) (lf 981890282822516800) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704470319253) (lf 8265069172313467502620) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896947) (lf 105013292859412) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537312403) (lf 3195245) (lf 91265371340838) (lf 10537312403)) (node (lf 65424767508519) (lf 6715299469142098378768) (lf 65424767508519) (lf 65424767508519)) (node (lf 139103053766869) (lf 138552693555324) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926620893241) (lf 1062972118746890278) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 12550627467) (lf 1134996725959720976) (lf 1098987168514752572) (lf 12550627467)) (node (lf 68723839311901) (lf 8265069165716397735952) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258149) (lf 1117009268035223606) (lf 7047258149) (lf 7047258149)) (node (lf 1007735) (lf 1004413780866187334) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 90119) (lf 2105473) (lf 828737101985251336) (lf 90119)) (node (lf 121506572230805) (lf 1008889885857701912) (lf 945866977925742660) (lf 121506572230805)) (node (lf 1153027620231119008) (lf 6420169582758764707864) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 9150566947541339553850) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342520453) (lf 3522847) (lf 8560054943508725055508) (lf 11342520453)) (node (lf 1466531) (lf 116561320198190) (lf 1466531) (lf 1466531)) (node (lf 15839494284) (lf 9150593950447406153752) (lf 15839494284) (lf 15839494284)) (node (lf 1974509) (lf 8265123247394833252438) (lf 1974509) (lf 1974509))) (node (node (lf 1140973577) (lf 3539279) (lf 134148203773988) (lf 1140973577)) (node (lf 131403384971407) (lf 1135020368882270286) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164807) (lf 864786797241565230) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 105015306240036) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429659287) (lf 3539321) (lf 97861904072754) (lf 14429659287)) (node (lf 1405158271937331224) (lf 783718703803252752) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827031) (lf 7084387489496965791790) (lf 1827031) (lf 1827031)) (node (lf 2056315) (lf 105015709139000) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 17249018081) (lf 990866690986770440) (lf 1597587)) (node (lf 221199) (lf 927831143905607708) (lf 134148203937860) (lf 221199)) (node (lf 1630279) (lf 1080956279747117080) (lf 1630279) (lf 1630279)) (node (lf 1621361844068098148) (lf 1117009268706312256) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 11476770955) (lf 3178801) (lf 91263491948580) (lf 11476770955)) (node (lf 127005875364007) (lf 116561320263734) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 1134999475544096796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 122608834625599) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662154376) (lf 3211609) (lf 115454627168292) (lf 87970662154376)) (node (lf 11289920815357227327522) (lf 1008923977362178134) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 67626206978131) (lf 1135007172930797622) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121147495) (lf 14965932068) (lf 8121147495) (lf 8121147495))) (node (node (lf 84626873552489231146975240) (lf 107215269134371) (lf 101160439021624) (lf 84626873552489231146975240)) (node (lf 12416524441) (lf 954858788178214928) (lf 12416524441) (lf 12416524441)) (node (lf 843877) (lf 1117009267498352686) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 122608834625604) (lf 2072701) (lf 2072701)))) (node (node (node (lf 81373256810629) (lf 3211529) (lf 1062926485121433612) (lf 81373256810629)) (node (lf 1826967) (lf 107214062026798) (lf 1062977062656868440) (lf 1826967)) (node (lf 1900742) (lf 7084387477402337886232) (lf 1900742) (lf 1900742)) (node (lf 7449976939) (lf 981901280824475726) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940491) (lf 3277113) (lf 97861903990820) (lf 9731940491)) (node (lf 1400875) (lf 981891933633462330) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 8264979100320919928860) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107241) (lf 105012487979016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 3514795) (lf 828753594928267302) (lf 14161436819)) (node (lf 16443138197) (lf 1117015865977405536) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029609626) (lf 1135012670488936512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2039929) (lf 134148203995172) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635278472) (lf 878307490117713936) (lf 8707908139066776682552) (lf 828750302635278472)) (node (lf 94905178124558541550665754) (lf 8855274904083629555728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 7600923349557583544374) (lf 1892547) (lf 1892547)) (node (lf 139105067245789) (lf 120952655151172) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13356032135) (lf 3195157) (lf 76971720179724) (lf 13356032135)) (node (lf 10805813393) (lf 131952670957680) (lf 10805813393) (lf 10805813393)) (node (lf 15772377291) (lf 8265069170114444247064) (lf 15772377291) (lf 15772377291)) (node (lf 1941613) (lf 9298239990318203011150) (lf 1941613) (lf 1941613))) (node (node (lf 5301723147) (lf 3195205) (lf 111055640952868) (lf 5301723147)) (node (lf 1392780) (lf 1080969474624847936) (lf 1392780) (lf 1392780)) (node (lf 134154714497172) (lf 1008922875233304604) (lf 134154714497172) (lf 134154714497172)) (node (lf 16577896691) (lf 860288693830090772) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876933) (lf 3342701) (lf 8117369126630537445418) (lf 10268876933)) (node (lf 93696104730989123407757334) (lf 954846693550129168) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218709) (lf 1135024765116842070) (lf 139103322218709) (lf 139103322218709)) (node (lf 113643749955258445950812216) (lf 105014769516586) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1286173) (lf 92369916723224) (lf 120952453726268) (lf 1286173)) (node (lf 532543) (lf 981901276663726096) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 9150666024534118629430) (lf 7852564549) (lf 7852564549)) (node (lf 115457138689183988937637950) (lf 1062972120894373958) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1106053) (lf 8658067521) (lf 74772696563720) (lf 1106053)) (node (lf 121506840682637) (lf 1116976278524944408) (lf 115454224498756) (lf 121506840682637)) (node (lf 565315) (lf 7895909108658213191704) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 9298276008120105762874) (lf 16040911015) (lf 16040911015))) (node (node (lf 6198790635083801870468) (lf 3260709) (lf 891794094777925652) (lf 6198790635083801870468)) (node (lf 1315106069256880132) (lf 1080959575597105187) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535523139599) (lf 9298275989428408090648) (lf 44535523139599) (lf 44535523139599)) (node (lf 2072813) (lf 9150593984532266614870) (lf 2072813) (lf 2072813))) (node (node (lf 5435957261) (lf 3293521) (lf 108857557303332) (lf 5435957261)) (node (lf 1071961176664227982) (lf 123159530725472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 1008901985317683246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443662549) (lf 122607894986788) (lf 16443662549) (lf 16443662549))) (node (node (lf 14429642887) (lf 3391869) (lf 990889780731052082) (lf 14429642887)) (node (lf 12416639145) (lf 927833891879370768) (lf 12416639145) (lf 12416639145)) (node (lf 70925010280529) (lf 9150422825756193669166) (lf 70925010280529) (lf 70925010280529)) (node (lf 8389615675) (lf 105015709204536) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 17248821441) (lf 74772696924168) (lf 1409359877)) (node (lf 86441664369572614215221262) (lf 963877533110681628) (lf 1062977062656868420) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 7084333434206809341976) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835915945) (lf 8855401031261475225664) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3326257) (lf 990883183660941348) (lf 11476885643)) (node (lf 8486322021408760414342) (lf 1116999922186387510) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192721) (lf 7600842270470639566876) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 122604673597448) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3342681) (lf 127550328864804) (lf 5570207763)) (node (lf 12282388627) (lf 1135024766928781398) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 981886984623177786) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986667575) (lf 12818513956) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107194376) (lf 734172510832263184) (lf 1044936275599589432) (lf 84628054252200188107194376)) (node (lf 136902151184553) (lf 8855220860888101011472) (lf 136902151184553) (lf 136902151184553)) (node (lf 876647) (lf 9150548926545760272430) (lf 876647) (lf 876647)) (node (lf 68727732019261) (lf 5369266239) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4764803079) (lf 3522827) (lf 828739303156154380) (lf 4764803079)) (node (lf 1318945) (lf 105564391891008) (lf 1318945) (lf 1318945)) (node (lf 1900680) (lf 8855274908481676066840) (lf 1900680) (lf 1900680)) (node (lf 7449960523) (lf 8043744299713359953998) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731940485) (lf 3440955) (lf 101159633616932) (lf 9731940485)) (node (lf 10994736881380117200906) (lf 1116994973108994106) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 954868684588318748) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541484) (lf 1004393985764278284) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 15944596496389) (lf 3342691) (lf 91264834306086) (lf 15944596496389)) (node (lf 134152768077972) (lf 1117024662070427760) (lf 134152768077972) (lf 134152768077972)) (node (lf 53332555816989) (lf 1008919577503727694) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440295513) (lf 105014501081126) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6107144219) (lf 963877532305375248) (lf 115454224400444) (lf 6107144219)) (node (lf 855786745484361882) (lf 7896071233846752313360) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925283) (lf 9298023804341949300790) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345131228) (lf 127550328922180) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9739988966106397196292) (lf 3375385) (lf 1044912086343942156) (lf 9739988966106397196292)) (node (lf 12953329817) (lf 136350717468792) (lf 12953329817) (lf 12953329817)) (node (lf 129206509461643) (lf 1008922874964869144) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639378441399517284) (lf 1080981572541087830) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731956871) (lf 3342661) (lf 120952453562404) (lf 9731956871)) (node (lf 15839084684) (lf 1135012670153392192) (lf 15839084684) (lf 15839084684)) (node (lf 48934106587207) (lf 8265105201110486532124) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 122605479165972) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295474325) (lf 3178869) (lf 8117396148228301717546) (lf 14295474325)) (node (lf 135802102669479) (lf 8855121781696298680336) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 1080987067146436704) (lf 139103322218653) (lf 139103322218653)) (node (lf 136905775554793) (lf 105015306387506) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 33537319477269) (lf 878301993096364056) (lf 127550328864828) (lf 33537319477269)) (node (lf 1581247) (lf 1135023663994601488) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 7896071256936496496698) (lf 16443580645) (lf 16443580645)) (node (lf 2105567) (lf 134155384815696) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1597573) (lf 8657969249) (lf 828737104132898824) (lf 1597573)) (node (lf 990879889489084556) (lf 92369916755996) (lf 129749620490308) (lf 990879889489084556)) (node (lf 1630403) (lf 783718704340123672) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 8265069192104676802624) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3211559) (lf 945837291111743508) (lf 2885787659)) (node (lf 10847144912192639614982) (lf 1116988376039227438) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100949364644900102929465358) (lf 864783497901375516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927727) (lf 9298276025712291807322) (lf 7449927727) (lf 7449927727))) (node (node (lf 82209907356971112272592904) (lf 3277139) (lf 111056580591652) (lf 82209907356971112272592904)) (node (lf 7583686673) (lf 131955623329859) (lf 7583686673) (lf 7583686673)) (node (lf 53332287348761) (lf 837769597523804214) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905641205973) (lf 6375899172) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13745439023113) (lf 3539325) (lf 945857082320977976) (lf 13745439023113)) (node (lf 106115288719513) (lf 1008898685172187152) (lf 106115288719513) (lf 106115288719513)) (node (lf 106390194929471084095471648) (lf 8043645202929371578414) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16980599003) (lf 12818350140) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 828739301008506892) (lf 2483134469)) (node (lf 1564833) (lf 1008913529384468508) (lf 120952453791824) (lf 1564833)) (node (lf 14430101703) (lf 8855220865286147522584) (lf 14430101703) (lf 14430101703)) (node (lf 136904835899561) (lf 9298140903429819285568) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3277107) (lf 93462515236900) (lf 1155085)) (node (lf 128104447402121) (lf 864793393975787578) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271053890756624) (lf 8264925057125391384604) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584211049) (lf 860288693024784392) (lf 7584211049) (lf 7584211049))) (node (node (lf 10134659219) (lf 3490139) (lf 1062970465587003428) (lf 10134659219)) (node (lf 16308920467) (lf 1080983770423492698) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825607806998102042) (lf 1135009371954053178) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130775) (lf 122610311200804) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520954912905) (lf 107213659176976) (lf 101160975990840) (lf 88520954912905)) (node (lf 1531963) (lf 7084369458605781860368) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 9298167915131978907694) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68726792364093) (lf 115454224400447) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9597689991) (lf 3260685) (lf 945832893065166860) (lf 9597689991)) (node (lf 6509830173) (lf 14228455491) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519692063694914) (lf 954868684319883288) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 9298122896727891165262) (lf 16846266603) (lf 16846266603))) (node (node (lf 10537246853) (lf 3350935) (lf 945857082320945188) (lf 10537246853)) (node (lf 12550758539) (lf 927848738507571264) (lf 12550758539) (lf 12550758539)) (node (lf 8929206032956583854226) (lf 9150449837458353291292) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986913395) (lf 105012756250636) (lf 7986913395) (lf 7986913395))) (node (node (lf 1243008891927830532) (lf 3260777) (lf 1044926379994939430) (lf 1243008891927830532)) (node (lf 1499191) (lf 1135043458626453624) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 117661972627542) (lf 15101305051) (lf 15101305051)) (node (lf 66528306077753) (lf 122606687223846) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 1080953530431176720) (lf 129749620391996) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 9298023783451228373008) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 963886880704348214) (lf 1876069) (lf 1876069)) (node (lf 1139548161054703836) (lf 129757338239044) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1188963496839159812) (lf 3391773) (lf 81368424153108) (lf 1188963496839159812)) (node (lf 15101075617) (lf 819750800632234030) (lf 15101075617) (lf 15101075617)) (node (lf 14832722061) (lf 8265105198911463276568) (lf 14832722061) (lf 14832722061)) (node (lf 16175177963) (lf 1117012568583372890) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706443) (lf 3342663) (lf 108856349327396) (lf 13892706443)) (node (lf 3154468879) (lf 963883580894396494) (lf 3154468879) (lf 3154468879)) (node (lf 48934106488855) (lf 8855446047466539712540) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 122605479264276) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910035) (lf 3309941) (lf 93463857627178) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 6420169578360718196752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9298167940976811344028) (lf 1135039058768003184) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 136905641238713) (lf 122607492595762) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384569869) (lf 878307490654584856) (lf 1062977062656868412) (lf 51131384569869)) (node (lf 1581121) (lf 9150548910053085855760) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 9150449853951027707962) (lf 7449944167) (lf 7449944167)) (node (lf 2056415) (lf 134155384815704) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 155653) (lf 1958079) (lf 8117197971152999383048) (lf 155653)) (node (lf 85837127663780156267462668) (lf 981891931351760920) (lf 108857557303364) (lf 85837127663780156267462668)) (node (lf 141300197695649) (lf 9150666003643397701648) (lf 141300197695649) (lf 141300197695649)) (node (lf 7986798663) (lf 1080980471284629562) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907717) (lf 3408159) (lf 1044916484390027284) (lf 9731907717)) (node (lf 417827) (lf 878307492130979886) (lf 417827) (lf 417827)) (node (lf 15839346828) (lf 8855419023669752184856) (lf 15839346828) (lf 15839346828)) (node (lf 16175177957) (lf 1117024663211278448) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 3408207) (lf 120952453627940) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 1080977173353726030) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215151126) (lf 9298275991627431346204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1675405039932162148) (lf 122606686879780) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10268893331) (lf 3424633) (lf 828760191998033970) (lf 10268893331)) (node (lf 66524816023607) (lf 8264843985735028801552) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 8264961095818015064110) (lf 778319) (lf 778319)) (node (lf 1121531563521933496) (lf 122607895085112) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1204363) (lf 17249050849) (lf 909801896486141960) (lf 1204363)) (node (lf 270351) (lf 837759151358033948) (lf 120952453791812) (lf 270351)) (node (lf 1459221259480481796) (lf 116559508078616) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621357445551800420) (lf 981901279884951616) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 80396297311661228071944203) (lf 3244331) (lf 1062930883168305172) (lf 80396297311661228071944203)) (node (lf 127005875314855) (lf 864791194952532022) (lf 127005875314855) (lf 127005875314855)) (node (lf 999912930287337614) (lf 1008898685977493532) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194287) (lf 105015709261880) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724123619464) (lf 3424599) (lf 127550328799268) (lf 79724123619464)) (node (lf 167133284139024) (lf 981902377450422358) (lf 167133284139024) (lf 167133284139024)) (node (lf 1549304248956297240) (lf 1008906383364194358) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16443547861) (lf 122609103093796) (lf 16443547861) (lf 16443547861))) (node (node (lf 48929945329673) (lf 3473791) (lf 1098979471933276216) (lf 48929945329673)) (node (lf 12953526441) (lf 6862972500923845558288) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564941984) (lf 8855364992568851546158) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16846250171) (lf 122609640030268) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 945832893064970252) (lf 9463472261)) (node (lf 1826971) (lf 1134996726765027356) (lf 1098999263142838352) (lf 1826971)) (node (lf 127008023109831) (lf 8264961083723387158552) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016041) (lf 9298239982621621616704) (lf 16712016041) (lf 16712016041))) (node (node (lf 1206980094170578948) (lf 3506487) (lf 1044928579017981988) (lf 1206980094170578948)) (node (lf 1044936279962468488) (lf 116561320296506) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092925651) (lf 8855256896282189807644) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584161873) (lf 1004411577682149384) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161207443) (lf 3440993) (lf 8117333095634495160358) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 1080987068958376032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 1008911880922333248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781943) (lf 129749620613156) (lf 16577781943) (lf 16577781943))) (node (node (lf 720660063086346376) (lf 837759150552727568) (lf 1062950674377670712) (lf 720660063086346376)) (node (lf 67624059232299) (lf 7084387473004291375120) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876131) (lf 954865387798216758) (lf 1876131) (lf 1876131)) (node (lf 114852565098911132447113276) (lf 6376063044) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355835527) (lf 3522833) (lf 76971720081420) (lf 13355835527)) (node (lf 6509830161) (lf 123156577935456) (lf 6509830161) (lf 6509830161)) (node (lf 14698537163) (lf 9298023787849274884120) (lf 14698537163) (lf 14698537163)) (node (lf 16846250155) (lf 9150593980134220103758) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3522881) (lf 1098979471933243428) (lf 1140973575)) (node (lf 129204361715851) (lf 981891934036115520) (lf 129204361715851) (lf 129204361715851)) (node (lf 134705007206549) (lf 8855364982673246896156) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255332435) (lf 122605478903828) (lf 8255332435) (lf 8255332435))) (node (node (lf 14295408787) (lf 3244397) (lf 1062940778773020710) (lf 14295408787)) (node (lf 30239992635415) (lf 6862873421732043227152) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353243) (lf 1008923975550238806) (lf 16980353243) (lf 16980353243)) (node (lf 66527500640313) (lf 1099000915765919782) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111115) (lf 1135014318145765392) (lf 945866977925742652) (lf 14698111115)) (node (lf 1423205656265465914) (lf 9150512881256066826256) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852630117) (lf 1135023666544738358) (lf 7852630117) (lf 7852630117)) (node (lf 1007711) (lf 122608834707526) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 155655) (lf 8658067577) (lf 74770817515528) (lf 155655)) (node (lf 121506572230797) (lf 1008913529116033048) (lf 111056580591684) (lf 121506572230797)) (node (lf 140750441922720) (lf 6862891440528599253016) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638257863) (lf 9298167921729048674362) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268844169) (lf 3178789) (lf 828743699860488212) (lf 10268844169)) (node (lf 160531180961796) (lf 963877534318641198) (lf 160531180961796) (lf 160531180961796)) (node (lf 1695823) (lf 9298167903037351002136) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 8855419057754612645974) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 3178833) (lf 909835981346619428) (lf 5435957263)) (node (lf 855780147877691534) (lf 117661972848726) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211661586583) (lf 927837192024866862) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320661) (lf 122607492284452) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 3187075) (lf 97861904138290) (lf 12282159251)) (node (lf 11511308769138242404376) (lf 819747500822282256) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1827023) (lf 954865387261345838) (lf 1827023) (lf 1827023)) (node (lf 8389615731) (lf 122607895183416) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 7158066364012550996100) (lf 17249018049) (lf 1044909887320522760) (lf 7158066364012550996100)) (node (lf 778267) (lf 927848736091652124) (lf 1044956066809086020) (lf 778267)) (node (lf 56630687948871) (lf 1116985076766146584) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 1135023667215827008) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3211569) (lf 91264028819492) (lf 13624254603)) (node (lf 6715398561535624495238) (lf 1008913531129298998) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192783) (lf 6715398554930970476572) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 860268901815189512) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3227993) (lf 1044950569250865188) (lf 1204243)) (node (lf 11289920813158002606098) (lf 1080981569252753494) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626206978123) (lf 864793394311331898) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147479) (lf 115461539381284) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252200188107210772) (lf 123158389325859) (lf 945857082321043512) (lf 84628054252200188107210772)) (node (lf 16711622825) (lf 7895990169053459496976) (lf 16711622825) (lf 16711622825)) (node (lf 876645) (lf 1135023666007867438) (lf 876645) (lf 876645)) (node (lf 68727732084845) (lf 111063492804676) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1105927) (lf 3260681) (lf 801717704855011340) (lf 1105927)) (node (lf 1564815) (lf 107214598897718) (lf 9003074085033454960744) (lf 1564815)) (node (lf 1622152) (lf 954865385784950808) (lf 1622152) (lf 1622152)) (node (lf 8255283307) (lf 1008922878588747854) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731940491) (lf 3326265) (lf 97862440861732) (lf 9731940491)) (node (lf 10994520702000933650442) (lf 1008908582051905594) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133604958691475) (lf 8855274910680699322396) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837160) (lf 1099000913752653832) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 828753595465138214) (lf 7748434236364146507923)) (node (lf 16443187349) (lf 1135030262339436640) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956382669815962) (lf 116562058346574) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528440393833) (lf 134155384815652) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 828750302635262088) (lf 927831143100301328) (lf 108856349327420) (lf 828750302635262088)) (node (lf 94905178124558541550600218) (lf 9297996761853464100880) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 954868686333149238) (lf 1892515) (lf 1892515)) (node (lf 141304224719085) (lf 122610311200836) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 990868890010124300) (lf 7305658333200028598407)) (node (lf 12953329821) (lf 131952670539843) (lf 12953329821) (lf 12953329821)) (node (lf 14698504331) (lf 8855364980474223640600) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 9298276019115222040654) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723143) (lf 3227973) (lf 5369200676) (lf 5301723143)) (node (lf 1933482) (lf 1080971125838446656) (lf 1933482) (lf 1933482)) (node (lf 1098999269653364884) (lf 1080980469271363612) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846332147) (lf 1004403881905946644) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235077) (lf 3285391) (lf 828755793951522858) (lf 117108257235077)) (node (lf 101717107957927) (lf 7895891089861657165840) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890928797) (lf 1008926174573494362) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643491687329514818043960) (lf 122606955561002) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537051025429) (lf 107213659242520) (lf 127550328799292) (lf 33537051025429)) (node (lf 516155) (lf 1008922874427998224) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 9298239977124063477814) (lf 7852564517) (lf 7852564517)) (node (lf 2105595) (lf 1099000917913403462) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1138821) (lf 8658034801) (lf 801715505026449416) (lf 1138821)) (node (lf 121506572181645) (lf 1116999920173121560) (lf 5906235460) (lf 121506572181645)) (node (lf 581699) (lf 8264843990133075312664) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 954876383585747008) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3309861) (lf 945837291111677972) (lf 1138699)) (node (lf 1368103) (lf 1080959579020197934) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 783718704608559132) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 9150666042126304673878) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 3342673) (lf 1098987168514752548) (lf 2214731785)) (node (lf 8781505959233624260750) (lf 123159530987616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553853078) (lf 1080959579355742254) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028069) (lf 12818284580) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429905047) (lf 3416479) (lf 101159633649720) (lf 14429905047)) (node (lf 12416639129) (lf 116559508013072) (lf 12416639129) (lf 12416639129)) (node (lf 106390194929471084095537232) (lf 7600923345159537033262) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8255135803) (lf 122607895248952) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483101701) (lf 9482761497348356702400) (lf 990866690986868744) (lf 2483101701)) (node (lf 1319067) (lf 981874339434151964) (lf 1099005860212703300) (lf 1319067)) (node (lf 12027664488512300269574) (lf 954858788715085848) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257833) (lf 9150548936441364922432) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624369291) (lf 3162419) (lf 1044926379994693668) (lf 13624369291)) (node (lf 8486322024707295297670) (lf 1135007172595253302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271053890756686) (lf 954858788983521308) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946281) (lf 1004393985495842824) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570256915) (lf 3359067) (lf 129749620555812) (lf 5570256915)) (node (lf 16308953267) (lf 1008926174237950042) (lf 16308953267) (lf 16308953267)) (node (lf 104575551798932480008470554) (lf 1008908582387449914) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 113038991888536552793096246) (lf 6376063012) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 84122774184073) (lf 878287698908119056) (lf 1062950674377506872) (lf 84122774184073)) (node (lf 136902151184537) (lf 9150368766067990708240) (lf 136902151184537) (lf 136902151184537)) (node (lf 942183) (lf 8855419035764380090414) (lf 942183) (lf 942183)) (node (lf 68727329366109) (lf 12818448452) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 8117396131735627300876) (lf 2617368583)) (node (lf 2214830105) (lf 107215269986368) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 9150422813661565763608) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 8265105228598277226574) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537279629) (lf 3506491) (lf 891813885987192868) (lf 10537279629)) (node (lf 12550791339) (lf 1116999922454822970) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056162730178) (lf 8043645193033766928412) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753663541480) (lf 1004403881369075724) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1243008891927830546) (lf 3178857) (lf 1062940778772791334) (lf 1243008891927830546)) (node (lf 134152768077972) (lf 1135039058432458864) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725718605853) (lf 1080977171541786702) (lf 68725718605853) (lf 68725718605853)) (node (lf 66528440295481) (lf 122606687125542) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107389979) (lf 981891930814890000) (lf 5906137148) (lf 6107389979)) (node (lf 1126004372998078634) (lf 8265006115321614434320) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990851) (lf 8265069186607118663734) (lf 1990851) (lf 1990851)) (node (lf 1153060609606975724) (lf 127558314950724) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1188959098322862084) (lf 3424537) (lf 8560280119092047478796) (lf 1188959098322862084)) (node (lf 15100813465) (lf 136350717116483) (lf 15100813465) (lf 15100813465)) (node (lf 129207314768011) (lf 1080980469002928152) (lf 129207314768011) (lf 129207314768011)) (node (lf 1639378441600868452) (lf 1117010369560117334) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11745239183) (lf 3162439) (lf 127550328635428) (lf 11745239183)) (node (lf 1933452) (lf 1135014321366990912) (lf 1933452) (lf 1933452)) (node (lf 65426915254355) (lf 8855401011470265925660) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880243) (lf 891817739512496148) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 3195253) (lf 93463052255274) (lf 14295408773)) (node (lf 135801968418983) (lf 9150269686876188377104) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353237) (lf 1117015864165466208) (lf 16980353237) (lf 16980353237)) (node (lf 136905775456441) (lf 122607492431922) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537050976269) (lf 837759151089598488) (lf 134148203937852) (lf 33537050976269)) (node (lf 1564859) (lf 8043744265628499492880) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 8043645209526441345082) (lf 16443613413) (lf 16443613413)) (node (lf 2105535) (lf 1098993765584617535) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138823) (lf 8657969217) (lf 8707691939896383438856) (lf 1138823)) (node (lf 990878240020267148) (lf 107213659275292) (lf 134148203872324) (lf 990878240020267148)) (node (lf 1663171) (lf 819747501359153176) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 8855365002464456196160) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3260711) (lf 81369766592532) (lf 5033271307)) (node (lf 100617059377319) (lf 1116999921649516590) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 927833892684677148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449731119) (lf 9150666047623862812768) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724190736521) (lf 3293523) (lf 1044946171204288548) (lf 79724190736521)) (node (lf 7583834129) (lf 131955624009840) (lf 7583834129) (lf 7583834129)) (node (lf 66526426882073) (lf 864791195288076342) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114405) (lf 14965833764) (lf 16712114405) (lf 16712114405))) (node (node (lf 31337759301653) (lf 3359103) (lf 101160975827000) (lf 31337759301653)) (node (lf 136902151184567) (lf 1080956279210246160) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471083827036192) (lf 8265006131814288850990) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 16980598971) (lf 14965833788) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 76969840771084) (lf 4630618117)) (node (lf 1826977) (lf 1080953531236483100) (lf 127550328864848) (lf 1826977)) (node (lf 15503843527) (lf 9150368770466037219352) (lf 15503843527) (lf 15503843527)) (node (lf 15638241449) (lf 8855446067257749012544) (lf 15638241449) (lf 15638241449))) (node (node (lf 15944059559947) (lf 3309875) (lf 93463052107812) (lf 15944059559947)) (node (lf 128105521160329) (lf 864793387533336634) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 8855220867485170778140) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 1004403881100640264) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403094675) (lf 3539291) (lf 1098999263142838308) (lf 10403094675)) (node (lf 102816619585683) (lf 1117012567442522202) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 927847087629516864) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130743) (lf 127556167467044) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715631349909) (lf 783715955024183312) (lf 990893079265935416) (lf 101715631349909)) (node (lf 33539064487979) (lf 954863186224791568) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 9150666020136072118318) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672658419804) (lf 115461539381316) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10134560903) (lf 3293453) (lf 76971720015884) (lf 10134560903)) (node (lf 2214797329) (lf 14228676776) (lf 2214797329) (lf 2214797329)) (node (lf 12175256455500754599946) (lf 7896071238244798824472) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726091) (lf 8265123242996786741326) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537246853) (lf 3375425) (lf 101160975794212) (lf 10537246853)) (node (lf 15772115115) (lf 116561118781504) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056095482002) (lf 9298023790048298139676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 76972189843468) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321931657363) (lf 3309929) (lf 1062940778772856870) (lf 86321931657363)) (node (lf 31339772796967) (lf 5756068777307456864272) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 123159530766432) (lf 139103322218715) (lf 139103322218715)) (node (lf 66528305946681) (lf 1004418176765280294) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 1080971122617221136) (lf 134148203774012) (lf 14698127515)) (node (lf 35738222026781) (lf 954876380364521488) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 981901279213862966) (lf 7315726437) (lf 7315726437)) (node (lf 1153060609204256988) (lf 134153237332036) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 9731907719) (lf 3440925) (lf 891794094777729044) (lf 9731907719)) (node (lf 8265006124671490523280) (lf 837765199141748782) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15906463885) (lf 8855401009271242670104) (lf 15906463885) (lf 15906463885)) (node (lf 16980484331) (lf 1135026967092887642) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222791) (lf 3162443) (lf 111055641018404) (lf 11745222791)) (node (lf 3154436111) (lf 963883583041880142) (lf 3154436111) (lf 3154436111)) (node (lf 65426915254295) (lf 9150593952646429409308) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 1004418175557320724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910023) (lf 3252619) (lf 93464394498090) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 6862891436130552741904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1135043456814514296) (lf 1826911) (lf 1826911)) (node (lf 141303956185273) (lf 1099000916571226162) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85835946946058649289785356) (lf 927848735823216664) (lf 1099005860212703292) (lf 85835946946058649289785356)) (node (lf 4362575929) (lf 8855419019271705673744) (lf 4362575929) (lf 4362575929)) (node (lf 7986815079) (lf 9298023806540972556346) (lf 7986815079) (lf 7986815079)) (node (lf 2023663) (lf 1062977062656868447) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 286725) (lf 1827007) (lf 666607514057605128) (lf 286725)) (node (lf 85837127663781805736230924) (lf 1008889885857439768) (lf 1098987168514752580) (lf 85837127663781805736230924)) (node (lf 106115624272032) (lf 9298239956233342550032) (lf 106115624272032) (lf 106115624272032)) (node (lf 6912794663) (lf 1117009268303659066) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001325701) (lf 3440927) (lf 747678906567671828) (lf 92919001325701)) (node (lf 1368227) (lf 927848737299611694) (lf 1368227) (lf 1368227)) (node (lf 129757137682572) (lf 9150566928849641881624) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980517101) (lf 1135039061720793200) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 3457359) (lf 127550328700964) (lf 1140973581)) (node (lf 96218744414351) (lf 1117005970372755534) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215052822) (lf 819750800967778350) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1675407238955417700) (lf 105014769303588) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10268893319) (lf 3449251) (lf 828760192534904882) (lf 10268893319)) (node (lf 66524279136281) (lf 8855139796094808195088) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 8855256906177794457646) (lf 1843423) (lf 1843423)) (node (lf 1153058410315186360) (lf 1004411580903374904) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597579) (lf 17249050817) (lf 74772159954952) (lf 1597579)) (node (lf 778273) (lf 864780749122306076) (lf 127550328864836) (lf 778273)) (node (lf 1459221259480481796) (lf 963862689435271192) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361843598311524) (lf 1008922877649223744) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 9597722763) (lf 3309867) (lf 8707908119275567382548) (lf 9597722763)) (node (lf 127004935774343) (lf 878307492667850806) (lf 127004935774343) (lf 127004935774343)) (node (lf 1071978770998050958) (lf 1080956280015552540) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 14965833791) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662170764) (lf 3490135) (lf 129749620490276) (lf 87970662170764)) (node (lf 1466419) (lf 981902379597906006) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1080963977402253366) (lf 1794139) (lf 1794139)) (node (lf 9298276040563618513108) (lf 12818448420) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 48932092846101) (lf 3506559) (lf 891813885987291192) (lf 48932092846101)) (node (lf 12953526425) (lf 7084333429808762830864) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564941984) (lf 1008922876441264174) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16846119099) (lf 129755190755388) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 76971719819276) (lf 10000343173)) (node (lf 1237135) (lf 1135014318951071772) (lf 1099005860212703312) (lf 1237135)) (node (lf 8486466157489704943750) (lf 8855256894083166552088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063144) (lf 9298276011418640646208) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1206980094371930116) (lf 3522871) (lf 1062942977795899428) (lf 1206980094371930116)) (node (lf 1044936279962468488) (lf 963877535123947578) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211795902611) (lf 7084387479601361141788) (lf 118211795902611) (lf 118211795902611)) (node (lf 8657969233) (lf 105012487913480) (lf 8657969233) (lf 8657969233))) (node (node (lf 12013756563) (lf 3473761) (lf 801731997163995174) (lf 12013756563)) (node (lf 12416606357) (lf 1117015863829921888) (lf 12416606357) (lf 12416606357)) (node (lf 8191345281055680184474) (lf 1080969474960392256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577650871) (lf 129757338239012) (lf 16577650871) (lf 16577650871))) (node (node (lf 828750302635278484) (lf 878304191582781456) (lf 8560280143281303289912) (lf 828750302635278484)) (node (lf 32439015923739) (lf 954865385248079888) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 8855274924974350483510) (lf 1925351) (lf 1925351)) (node (lf 114852675792886373586534460) (lf 14965997636) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208417415) (lf 3391763) (lf 1044912086343778316) (lf 11208417415)) (node (lf 6510092321) (lf 123158389915744) (lf 6510092321) (lf 6510092321)) (node (lf 15772278987) (lf 954876380901392408) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 9298167932724164952142) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3547567) (lf 4563894308) (lf 3154255887)) (node (lf 8633913991695749628042) (lf 1008911880586788928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134155184283858) (lf 9150512887853136592924) (lf 134155184283858) (lf 134155184283858)) (node (lf 8255332403) (lf 1004393986301149204) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321931657349) (lf 3260781) (lf 801734196187250730) (lf 86321931657349)) (node (lf 65424633258023) (lf 7084234350616960499728) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 1080981569588297814) (lf 14832853149) (lf 14832853149)) (node (lf 113643749955258445950943320) (lf 1004403883382341674) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698373275) (lf 734172511369134104) (lf 115454224498748) (lf 14698373275)) (node (lf 1423205656064114716) (lf 9298086833846011674640) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315693637) (lf 8855446061760190873654) (lf 7315693637) (lf 7315693637)) (node (lf 1007679) (lf 1004418178912763974) (lf 1007679) (lf 1007679))))) (node (node (node (node (lf 155659) (lf 8658067569) (lf 74771354386440) (lf 155659)) (node (lf 88521223348365) (lf 1080953530968047640) (lf 1044946171204288580) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 7084252369413516525592) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257831) (lf 9150666026733141884986) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342585993) (lf 3195173) (lf 8707691946493453205524) (lf 11342585993)) (node (lf 160535408844834) (lf 1008901984982138926) (lf 160535408844834) (lf 160535408844834)) (node (lf 44535523139655) (lf 9150666008041444212760) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 9150566962934502342742) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140957193) (lf 3211601) (lf 108857020432420) (lf 1140957193)) (node (lf 1071961176664260774) (lf 119860995842138) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951430) (lf 116559910862894) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114419) (lf 101159298072612) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642899) (lf 3219847) (lf 97862441009202) (lf 14429642899)) (node (lf 1405189058732695576) (lf 837761899331797008) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1843297) (lf 8264979110216524578862) (lf 1843297) (lf 1843297)) (node (lf 8389615723) (lf 1004418177973239864) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1089541) (lf 17248952545) (lf 1062924286098440200) (lf 1089541)) (node (lf 188431) (lf 116561320050716) (lf 1062970465587003460) (lf 188431)) (node (lf 47834057990151) (lf 1134999475275661336) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145191) (lf 8043744292016778559552) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476787339) (lf 3244337) (lf 91264834125860) (lf 11476787339)) (node (lf 8486322024707362447522) (lf 1080963977066709046) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750412305) (lf 6862972507520915324956) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 1004384089891045384) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 3277145) (lf 1098993765584617508) (lf 1543675923)) (node (lf 11289920815357025861650) (lf 1080981571400237142) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398212635) (lf 927843789094633530) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147447) (lf 122609640030244) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252196339615170568) (lf 734170311808974864) (lf 101160975892536) (lf 84628054252196339615170568)) (node (lf 16711622809) (lf 8043564121643404345360) (lf 16711622809) (lf 16711622809)) (node (lf 942181) (lf 8265105211006091182126) (lf 942181) (lf 942181)) (node (lf 68727732084829) (lf 111057050353732) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1543577607) (lf 3293449) (lf 828739301813977100) (lf 1543577607)) (node (lf 1826959) (lf 102265857007674) (lf 1826959) (lf 1826959)) (node (lf 15570878600) (lf 7896044216647034552344) (lf 15570878600) (lf 15570878600)) (node (lf 7315742795) (lf 1080980472626806862) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246859) (lf 3359035) (lf 1044932977064558628) (lf 10537246859)) (node (lf 10994736881380318601250) (lf 1008913531397734458) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605361377491) (lf 9150422815860589019164) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837160) (lf 105012755988492) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 3162467) (lf 828753596807315494) (lf 1220629)) (node (lf 12349489300) (lf 1135030264486920288) (lf 12349489300) (lf 12349489300)) (node (lf 1810525) (lf 963883581229940814) (lf 1810525) (lf 1810525)) (node (lf 66528440393817) (lf 1004400584578973734) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1269787) (lf 927848735286345744) (lf 111055641018428) (lf 1269787)) (node (lf 102816351084699) (lf 7600923328666862616592) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 8265006136212335362102) (lf 1990891) (lf 1990891)) (node (lf 141304224719069) (lf 127550328700991) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1122313) (lf 3293461) (lf 1044912086343876620) (lf 1122313)) (node (lf 15100813469) (lf 131954482937968) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 9150512885654113337368) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329750628) (lf 981902380738756694) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5301985295) (lf 3260741) (lf 115454224334884) (lf 5301985295)) (node (lf 15839084684) (lf 1116998271643877440) (lf 15839084684) (lf 15839084684)) (node (lf 134155184283796) (lf 1117009266290393116) (lf 134155184283796) (lf 134155184283796)) (node (lf 16443662547) (lf 122605479100436) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295441557) (lf 3457393) (lf 828755794488393770) (lf 14295441557)) (node (lf 135802102669491) (lf 8043465042451602014224) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980386013) (lf 1080983768611553370) (lf 16980386013) (lf 16980386013)) (node (lf 113643749955258445145505848) (lf 1004411579963850794) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537051025421) (lf 783715955561054232) (lf 129749620490300) (lf 33537051025421)) (node (lf 516151) (lf 1080980468466057232) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 7600923351756606799930) (lf 6778560549) (lf 6778560549)) (node (lf 2105591) (lf 1099000918181838922) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1204357) (lf 8658034785) (lf 828737102253850632) (lf 1204357)) (node (lf 720662262378037388) (lf 1134996726496591896) (lf 120952453726276) (lf 720662262378037388)) (node (lf 614467) (lf 8855139800492854706200) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 7896134310629814681664) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3326245) (lf 891794094777991188) (lf 1006739467)) (node (lf 30239724199943) (lf 1080959575597277230) (lf 30239724199943) (lf 30239724199943)) (node (lf 43435743043599) (lf 819747501627588636) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 9298239994716249522262) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957257) (lf 3162451) (lf 111056043720740) (lf 5435957257)) (node (lf 4362461201) (lf 131955623329827) (lf 4362461201) (lf 4362461201)) (node (lf 9076798001593970114710) (lf 1116988376374771758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028053) (lf 14965768228) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7896026202252887867526) (lf 3441021) (lf 909828284765143096) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 963862688898400272) (lf 16711622839) (lf 16711622839)) (node (lf 106389051217826615441096736) (lf 954868685796278318) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 16980599027) (lf 1062972119954849848) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630585349) (lf 3162371) (lf 666609716033650700) (lf 4630585349)) (node (lf 1319063) (lf 981891931620196380) (lf 1099008059235991620) (lf 1319063)) (node (lf 12027736546106338197510) (lf 7895990173451506008088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145189) (lf 8265123235300205346880) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624500363) (lf 3195187) (lf 1062940778772611108) (lf 13624500363)) (node (lf 101716168335497) (lf 1135014320695902262) (lf 101716168335497) (lf 101716168335497)) (node (lf 1513262256791076880) (lf 7895990175650529263644) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129856946257) (lf 860285394489851912) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5570453523) (lf 3391835) (lf 134148203937828) (lf 5570453523)) (node (lf 12550824083) (lf 1008926176385433690) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 1080966176425508922) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130803) (lf 14965997604) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715094462613) (lf 92369916657680) (lf 1098979471933341752) (lf 101715094462613)) (node (lf 136901614182553) (lf 9297942718657935556624) (lf 136901614182553) (lf 136901614182553)) (node (lf 942187) (lf 8855446057362144362542) (lf 942187) (lf 942187)) (node (lf 68727329366077) (lf 6375997508) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4764917767) (lf 3195149) (lf 891789696731414540) (lf 4764917767)) (node (lf 2214830097) (lf 113262785265742) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 9297996766251510611992) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 8855401038958056620110) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537279629) (lf 3522875) (lf 909828284765110308) (lf 10537279629)) (node (lf 11745452171) (lf 1135009371618508858) (lf 11745452171) (lf 11745452171)) (node (lf 8043744303020015894674) (lf 8265006121918684200988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663525096) (lf 105012756185100) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1243006692703223812) (lf 3211625) (lf 91264834371622) (lf 1243006692703223812)) (node (lf 16376021140) (lf 1135039060579942512) (lf 16376021140) (lf 16376021140)) (node (lf 68725987057693) (lf 1117005968560816206) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926621122649) (lf 1004411579695415334) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10537361555) (lf 1008895936393117712) (lf 120952453627964) (lf 10537361555)) (node (lf 1126004372998078618) (lf 8855301925681393827856) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990819) (lf 8855364996966898057270) (lf 1990819) (lf 1990819)) (node (lf 1153060609606975708) (lf 129755190755396) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1188963496369373188) (lf 3490073) (lf 828743699055018004) (lf 1188963496369373188)) (node (lf 12953329809) (lf 136352529449080) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 1117009266021957656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 1008926177526284378) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892722831) (lf 3260743) (lf 129749620326436) (lf 13892722831)) (node (lf 1433647) (lf 116562058305614) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 9150548916650155622428) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315731) (lf 1004411578487455764) (lf 16846315731) (lf 16846315731))) (node (node (lf 7822122132367603810436) (lf 3228021) (lf 891806189405831210) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 9297843639466133225488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 1135030262674980960) (lf 14832803997) (lf 14832803997)) (node (lf 141303956283625) (lf 1004411580500721714) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237020685) (lf 878304192119652376) (lf 1044956066809086012) (lf 51129237020685)) (node (lf 1564855) (lf 8265105194513416765456) (lf 1564855) (lf 1564855)) (node (lf 134156258181349) (lf 8265006138411358617658) (lf 134156258181349) (lf 134156258181349)) (node (lf 2056439) (lf 1098993770618060882) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204359) (lf 8657838145) (lf 74771354583048) (lf 1204359)) (node (lf 990879889489035404) (lf 783715955829489692) (lf 115454627168324) (lf 990879889489035404)) (node (lf 1728707) (lf 837761899868667928) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 9150512907644345892928) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885804043) (lf 3309863) (lf 1044916484390289428) (lf 2885804043)) (node (lf 96218610196615) (lf 1135002774548742190) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644899552838074382) (lf 116559508111388) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194347) (lf 9298240000213807661152) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520417976457) (lf 3342675) (lf 115454224498724) (lf 88520417976457)) (node (lf 167130062766096) (lf 136353670520952) (lf 167130062766096) (lf 167130062766096)) (node (lf 66526963769369) (lf 927841590071377974) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114389) (lf 108864469516324) (lf 16712114389) (lf 16712114389))) (node (node (lf 48929945346069) (lf 3383707) (lf 990893079265771576) (lf 48929945346069)) (node (lf 101717107875993) (lf 1116985076229275664) (lf 101717107875993) (lf 101717107875993)) (node (lf 141302345474209) (lf 8855301942174068244526) (lf 141302345474209) (lf 141302345474209)) (node (lf 16846315739) (lf 108856349286460) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 76970377641996) (lf 2483200005)) (node (lf 1269911) (lf 1080971123422527516) (lf 129749620555856) (lf 1269911)) (node (lf 13893165191) (lf 9297942723055982067736) (lf 13893165191) (lf 13893165191)) (node (lf 16712081641) (lf 9150593972437638709312) (lf 16712081641) (lf 16712081641))) (node (node (lf 9887580933094851559428) (lf 3326259) (lf 93463857414180) (lf 9887580933094851559428)) (node (lf 101166412513416) (lf 878307492936286266) (lf 101166412513416) (lf 101166412513416)) (node (lf 12470512451469747699730) (lf 9150368772665060474908) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 62129722695761) (lf 105012487815176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 3318163) (lf 1062977062656868388) (lf 12013707411)) (node (lf 133603213631667) (lf 1135026963804553306) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 116561118822464) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880279) (lf 127550328922148) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094446217) (lf 878297594512916496) (lf 1044936275599687736) (lf 101715094446217)) (node (lf 33539064487963) (lf 8264961079325340647440) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925349) (lf 9298239972726016966702) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658419772) (lf 122609640030276) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208302727) (lf 3326221) (lf 891789696731480076) (lf 11208302727)) (node (lf 4362346521) (lf 117660831776854) (lf 4362346521) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 8265006119719660945432) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 8855419053356566134862) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155205) (lf 3408193) (lf 990893079265738788) (lf 1155205)) (node (lf 15771984011) (lf 116561320345664) (lf 15771984011) (lf 15771984011)) (node (lf 134705007206611) (lf 954876381169827868) (lf 134705007206611) (lf 134705007206611)) (node (lf 7852679219) (lf 122604942295052) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876947) (lf 3342697) (lf 1098969576328691750) (lf 10268876947)) (node (lf 31339772796951) (lf 756688309945827344) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709890977949) (lf 131955623788656) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926621024345) (lf 122606687289382) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12550627475) (lf 1116982327450206224) (lf 909835981346619452) (lf 12550627475)) (node (lf 68723839311931) (lf 7896134284241535614992) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 1008922876978135094) (lf 7852597349) (lf 7852597349)) (node (lf 1056887) (lf 134148203995204) (lf 1056887) (lf 1056887)))) (node (node (node (lf 92919001325703) (lf 3490077) (lf 81369229459476) (lf 92919001325703)) (node (lf 303139) (lf 864786790262095907) (lf 303139) (lf 303139)) (node (lf 15906611341) (lf 9150548914451132366872) (lf 15906611341) (lf 15906611341)) (node (lf 1941739) (lf 1080987070099226720) (lf 1941739) (lf 1941739))) (node (node (lf 13892706439) (lf 3244363) (lf 5369266212) (lf 13892706439)) (node (lf 7449468967) (lf 1008919577168183374) (lf 7449468967) (lf 7449468967)) (node (lf 65426781003847) (lf 9298167905236374257692) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 105013293285396) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 3277175) (lf 1044928579018194986) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 7084252365015470014480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 6863008546213539004462) (lf 794719) (lf 794719)) (node (lf 1153058410315284712) (lf 101159633674296) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85837127537679366701088780) (lf 116561320017944) (lf 909835981346619460) (lf 85837127537679366701088780)) (node (lf 8657575997) (lf 8855446040869469945872) (lf 8657575997) (lf 8657575997)) (node (lf 7047274567) (lf 8265069188806141919290) (lf 7047274567) (lf 7047274567)) (node (lf 2023647) (lf 630578718649188360) (lf 2023647) (lf 2023647)))))))
set_option maxRecDepth 524288 in
private def p39162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc61438370a7771a9436a53b9835a4ede4a28875930e21d29dac30d01fa03d40494885910a08ca9d9c141250e4c9c97853b182b24ebe98d8428924f252c49348c3930e230a93fd27f06594eb635286cea7570b541e953a984e204a29d3c705274b10a49d1c8f112f54e860988426a73f09b4206539d84e610329cdc063271e0ac29ccc27503954e5e33b86810bb14e5602f8788a72701ac30c8446a7230a2c3ce879706894e3e07e80f900594e362e5802305614e2e1fb873d03120dea9c4c57f103e16629c3d3790d99136620f84d8a70b062c9b1538384b20f749c0c1d104014dfe12d894d040222064738880a6fb1e741ea537b85c60f522cec57f0b394de6350869f0bb14dde1fb818906ed4dd63b39373928a26164c38984983b4dcc610838518394dce1c483871a394dc63078646a6df017c9b6c04701254dae09588e8884f104c02081572636109a26cc6fb09b134a66948c2ca6d3107c2754ad595aa290a9b3c1d9019e085a9b2c8230d121f529b1c58b0e86110428a536184ea071a26cc14b09b12b5657883dd15a94d7e20e86670bb10f5e1fa83d6a6bb08d411f81c28b4b09d42d24d299a920e0c694535b8282136a9acc01b0046024a9abc04702ee4d5600f8092a6a7017c15944d58b12162c26a53518c2e184c404534f85aa0f52196c28506594d3613481c2a6970c6c6d04e0799de381c1ee8e2aa693107c0a084d8a68f1e741eb440b904e102a9a2c41f09b14d0e2ff80530c4e01dc4ae884f927e213a9a0c2870c1e0aba99fc3f304e6102a1ecc3f507b14cf61fa879d07b14cee0ed821aa67309ac06a812686270fe4189533787e609b420353358bc2189a999c30f26631ab435485d8a65f0a0c04d82d28b5320bc2d4532d8bc2109a995c7f70fda1e1a994c80f0f814c9e0c58512884b00f42125325846a08fc0e253238506028c16948f1927e23c2990c235047e072a98fd29f02ad21be49f886ea63b104c0fb92a925ae4c6e479887191b621c298cc5c70b921ea2933c61924cd4c5e1f9883304f6102a98ac8330b4d4c4e41387d8a62303d4093530f904e1032986c81308054c2e2bf881b0966166a984c27708194c1e20984258bce1092982c035052149ee2f2927aa6071b0c8135169a2de0db48b45301825621a297fd2e31042202297ec41b0b1a162c2235237906648da97dc1a9034a423297cc7750efa202245ac0a305a104ae4c688b4824b04ac11c8124a46f161c13d85a8a217442c2f685e9246d442e88485e5221507360e6921b0bd649220e6c5e50bce48720e4c1c9046e073297bc14b09b90da61f78368a5eb212c47552f3806e1092978c41b00ca040422352ef86da499a976c02d24da0d041bd52eb8afe166c0ff92e9928621ee4ca887aa5cf062c0e552e58a3e4a32971c7990f2e1762158c2870561499e1439266881f0fcc20752e183a614e2942c58d02024a12253c41b0626129c0358446a5bf238c4a4c94b12914b76024928700594b6e1fa87a50d3e202296cc5870ada169210fc6310efd087610e8235043d4b5e0988158a5ab181c02c8438a5a70a4403a92d1911e212e4c7884aa59f1a94369478980d611423c2c7890fde1e12966c96511214b2e30e8452a59324844cf8872806300c408880c0a58f20e4474442188261082962c5bb12c226344a752c38f6a1c1a147c27f051d0a4e13f8292a5831afc95fc64f0cdd10a62098428a57b194433752bb8f6e19c295cc269038d4ade2128673256b23b44b2c97d12c94ace3db8706a5631b04312483f907e25e438352af8e8e06541bd48fd91fa2634474429380760a4a956c6c10cdd4aae0dd81b504a14aa62f5804108514a9e0998158a54b1d1c0ca8512a547096c11985991106267c4a052a182b24a7e449886d92da21b294ec233126e2654442529b91fa263442a52998ee61ddc404529783021cb40d8876f252b21dc4a58988a5271a8c3695291847208dc18987fd06f94a3e3528312a51b0fbc0bf872f06d61dbc460899f13011b5e3cd85488ceb161c2d443718c1e0ae41b88067056519c633a85ad0ce11b4636887f10dad4a2e3278672a5131e941ea52838bb21ac43768808800f001c0029282a50f04f409d8250a4ff22d44c68972913349fc44c52858d5e129a480c3f90d5e0c4a188c3f906211f762c686af09551f6e3ed87ed0fb90026004800312014a0e36f832c914316342534847908e228247cc93f11f123d64c688fc907320e447a5281800e00043008298a4ff26344aa48a3931a228a93ec00700061944168527b8f6e19ca4abc18b04a1233642388cc923720fc48d4919801200042ff8436907720ec4ab48bb907e22ea480c64f08bd23fe47f897d1231210e42188a69137263c44d430d87f20c32421c843120149e640a876aa4ef263444c5275917222964be88a4a4e718043135271928e21864b88860a4df063c0c9802ca4db06440c6802ca4d7061c0c2802c881b0fcc20652698da617c436a526780d60aca932c58908ca129a931c8cf133e2642930c7f50fe20b5c188525f97e22fb428c8be8a3971b1436191caa4bb08dc11f821aa4b708e4120821a852309fc1485255a4aa2bb44e5925986362a1292ad25515320c5c4ee525786320c745d251fb8d861b148fd525586320c744df525380c6019c128525186320c745da44238826108a927c2670805) (ReplayFast.packedGroup 6 0x515641d888ea8a705fc1b554518fe20c4aa27c9490b3951363d283d8a67b0b54a0c82412679512e12b94490d370f8434d54498aae20442cd544785aa1fb43f883d904825062a22d4190ff20f62a21c1d128831e4c1e649578b16255aa1fc7c3287b25b446f416782ce05740164573904a15caa1dc59d276e06c29e7c81b279e4c2aa1cc83b12c550de0378295058550d6412856f27bd50ce2f79431808650be2108291285b225c47953dd88064f740d8542ba4da0df2a14c0ef0939509e3d3854ca84b09cc1d8840ea8471a142ec40d381a6032c0165421a4da0dda972c1830a0d1cc634586d08d371e4c0e883ed0aae204412d857f1282250c467887b12da0f341e5820104061f0c3e092e50136194436f81310cde2584451812b0b760b4419687310d362222a0fc18906f54f8e34b93e2a8371e84a0d541d81e604a2a0dc1df06860f6aa0cc2d50621505e34594158c861b42a09c7c3282322044cd540f81ee04a2a06c1d50a71502e16582eea81303d499c54078472091c0e2540583120df29d4c08d2751500e02f82b0a8034f3c2cd53ff8c1e0ac22b9c26f0ae6169a9fec56f0b4d4fee34b849aa7f3074c2aa93f78f2214e29f5c25b27d54fd62329284a79309bc9e453f383ce1e9c2a553f1887612a43fe8514a7df096c2cd486390c6238a9f6c0f506214fae98593e9a5d2080a9f3c0f527b14f9696f859aa7c703a424d53a3a74610829f0d3a30e114f7e13c85a6a7bb21dc47153db81ea0b549ecc6a506214f5e3578310a7ab246c47753d38f2214da9e8c24703954f3e3e193cd92da250a9e5c2750ce94f262b885a6a78f21144a053c584da103a9e1c05b00ba0942441c84111054f062f88646a76708cc4a753ab8d4612a29cdc01d01254dee2f593a6a69f17c49b853338d461b32996c43b0a294c763c8897ea62b2044986c5570b314bce34592cea5db1a9418752eb91ae2532972c7c10bca1f0a970c3f92765129e1fc84a6a5af0fdc97652a38afe4a8a95bc413256d4b4e1fc9332a587096c9755297806a4b4a948c51d252d4a36143939aa49f0e1c9464d298bca4b0a4d4c5ed2565269e1c392e4934b0fd49d549a387f24dea4d0c0372659267e1fc934e933b307469449958b0e4c524c9c3eb2619263e20992f2931b010498e48b58cae22d24c3c8310da525fe2c092e092fb08ec94849718bda0a424a5c04125ad087e39c821e927f178c1484329850a0ca2146c27f05190b3e14182ce85a70a0c16942d185060b42231c41708c5166e2bf859a886710542194439882a10e21b5c3ef06d50a6e140829a85330a0414c445f882e117a182c3f106090b3614182cc865f0a14197432b850a0caa49dc3eb249d100e1f5840291cf010421144bf883212fa21ac415086910de20a84368a6b160429a45398b0214e224dc5850935219e4738866814b239c05248e591ce239246bc8e711ad231e47388c690cb239c4324233929608ca43fc94b10fd24264a5890891b7252c49d48639296218a43bc94b10ed004646d80109167236c459489791b6225a42fc8db10bd214646d8850917f236c45f4841927e2102498c93f1261244e49f891290bb24fc42e491d927e24724b7c97112dd241e4b88906915325c44544925930e249209cc995027125b64ca8992926f265449b48d1932a2342444c99f111121164cf8844926b267c49a4921933e2482481c99f1205233e4cf88ce9183267c460473592da1cd24bcc96d12f124be4b6892e91b325b446c48cb92da232a488c97d122122be4be88ae90b325f442c492b931e24aa487c98f121d23264c788c8915b263c45645bb931a16ea41bc98d106d245e4c689168fd726943f5495393521faa4a8c9a10fd5253e4d387ea9117268c3f54889933a1faa39ac97f0e6916ee4a785ba910f254c2dd488392a216ea119c8890465219e445823290a7221c1194845910608ca09cc8670271029642980a48023211400848419082004241ec83d002120de41b801087970fb41e543cd87da0f3229dc5810a7514de2c085368a0b160c28245098b061422283c5830a0d12662c28498893f161424f449d8b0a127222ec41708b9118620b846088b7105c22d44c1883213022ccc57f0b3116562bf85948b2f15fc2cb538984ce4e229bec3f526f91b5e2c486d68b53161c2d4440b87e6102a2d2c5870b494d4e1439352a64f162c993535f85124d7a9a3c3f5268d4d6e20f935aa5df1864977530b84ca4c2a991c65726454c4613b9310a5ef1bec97b52a988264aa29dfc5e905254b6613792d8a5ab105496a528f87f24a3a944c3f525110c3e1fc830e862b0fe418a44ab8b1a12aa2a2c5890a8911de20e8476894b163425244a38b1a128a254c58d09510de61fb837886fb0fdc1be437f87ee0dfa1edc3f507b50f561fa83d487a70fd41e942b3850e0aca157c287055d0ad614382b489bb107c26e44d7883e135a156c2870559145e2c585168a2b162c28a45138b16144a1bbc3f706ed0dee1fb837aa4c303e4930434585160d12173c28905cd111e20d844689b7107c26d450f8b16143a288c58b0a2110261f98408880f0fcc20353938d4649922a6c5890a9915262c485488a8f16242a3454b8b12152a2d1c5870b4516862c385a08b4f161c2d3538b88364e4a1d1c3a32715135620f84d4a77b09b498752a58b164a92957c3f7255d)) (q (ReplayFast.packedGroup 6 0xfdcab7c14b0df60d12ab6c0bb281555ae4b2866caad30a3442c80c0aacf000c00282d324ea0cbaab2c5e90cdd558e72183871ba1558636f89a8aabf1774956532f8ca24cba42cc85911215576021942d127d556e4788428aaaf223c41d889112ca178c3609556a53f055c94f893eaab31b041478891111e259441d95578cde16cc3115555807e055c94f8290aaa702440e555518dd204dc25f554f85221c14aa6c9791125552e377935aaa93017c15645058a3a1412aa3c3ed0f262222a68c23904825342aa1c8c111b954fe1448287061d52b62698516a8bb1be4a2e53df8f261f0a9bac6ef06a937f6016938f295937d601f828c9be720bc9ef4abd86220c4c16c82a10bb12ae63f785148337066c2b48df690c31fc433a47e984f216a20f6c2391141066e2bb8cc70e3e37ec2a786ff157a2ae412d88170aea15846fe8df503a61e44aa18bc503da37e498584b3128a25044a18947130a240c49a896d10c225fc29b87bd08aa19ac3f48def0d2e03a422c849d090a02ec961811b026600cc0cd8053106e21a40ab47e986364a146c541ed8aee331c2ba8dfd0d161c4c55f8abb0e4a4de437f854f09be1c7c2b09543178a37d40e98dfb03da362c1f880e7102e096c36886d30c3a1fbca9f8c4b0fd24c9c6f9851926ea1662a9fc8170a3e4a8c0bc81810a2637ca0f6c577198e15d46fe868b0dfe153c38f85610e261c94aa18bc51bf6205c12d9547017611ec9428def095e166ca9f8945128e312c43a88c3130a21840f655478d162aec55f82f105b20b5c2ec86d1090a1834a768476aa87550c6fa55458b324dcc3b8554381b237ec40b825b2a86166428f8125011a312aaa1c0d90f2237ec40b8941128624d44b6897f0f7a1154aa0c66b090954fe2bb8cc704b6139426f854f0dfe2aec55f88170b3625144a3898510c254fc1c081c900de046c07180e901ce37bc6c586a3251e0c4416c87130e4a17641508d2caa7f1fa440b876b0ed2146430e8df3264e54f63f787fd0d9d1fa6394872d264e37ca0f6c51f04b654f408d806f1a5a190c0cd82c9045207b41c081ac8337147c96181a303361dac3f492a2aa7b2afc55d937901c6039c6c5928f06220b6414a85d92a0a0aac6e1553b81ae09ac10d553984e6101aa9bc0350bda54d603b9533a5a20a42a98c051006e01dc97a8422aa5f079c3d38548aa5b20ac3c140f381e203cc016552b84ea4ff641293fcaa5307443c983caaa4f15bca93499584f62652a93c8252a4b1a4c3ec55238e8a0dfaa90c8110aa2166aa8fc2790ce95476399818306d554461d99510aa37155c101450583021cb42825519864e1bfc1ab55178aae358aa8ac5572825544e1d49511905a103aa09c3e12825543ea8288c7918e2532a86d26d005a0ccc1bd550b866e0f5aa84c0d926214b76055828925b9423e39783870ed1407680e81a5211d541e2aa8e82a7d3096c0e9855327d21662a73c25b29cd50ee1c3943aaa0b0e1c0bf872f06d5540e28e8e70a9d307441f0879329d1528e3c894a2aa03065428b54ff8f225002a7ec261036153ee396876aa87705fca1d41458292051412854f99a6e35eca218ca6a9ef130c287543b902e098428f943aa9eb1554230456d84de15b42d154f388d6152a934c7ed0f421e9493485d8a9e339442578bf0a9df02441d592e697cb2f9474e8c05095e39a25f2cbe5096612c47324be5980212b45f254ed8d5e040425440dd81ba05c410e54c583065312a75c8d111bd523ea478428a9d3233c1e654e783a21e542a983cd2962080aa72c1830e6608cc4628368a9c703f4154831282c305840b6802ca9c3130c28953c78afe146c0c093c70b39537e0e883ed04ae537c0fe8107021e214c43a81aaa9bf21f443c8875108a042c0d554dd899613a2a63c6af298d536e186824706fd53663c993cea9af1e443e154d5836221dc46254d3a9620802483c907128d53460708216a99f065428a52d983161452419c83325b153364638952a8032044a0054cba71e0c4aa64c41f083a151aa63c101062553163998368a98725042cd54c188da07942a554bf8ad2168aa5cc465297152f60c18733276552ee0f08250a9731fb43f8854b296f09044504e0b8f261e4470554b58732103ca4ec7ef0fe25272a59d411040552c643f88d4a82707443c99413040552be2f08428a95b0b5c18854ab83164cb2a52c3cd294a14e2a54c3ed119e21141e58179294f0c9c1bd54a591b62352a51c1d30a6d5286120854aa93f0a74187830d0ffa526aa4ec29d0626526e123837ca933130c952549785aa4f5e08093d6a92b217c479549391e610a2a48c841114d523e313948d907623aaa45c06f052a1874163548988f21b4aa43c68b130d521610e925b0436048c023807d03b1520e3d282dd07b1517e1fa945ea787011c9e1802ca90306fc023947fa786024a9e6d3cd0b3151f646d81d30f2208cc27b8536a8f710fc25254798312071aa3bc1e707ad51d621d844aa8e724dc4a1547190fe238aa16d42d085151be41792f2a8db208c34492cea8d7511c16a840d046a08e4a2254698ff25062a33c9211282167241ec15d042d05f6418930882f705f40bd832d117620f2a32c2cb28830744a2041d983ae0764016544187c25102a31c277261d518639f8808a8bf1e841eb945d8dea2022a2dc26d28b320c420654578c4e) (q (ReplayFast.packedGroup 6 0x55d4adf8ee31e3e3c1c7fb8f151e7a3d0a78fd2ad1e3216c476795752b7e3b8c1fa83f7068a04b4ab88f2d0dba3c7c47f8f4325663c52abad5711e5a1b742e795651e0e56847a1957511ff11fc23e8f391e46028c32b8529098223fc23055758b9e559478395711e5a1b7400295d11dc60d1c7888f15085223bc4bc95750e0956862e795651e0e1944ab88f2d0dba3c544bbc7b70e0e25dc4b2927a9e7b4acc78fd5a112f53ac693b82988b634ab42d885eb1e3116c695683f507ee3c647a486f1068a0d2c0968ee3008217842f385b1109a0a041a48f3d1d9e3d0c7888ff71e0e5764434847d1e46028c41b805100b23ac42248f1eabb3055cae9c1a71e654ab695685ef0bda3f741a4834b1f023bc401f95b11bea22544378157034e3f0a956d4312559573e21495cda56a19baadbc0512a6956c609695d2ab4323c495452adab423b6c77892ad1ed63fdcab28fd70c923ea47dac6c31f694ace36e92b2a55b213401f8291111a228c14082cb25595686adf85cf28623b6c147888d11465682ad5c2f907fa0c7aad0d5651ed6213414092ad85f20bb445a92aca85b010ca168970aaeb21341fc83f307fa0be4aba816f1b2d565e17c8320aacb0fd41fc95a8a8731d6c38252ad88fa3eb27fbc3f507f2197cad44fa9851e3c0e966866e9deb3bd44af4eff8bfe3e2a761c0c11233044c7da484d9d86246442685e31e06562477f8fa90bfe0a44447883b1f6a3e2e36286249dff3b0c48c884d0bc60a4448c884d0bc650b2761c919109a178c77f8ec311f63bd644b828e9d873c0c4268919006a3b0c01d8043000256247d48edb08fa3eb477a8fb49dff213448c85e3051e2464021889112ca246442685e31fae4ab4328864f2b993bd62478436909b3bd448c884d00863f4277ac84d12320a3444a88f11dea2134ae24ef588523f42756c3bd2acd246648c8ead2bb23c6248ccf191e0624644268f3d0d8217741fb83f900be0ad42fc8eeb8c4a3b2e4ae8ec791e2108248ccead109a3c0cac48f3d1e3e3d0c2ff8ec71e3211f42f08f231e4e123c48c86c5107225543124ec79d5a3b3c01e8f188c471b043114ebb8bfe189275bd4390cdd3ab678c884d1e06571479e842911d620ecadb4cc786360c74619484d9e060fdc1fc93410c1e0aec15c82b5009a331c7568eb11e223b8cacb81a32ba201dc426886d02ad3ab66638f0307ee0fe430782b5009a4d0415c82bb1d8e0a3444a8eb7109e3ab4775957f1dfd3ade7818cc707ee0fe49a08eb71d7617bc15d8ec70c1e0ad402688951d7e213cad54ebb87ee0fe49a082b905763aec7c592d11be93ade1fb8f0307f24d0415d8cc71d8e3adc1484ec7807e565c7564eb79d8e331c78183f707f2183c15a801f26820ae415d889510de3bd475d8ead007e3adc7658ef9834e055a75bc13102663fdc75b4ef59e06331c44a884f1f160fdc1fc95970c1e0ad402695892b623bd408b8ef89fe304cc0ab4f8b87ee0fe49a095970c1e0ad402682b91f1601d2663ccc72aca17b4763cf0307ee0fe430782b5009a4d0415c8ec7006a0a4444a884f00ea01dc7c581a9022e3fc2763c3f71e060fe49a082bb1d960ae475d875d0fea200437f87832b12201412687f5047612a409486751d8e190c5f25537835254daab2ccc71e060fdc1fc860f056a01349a082bb1e323ac42f595d9085223cc4288075022e3c9aa17c3f507f25722663d42f1e060fdc1fc860f056a00749a082b905760fd478c8ebf1f023f7401a834b1ee60a3444a889110ba25947cd83fd2b42572466383f507e60364ab28bc5022e3ed2ab2c3f507f20ef41f08f6b05ce0ba43248fd70bd219ca663c3f507f20fcc6638cb101b20ef45bf8f6b06360b9c17486492aca3f5aad0c1eb2b42038476d55a1821e573c061542fab4217bc1fb8f0307f24d0415d95d9285d56867a4834b1e163c541fb8f0307f24d0415d8eb12b123c7c15c8f1107ea2014126823b07e60ff42548f270252045c5e28bcf077a123c78395a11e45576602180371d61575e37785d8abab173c17355d382663fde1fa83f72ae20d143788ff6aba304c40998f0b2ae23cb2ae7c09b013a57367b595a11f59572e01b842925ea01d2ae4c2f505d6197c1734f8b822e3e2aae3c85100ed3bd603a807b00a6068c77a55c5ab8a178c2f08f18ab8b3f442f78f3cab870f141e193b2ab83230c42955bf87ea0fdcadec13f068956ee94a81acab730c7418d8d96ab6f562478f85ff0c4a1b1479355b58bea1f4439355b380a601daad8c03f034654d2ad7c6ef0282138c9a255ad80a656ae0d18076ab5302ac17355a781360302ad2c83b0c493b0eac483f707f217e42ff82b500be3b0aad1c5c7056956861fa83f92b3f199c05b82e6ab3b00d449f559ba8aa1892accc65708bd565e01a80331dc5513ea2788c4ab2b147c745558b8bbe562aac9c91b11ed56462f19457a8ae24fa600c51d0a3e2fda5fdcbfb16ea146c60053438bbe1d649a1558f8b0a03bc119558d96c60e145b3529f82624a7aac5c6df2aed56261fb83f92b0f186403582b49ea718fc3bf4f039e063d4aac2c1130181560e4468895112223d442e896508be0304258866e9e0750cc7815581a8e20802abfc1a900ed55f62f19430aaf71afc33755798db20cbaabbc7590e0955d61fb83f907e636041c38c32aae71bbc393557187ea) (ReplayFast.packedGroup 6 0x24e628f8e588dcf205c2cc93730edd004636f88710bd6104c4a581310e0e1c1412a81d30dce0cbc19685550a6e0f840bf8939127a230c46b88672a0a0044a2155958b0e162c2c4851d2b2957ae03092fcabd3179c2105533806a54ccad9483f907e23baaf3c0bb090557962c3858919e239f42a98e82a56f179c95b55e38b121634af0c0b70cce11daaefc8f310be5612aeec8ef0845125624b8495276503b643688ef11cd03ae07580ed106d576ea1e87beabb3162c2c48ee0aba70dec1be83352b7f0a942ec4f2d8bd6109a5fbc8e71e5a23ca091c58b0b1a2fdcadf8e57024612bc5fc55d1925623aaae7c4af17d1048e127823d02455256a4a8f68ab8b0c746a055bf849e162c11e858d095a12cc0918bde97ef093c2c3858b047a163472a8e9109622fdc091c08d024556c640187f30da95686a99807aab07050426e555baab6257226bc58b0b12135a26ac6ef09a9135e0a084d69dc3107c97b4ed39dc24e2c76947c790221f1aabcccf119d3154467455758f4e079c1ec4c4b87c60f8462555718c9e55962f395ceaa03326c91b8ca48dcf1b9c3c9832e876b09cc1da840ea91b0a1c16053d590521e1a9d8c39f06f94e96a468624a6d71784600c7650c4d2fee6008bfaa63f177cabb530190de24740ab851d097d4ace02c8298a55b183c79e52a1813a193cac1527390da216a7fbc91d11793f263cd85449f8707d47ded2a105213e9e3ac86209f4351541484f69813a03027a4c1dd0a993d0e04e864f08bd3cf61b682b29e731e743ea4f2d90e2055a793d31f277d3c8e39087d49e231d1ca804f0b888e01842294f07807600d48004ee385b6078c1e94ed7a7aa10a2767c53d26b53aa60e282bd038d372640f859a8c470f8438340a18c4602824bbc819080601543b540a18142001c2d88f73109a3bc44bb835d1f0237d47cd8f731de204c401f888d112a223c48b886f107605640ab81f903323f246e483570262213426f8fbd1f861ba425f81a50a3a3afc15e95c524e63f426e4c3f707e60ee438f835692ef04c401f88ff1fba3e6c1468131111a2254095886f065a056437481f91f7a137c7e448ff8bda1b7c148832d02562232371cdc91ed5188ea198006859f04dc16743e98bde0f9e0218290859f1ba426040a1800e02847cd8ed7008617bc148889511e20b3c9838fa686530be445a4303ab1e253a167c0430bde0a444468ff71ed2228c426828105f222d423e8fa08143001c05094331db5028600385b128663bc401f8f73109a0d3c1ab80a106063f5c2f48291111a223c451883b059e3dacab285bf0b9e1c9c3a5877b1fa2180431142cf909a0ef432882f9059d0c0e7fb85f51ed60ef4098884d07ea0fe417c8df51a1222341d6812b2af21c9a050cef1109a0fd411d824307f21eac0508fd71fee1f447b58fc904320ef40fc8f26814300fc75485e9052222344498891114604ac46c8965014223fc7b541f3834a01da050c131109a0fa41de8651059e0b4c19783e507ce0ca433683030602028437186e7103a07cc1b293b2917f003c19748b9912a23c4452c5ef008610a202ac8e51315001e2d88f191d9e001c02a409f9d964cd202acf151e223c2c04f8ee3069a3d242f586df00aa3c1c7fb95651e8619244bb419b92f2259a02acf11069a3d2436f85eb1e2a0ef40cd8005026e3cb402a83f507e61ee479c821509c233241f18df083370ef436f832f117204ac45289730e0e1edc7a1932308fa3c8a04fcf151e16053c1ab819b03d60104098815910d221b409588ef013e3c1c1de832f0b5e10a2443c32f117e221a793c2f9195d372617c884c833704c478a884d07ea0fe404f8f07077a066c3748f2d05f2363465784df03f23ce26e2c66b05d9066e78a8131013e3c1c1de8041065e22f445c886f114a056499181f91e4611ec79c409f9fee55947a186490bce066a02ad3a50e0d0046140809f00aa00426e1c5bf0b9e1c9a339c6510ce523feab286490ce5001e785884d06ba3b3c00385af0bce17ac7a18f491fee3c1c6e28dc31b923b8c9598f2d026e23fa6e4c1310082055c980832c9b873fdc783884d06ba0fd41fb83f3071237246e14dc59fee3c1c6e28dc9877a3c526e2c3f507ee372438f8dc4800f3c2c426835d07ea0fdc1f98f3d000e3c9c6e68dc50712378c95687191e2a0f7c6f252ad87020d42793cf0b1e7a3b8c426835d255a3d249b58f2d27623c9a9b5c6df109a0d7409b832d025625cc382875d1e654ab6426835d09c63cb409b936a800f3b8c426835d000e04dc7968f2725664ab49d8cf4907021fd411d83f71002138479c85a71e661e0c3ae85911bd1001e771884d06ba001c9d88f4926d64ab29d8c84d06ba1b7c78f4007909a0d74956936b1e92001c45b88c907160ff478a536b89c63cb4374832d26d61082956c3f507ee0fcc95652b387ea0fdc1f984e3255b37346208dc502d23c541ee8cc29e7b3c2c09895d3084d3c7e196955b117916c695685b11e323b3c78f8f4906960d247718f111e2a56c479e8f07256621341fa83f907e60be41fe8d8b1b2e32c41f087231b454ace771804103d64ec20cdc04107ea0fcc21488f311da21c44b281590ce607e41f1819a9e7b01041fa83f31fee55947a1864907fa10a447988ed10e225940ac867303f2066e1f08f39033637c278fd2ad0b623b3cab88f2d1e32)))) (q (q (ReplayFast.packedGroup 6 0x17a47d44f2780763c9a6fed53f1bf92af69988abca9cb160ca7252698ff249a29e3c261278d4b5e2ea92d6ac8f1cfcb2354398bbe50e27e1c03b1f8555ee2ee957aa9ff1544a7f551b84b6546ab18c6092c61280e12d8a02ac13154cb0454678a32519ab2bc03f05214dae300936aacab00f421452c18bba4b02ac7c3f12b1d541e2a99506934f205c4d356539062103ab17c1912c5d4ec60c493b09e0f010c78354ad8e7e52b2b28c3e12a51549e3ce9526a893096ca2449a38f4a268a212c413084922d614188b49277207c49d554b89c6552ab27c82727393d864d08f6095af08d41208126948b593cb288ad707ba2912b28c3df07c62892b27cabb15e60f84513564d8032006c9bc564b8136194416856498bd610a2b23c5d70baa49bc01684430a2952161359484ac8b11a407d84a4a99f1d1ca6756438c12182c40453cf8aae4f3ab20c72f06d158fe16a9574ac7b02ac0538310ac77166c483849cac7307742a4563784de168ab1ac477090158ce3308476ac6319642f885d880cb0194128562f85460df2b16c0ef0d3a127a801d62d022e044c801562da066043c835562b872e0eb415756298c020a62b13c58d01ee0942b12c25f0359588e143841b0c324b8a501c5530b3128065008a030bb1588612c826304be2d72afbc5192bed587eb0f855319b212b4668561f9c3212b471c561d8d4e1762b0dc55b08ca52e42d382350472152c3fc88a0ac3303a425886970939585e3788726a9771624a5d43b5905a0ed2b0ac279024d584e38f8784ac230ebc0e3560983a65822b07cbdf095a2fe2b06c25b0401582612d8202ac0f0e141c18c8aabef205ca7d55e78dbe0cb2a33c81704c2519c28255ad922e12faacdc4f32aa155e609981311ef11f9e29b87e7108953c66ad85191ab94fa637784dc9f7b00fc7de52f79a9a35742568d5ea53f55e4675527f924226027f5c81727d13f9679d81f91e2d3dbe7278e7f095e2fba4d0c9a1085618742254f63800210a27afc1310dbe49fcac54f5b842e15ea7acc0332b5926864d08ed29eaf192423b4ed38b161634afb49a19eae3b1420c8ed31d6a00d429789a111e6225c49f4f579da63ad401a858b0b12187420f92f72bce3d5c7b284d71dfa4a7c0d28f5e9eaf3b4c75a858b0b12107c97b95e72b3a224c4bc86df0bc61c143ac8f5e8a5f162c2c6852e9da73b4c7f28ed31e421b142ff85e32b360a3a769c58d0b164e2c782858d0b164e2c7aa861d1da63bf42f08041085223ac41d8f5b0bfe577a769c58d0b164e2c7ad8f551eae58242e3861d029e3b9c44d8ed31e0a3d8cad880430d7e55c47ac4f57ac12172c2c5858d1eca177c7b78f5727163d7c7aa8759274e3c127f1c5870b1a540c7408c77011a53c27b7c58b0b121b7436f8ec525ee579a7abcf2104fe3d5c02f8f650bbe58242e685cb0b92171c2ff861d2c1a581c7738efd1da6011cac195b11d8a3f8c20c85bb0cae3dbc055802d027e3facaf35607ac0e3c82b06c9550bbe17fc7af87590c4d5826af596091e41582e446828eac13178caf5955d1f553be60998ef89fd70a14af18fe3082e0a3c44685bb0c9e0ba47f55607807e17fc7f28fa18bc63e84aef55e78b161634af35605822e572aafec84b10d557c601f81568bff57c4abe85feabcf3ddc9c58f4e9d8b162c2c68f5d27163f9a75ac58b0b1a3b149c58eb4a74f010c9d34ed38b1616347694fd5856e4d4a2ffc58b0b1a17fa194c2830651226e77e8ee71296135c44d8f2f1da211f423f8f251e3a3cec2f08fd50841226eaf395fd1dfa252c2f184d72be23efc7aa834d1f0a0d2c7ba86e9026e0d7419688b71176226c449829b00020a42afec58d0b164e2c22555e7aafa252a26bc4e309ad577e2f18f8aab6316242c680ad08ed3bf6772894b2afa3bca774cefd1dc23ba2785cf0b08953fbe41c92d49dcf3b9caf18fef2bfa3c24795894b1e3a52bc479885f2b4f044cad344d589be1352ac2c051252d515eacd82909fdf00ec4a585e31dce16242c695ef112a21744788fef0cba11dc21480952b0a3ee27f7cee72bc602ec1774ee7abce3b9c7f794570076252c2f195ef112a23c4ad884292bbd515e4a584e50076178ca2b842911e6225caf754578076178caf88fe11f8e1d64a2b4fef9fde57f601e8f1cabbf02ec127823d1f72049c36296049fdf3fbc78e894b0bbe3c9404e84292bbe3caa7f9c48f086d3fbeaf38ee72c0e3d1c4a58f1d1fe657f47f74ff39e3a02744a585e12bfa3fccaef8428abfb1784a4995fcac0f19ac05d82f4ac0b044c5f7560383d61eac2bd56018c02014414c55ff891e13cc63455fd8b0e16243e884e50af607ac062809d1e4957ee1ae8f54abf3138426b45ff8c0217fcafbcf0527163c82773cee71de53bee25984b11c993b9e01e894b0bc210a4475883b1dce3e2c77d4ee78b16163430085ff1dce4e2c77b55f5abea1d6c3ac8f94abeb3fec3b28f98abe721cc4908506abe3162c2c686010bfe14be7aa938b1f5514b6297852d27653d7e2c5858d1ebe4e2c7f44f658b1616347b2938b1fd9560e2c585892b05524e42f9492abdf178c14945298a520b3a7eac52911d2245c167834b1e19252e4a58fd4abbb246caee55ed8b6e1182a81d5030b0e162c73a851b1d01540e2c3858b2887147ca814f41891e39224a5d4331e8110de02c8607086d) (q (ReplayFast.packedGroup 6 0xa2c2ec834101a55d8e11b9762af8b317c12a8cd6af571bc4bd557c39b660c6471a57b7af6e36babe0c0d902495efe3048613058545b612d96b0a297452c17c916caf7b03bcb1d57bb8d261f52bd9c8050ff2200c3f897b2af733a7471f83191b715ede74883191c61029e05480a704a15ed6009801502055ece9a882b4af6314640c1979caf5f146463857ad847e0deabd5d73309d55a6620f9698af530654b99837eaf4f00940bb57a584820f6abd1c51f1c4d5e862b08544af3f5d545525771846e5dc2931d26327bd5e762a981d325455e6e03781b0af331584a9752e98aae4ba4a8d548b874a522abcbc7f127915e5611b82350ff21ff437e9793869a0532bc8c7110faf1fe43f887d508fe1f5abc7c5610a91310e28c8c4292df0ce44b7478d8f1a5c02bc6c4c1122e2122bc5c38729155e264fd8387154d5e1e4e183871361536e14482870516536abc2c7f10ffa3d4abc1c90911c55e060489766aeff05bc0e2577d872a5c9abbdc4cf0df95de62e485cf0d615dde2ad8548ab771cbcadd5775846e144aa3bc33928ed5dce1bd837903220ac2bb8c247024d522e13093b926e6522abb7d3732771522e28f881729155db62628512aed708d420657698e3e1e0abb3c3ab2ecb05bc0e45763848e04a2bb0d3b70b315d7e25e8504aebb10ec2875641899211942a2478d8a3e09842bf872f02fe0fbc40a85570b3225144a088751186551c44481ad2c8254143c6815100660cbc0288075109e22f2badc1db2eb30cc41eb57578aee08723e9c7230fa55d56143828b06f15b5e0ca93632dad5d4e9a897518cc61762ba7c6090c8d5d36b2883e103a2534aba5c43b2e455876355961cae931fc4b78574786720f5aba2d7350bb154b61d6870f2a595d0e13d9510ae730e4cb9c5741874a4c5ab9fc29f00d95ce614e9738ae7b132437e56a5ad4a2602b9dc04902ed5ce619a8378ae6f1fc43fe83ad0e1e1e02b9ac41f0836143ab99c28b083e1bec2ec54b5873252d44bec29d12f95cc63228786ae5f0e94207548ba89e50eca45966eae5b0e94204572b866a0deab94c3852cdd5c9e19a941e924324844c0876eaa3b0a54a8e572585120a1c4a347dfa4de14523b8c4c5264d1db63b887df0ed95c8e262850eae431314952571f84ea16a2b8ec3ab05915c6e1d5971981220b22b8bc10304a15c5612d8b7eaddf1454b77850eae27153411f85168b2f09840bf8596ae231e440e987c128220802b87c29505814f369e693deae1b0f8cb5146838c6e1a0ab36c3ad2cd956eeadd876aa773147c40b859c8b2f4ee42cb46838d061b42b85c19506fd5c260df8452ae0f50dca1d537fa6fe166ab82c29d05815c0e130825d17354ba697485989ad3146c6b447c792da1f1ab3fd67f25655c060bf8815287653f43628877131259baa66c3ef0e665334a8e56ffa99e0ee2b7ec33106ad5beeb788beeadf35bc471456f78ab61682b7ac2350a915bce1c483831bd54b2696481b0a5bf155c1f192deade315a42d056ef831e136ab76c39305814d1e1989346add708fc1bf56e982fe59029f2c81f27ca24eab73c817289d5b963968506a89f0984a2756e382fe06b2b70c14f064e0d5aa27d5050a3e513ab6fc51b1ce55b1eb638ebaadbb0f3c12856db8e5e0e1c3b756d990361b242ce55a1806a5682b6bd4cf2dab10ec35856d38e4a17dab68d26d06f6051c12856cfa52a06c2b66c4ad28751eb63d68888ad97147c40b96c983624a543b556c792aa5b1693b92b2ad8706541be4eb19d622232b60c64f1f5155aeab58890ad7f1944337927d92c225ac451889724fa0a42938d27102354ace30392b2ad7b08dc28a56bb846e19d2b5cc8ad111e0a42b5bc2592d6b0f8c4c956b3926e237a42cc26b024d088e01d80c310b20a42103c1d32966535a102c2050442081a0d9c771131221dc0d7c1b3044606bab58c55728924ba410356afa7164bc418656ad9d3a323c74ac51b1d295aae05b8484ad533a1471483851bc15a9e6a383851a4d5a96460951cad4720649ee56a1973a2e4c8e5c4ad173547068e591c10d8246fab4fc06705655a766158d470706349a9eec25f27b95a6e6158d790a3a359ab4cc4c700595a46b488e84910704c4441569780d60ac297ad2f500f55a5628f8b72acf703e4b3d489991321892aa1c81904be550a70ece1d095e38f2b49c25f00ab100c02a876e8fa71fe43f887d2ad2331d428f8e7ead1f1584b46c4c309cd429e360921aa14b429c8524feb8a3e3faa91fd23d0d8248fa853c6c50d86429a852d0a50d82428ab45c113208d5a2640696878e5e05fc9d9568580be01741bf5683902e098428f859cad03499c22652b5a56a4c1ab3fc89f11f24b52b3ec037256d550ea829543080559b63f887fd0e3a18ec3c0500f8066403a78fc6df02623c7ab34d6692cda44fab34c6c12cd159ee055830cacf34ee42ce52dfa7124b7c49d47d38ad61f4ab3bc277081d59d60a284dcace705bc1ac5671853a4ec2b37c72f0edd031e0fd80c3818e000c061566d8d864492b35d3730b3925be0ed83d6928f03d418646c9928e25bc36456698d8a449ab33c26b042d59962d9955eacc71804312895512ba49dc47892810851598601e965fa74a10a2b2ec6010c49596e00780c4abcf04c4af34f238ff21fc4791565983ae0532253d2f1094d523e2f0948e9f53) (ReplayFast.packedGroup 6 0x5f8c5d9544f902e5c1ca2753138d264c4a9b2c6930aea4c4a938c7f12e5a214c9288f9180ea1cc26c0d2710b352f4e3fc93650d123c8c9bc4bc186322dea3c6c14b09b514ae6c08dd080eb1fc4b96852b00ea024415f878d27320624bed478d8a5601d404882bf10a6190c92a97670c7a182430e87fd0dca563414a925124aa1ff415a97db00d64b64b528e3d0a322f04349878c978349445e08f911b2e0c6c7144bc1902e2f4c5e08bd0ad4b05a49a64bc197820e14b529728af37053c1aa4f91863a0c5c1318d871b7e3e4465e575182d20d62b7dccd92df30c6c65856bd8ff21ff48dcc3312f5a0f5a03ac8530c8601d43f896f9237159feb5e8674a697391418d8da2a373190c8dc975117ad46e632187f126965bea8b8c339069d3e461f1872f070a01525ecc8772f3501d629588530ffa190c92a958d00ea214c3218cc724a214ac5ec8389070e3604ab14bd98c86331c372851f0fa74374a1991ae80eb214c321925124aa14ac3fe958d0c86331c372863d0c1218743e982e90cb21ac45ec851f0d2a1ff47c8807517a645c4996843b2fb646e48a782f92cfd1f4e6638bd90a3e4954304861d0ff21a543c687892fa21f4ac03d2552b1b5d5406880df2c5d2eee5dd8bc1b00e2f025e1cbc32b1a2f661c4838717752f0e5ec8b7507062f0a6c0c31b1b016036408963ab01715a42405283903220545eb478d900a1fe440187f10ffa0bb43ea82890e22587433192828f13331c3c497e317ae2dfc5dd878d17b5602618b8d86b00f0c645d157ff8ff21fc43ea57e3afc20c6496f8b868a57038429547d38fa60bb2bf0cbb70632301a3e9c2892b5225bc2ec452b8c8614ac91b852b0fe21f4c23f85a08fa714ac3e987f12df35f2cb7c87f1062e5bc46d457cb8fe20c7418d97ca8fa71f4c42992510a56495430483ab198e147431e975113b62fbc5fc974b2fa21ac2ba8c7f12f1a4d2e3f883192de22eaa3e9c52b2696214c92892550702182430e87f90fe20eac1c98cc704ba5f8418d831719b22bac6e8863d0fa6203472287d505da1c44ba847d382fe2bac304861d0ff259bc927898913020be443b88c1119e06b4b74814f064e38a43e98e45288237e41ea83570cc61c4c2ec57e184ba214c92897e11b3e361c65e872f00aa0f8c6df87d31b515f863f8831d2f975bc46cb534b90a614ac3f8934b2796331a9a5c85324a214ac30e819907020e4c9a597e117ae2f045c397cb0e5e01541f18c070fa62fbabf0c7f106325e36b788bd0a69706643c487d317551e265d38bb316f62e8c5db97e30e5e0f8c02a452b874a1e2436586090cb21ac442987fd24a21b9429585190a3e331ca558e3d924e2f4e5e98bac8a571b2c15e83810a56601a372ce3d269514ae36592550c12196435885f10cd6187434a82610a561b94493976f2f1a0c5c575974b1c515e3654a974b1b515dbe25996d8924f5f8418d83171c651b9640b826125221cb408b976f0edd14ae36586090cb21ac430e86952ffe0fc403a8bd30a0b10ec2264075902e09842bf92910e5a0604282876f131226044a4892710ee22242cc8507035a14ac3728053029e04ccbc68074afff2e9c5bd92df0d262eda71ece3d063a6022bf0cd99063a36c29a5d7ff17fd2f4e5e9831917f138f671e83171b6d4946bf092511c860c5c6de5251a4a24d2abf0d7e11809601e1d58cc7b00e331c5b3831916c1602618d8d9cb00f31845b983171875601661c8c8906362dc2c01c56109ba13aac00d801063a0c6c6ce851f1b416006bf0851f2fff2ec418c8bd4afc349445ec574b8ffa5d2cb0e57d385da103405582352fc11e2615e87889b67146c6d94daf8a3e14746d74bfb83322feabdfc14109cd1e26bdf97d30f120b0abdfc3a50572214c32192550c7a5efc17682890cc602acbea86b10bb20ce4bf0823f0482077cbfe80df00595ff621f806caff708dc1be57f98d8a269abfbc163042d5c4e3fc87fd2e250c160778304afeb032cbb857f3af120e144f957f1901a3902b86caf107062aca429c08f2f8107c649097e902fe07c471e8cfb2e1a3a7a0f8c17f0e5e0fbc2bf826129fa5b2c4398875118222244a295050b321ebc7228d031b7e5a8c17e81f110a54f362ab93cc9dc70cc477154e9a9d22372bf7c81d08055fb605997d4af9b0984b6557c3808600fc84e57b99032100abdbccd71bee0f847204e0187ba3802b56c14102ed3a56b568e952f72322274ac51f0a3a3a4271dd7c31d2a5edc71d97b98a3231f274ad7c32f723a54be657c3af865edc71d851918ba0c6461b57b78a3e1474bdb57c3af725f3428d97c2aea720143fc88030fe20b0c17682872ea55fae3088446a3db47bc36091ecafd337446f68cc525be379abf3c0f70949248640b88191c79141639689210a095f962f7958480ab206402a57e38632097c12c8c0aafc31fe41eb97d480eb01d401a803321055f7eab197cd2de7311c1c28c60aac75bccab1569390325a4abcac33b2f295f762f49430afb7019cbd957d9898e144a91fd23f0d8a1b0c92557d784ce096c1308c0eac5f58bca8657d58cc60b9abe6d7cd191d5f4e16182c907265ecabe8c66305d95f3e7228cd907c237e2be6cc63063230f2be5c25904be305c18c8c0a9c773224be58c5e99bb33742a98e3aaf970c6461c53658e224d92be4d62f25ad1f7eb9a87deaf8f))) (q (ReplayFast.packedGroup 6 0x4022babc5e90521581e2f3910a99ff33fcb035753870e372aba4ce2b2e8b5e8c62d5607afae5f12927d607249e0e246224ccfae8a333ab06c1d30aa65832718ce310a3a317aba2d7f307125e22b93c13f02ed39d673a851b18ed5c3638c8782adaf119425256d58fc60f32a21d4432f5e31caae9c3932eaa574aadfc3932eaa0654b61972b2b7d5b3e20d8450ad7b106c2264e0d85ae032c1774cffafae097c12c8c14999733fc1ef83e3199533fe70683dd19fd5a9606c8484ad47052c275558d85aa076c1ec54e985aa0ce49be54df8f22074c2aa8536a9ab0364b0a542585aa0bb29d8c6ad27621c44ba953b18ff21fc43ea8f230e224cc2707cd0107ba383a975d44925d65102927d6071bd1384e06c82f4999f5c3450a41f183e20f7c1f18cce83e334141ee8e1280eb52a434588530fe207c4a1280750ffa0e7cbaa925529525c9cb18971a867f1844b6a4075867e07c403a83ab01220afcbd9801d2faa0baa19fc8530fe207c4a129255295219643fe94d5073e4ec4a0f833f2eaa493aa6ac8530fe207c4a129255295201d43fc83ab29aa50dcb18809106724c841eb54d587565a923b8c7712e890b1e32182c697b72df45ed4805900a200c33182e72fda02bc128534bb00e0c749a554a980ea0bd2a32d59f0909513e28b8ae083e3505c0f8543785120baa9dcc05905354c36acf82ee8ea352a44a041f183e2498c3a84bd98c3a59ba3a8c1f12f2e1d42493c1812d9e53ea3a8c7f103e24e7c5ec885300ea494466386e5124e601c28f825d0ff21a5417a82eb0cd64c34bf6959f27720e246fc87510a9e15442a58e388ea31e4c40b857f0b3225044a1954712da1d443de53b983e201d417a865905d6214c3f8939f0dca49446638bd9124e4c34acf97ed0512601c28f825d24aa1ff49dc852b072650dc92e837d2e56493aa1bc8530fe207c49cf807524a2331c5ec86e5124e15dcbf053b9902e1fe434a93b90b32153c2a8821d0a9605cc73c53b98e5e0fbc40b857f128a25044a689851112551c472876b1bf21ec449d530d83e201d4175828905ea214c3f8939f198e494428f8bd904ba49543fc81db12de5d6c1eb96310a565f7c193817f289e5ba408b94d4924f1fc49cf831d2696097425993b912820c6c18e851f102e15fc3f8939f0ff21a5417a866b0cb25dbc30e944f0a565d6c6c595470e5a5b5c49352638ff21fc42bc952497b3214c0f880750fe24e7c5ec524f854a1a442ec4bd997b21e245f74bd9af221e260b9975683e31fc4b9681f100ea214c92a8bd910a6331c3c481f110a6494403a83932d7a493cc0392632df637e4714885324a209744068d9f286e23544a492832e921b92941c80d0a3e4c32931c3932d7a097492a87fd07120c5c65e8d9107c636a44c988dd119e59449318327029e4a0a927c31d26965becadc885300ea494440a825d07265af418e831b1b160f84ba4924ea5074abc1bd8e3d02f2160ca6f478990a649540f880750f122f663fe839305ea0bacbaa96bd0cb21a3c1738015004a6024bf496308f13214c66381f12ece214cbed925125060e4cb5e8b7d0f122f5c5c38bb317960e244c994eb286d1e2642983932d7a2df4bed9251250601d43f88bd928ca493c3c483892f1951965e08b7ea86f07443c983ed0d2a1ff4b289441064e0bec957837b1c7a05e42c1872d27651e263fe885300ea49441c996bd0f124a0cbed8b7d17b2493c3f8978ca4c71ff41c997552ca2510419382cb06f20d5417782a50e4a1c4c32c85d88f132f643c98b7d2fb64a0c4c9878911c2237446f82cb10ea233c4b682ef2ca219ac19387bf255e0dec37f8e3d02f20d5428e814f0359493e37298010aae4f342cc866b12820bbc467946497b3495c5e24b7d96fa2dfc1f08bc49777498ca2047898632264c92b94e916f507c60f88bbb0f1248dc9274789a46e5f2a02ac72f070e015430e87889777214c0f892372fa11e260bf8387286e5a8a0f8c7f12e5a1e24b52838100ea0bd4429869524a21b9466397d70a56205c28f944f17b21b145dd869303e12eee372851f0d2656323c4c07505d60a2417a865910a61fc434a861d0c1217c4b96925124aa1b9466397d7102e176428f852b070e05fcb3789891302252443b88c1277253f40d696e9022e053c19387890e220d5a295c52b17753e4640c97f096fb0f7c1f18b7c80eb3e4403a524f8fe25bc4bf04bd982fe493cb37829513122f64161580987265bb415285d92fd30cd4b8357db84be09545bf407590a601d4bf497dab00f4d2c18b8dbeafd31fc4b9686e52de25f8eadc97e19c520c5c6d457db8fe25cb442980750dca5f463f896f12f5b2f445f78319175550dea1b9542af232eac18c8bd099ab154466a5707869e0d4438981768faf099c2ce40759f22214c3eb80752f221fc4a129706af230eac3eb5767afc22f6a3ebc7f12e5a1f5aba9c6592e531a3c2ec47d78fae214c03a97078ffa601cb52c2c90582017cbd947d781c21f5a938c96d0f791f5e1c997070d2a214c03a92712d4a0e0492a8cc70fae14ae295831d30115c1e1c9869510a601d493896a50702331c92a8bbb0faf1cbc0bf82610d265e443eb8f230dfe5d4c03796caad4b331cb52839303e30e0428f858f2e0e513c08b84b303e15c1e295831d2fd15a961c98cc70a3e0e04ac6878917761b14a27558d97ae) (q (ReplayFast.packedGroup 6 0x15a421d98a6961f16142c087ef0ffa168433a8239161e2284c52c5691c952c3e71787ef0cea08dc288841b0b421d0c39f845b0ad22c3ac38d47108052c3e2c098a7161e628a9cbd3970da538be2c198710b026294c558e6f105e3a3491b8e2f0ad2168c13c831d17e962ae2c085832de239bac38d8a50b0a1604c38843b3156392ac56c8250ade16822b5c8250ad562ae2c298a530e210ec2c094bf04f22f8491b8e192de220bc72fc31d1cbd61c6c3894bf046e14543f796f0b0e316142c09871046e08e428a87fd0952392ac38c6750fde1fc428a9871314d62a62c285810b0608dc11c93631ca610f435584a8b14f16142c08e4ab14b15fc2c08b350b0a39742c18e8b083e116c48a8e772e9612a4123954f265a1ff439f84a33147119c2ec58a1894612943fe989b848e145aa50c4a3094a1fe4a50542783ce509ac4cc56116255c4eb8984a28f3f1e7c3d185d8b0331a8c45057a781ee12a27e5c019005205da7d7c0152f4d3d2e305873f0bb13cfe3da86709e3716142c1857f1cb261a472a4edd8cba1762496c92b12e924562c285810b0615fc745843b1cb9244617b958690b3032442c490d803e05da22dc9111e7e243422d84791f5d116e78d85f108b63f4a486c9111e7e16142bf8fd9122a24b448698a0925b23d4c4d847b1f5d245679f8fd91dba3c6c08985850afe12dc48a8897277d244679f8f4b12223f4c2f88fd91f961ed42c2857f0d86606425a49119e7e3d2c2c285830afe3f143ac8521125a2444c4c445b8b0a16042bf86c5096a243448988f512ba116c2d995de9e7f3cfc7a585db31463cd42c1857f0eb21084ae88520b1473cfcc42c6c531093cfe2ed8f3f0b0a15fcc518420a6b713849ad4ecf89c23b3ac51c8eb121e628636184b49e7f50cc79f85f11e89627e08f9626b13b02b40164fdf815600b27a5cf4b1fbd626e2c285810c9e116ac4cc6c50969625e0a0802cb12b20bc2d04f4ba8663d2ac42c5850afe6212c49c6e9065962464138408b11f20ac2d2588d9036166a9f2c26727c9508e33d9422b11707b42d1588984ea168ac43c7f10951494e92982b4aa9f1d0c28a54d38bda553a37bc1d129a65102379c6f70de62022c42c8a530fe12d2b5cd6b90641620e30782b2b10312ecc3fc91111d961f637686eb101159063cf96408d9b18fc3664f9582c605c49c74f939f2a3e4c128587b8e721cdc2ec57298cfa5ca2c3cc645075a0b229e2c82d07524f123b7c72d0a3a1dba2b5c56b0b4161de39d877eb0eb1cecc39c43b265a61c612384a8a7ab18fc9ea529b9ed24a6c7a156e583021474b72586f8c6261bac35c81b30d561be31c92e2b0db10eca76586b84ca12cc2ce407b8e76145203cc07b000201e2c34c82b0b41618ec318d15173a0c5c6a357adafc65eb2c33c65d08ed619630a8808b0c7618c18e83191715618e685831b17216186a9f802d271e017c189585f9a922e7c18e8d78b0bb0a1c18a573f80fe5cfa9f4c4ef27d213a2c2dc6991111218e131811b10c6100ac2cc5712c6d615e11c824101aa599cbfb817101e561561d393c4b0a70ea420458518ff21fb4367584f8c5e18dc971584d8e46612e2ba87dab0930ebca0258478ff21fb436949a19342252ac22c275308720ac33a415b8c8220a436a415582b600140aa58418be2171c32d92f90c8d60fec1f881d063a2e845c78b7d27bd60fe6a597b71a5a203c9ef583d992a329c18c8c9ab05b5edc64cc3df1931388620d982c9bdf02dcacf950b005933466688def07c23882bdbcc9b1a960f846964d0387be340a665cccb2f6d607e184981eb077206c4088e449c6f335c72085551c6d60e66bb8555194960de68b83191a915f862f797e0afa30854be856078cd6581a7c8c8171f215f6e12e97daaedb1cfcbb64921902a2482c1ac8272e595cae3a0972aae731d04b9c56e9870e5ba2a3bc7a728ed5c8e39f9722a8531a74a145833806e5922c18c82b2a3d5df63a0977c92df1e844b756c38e8e5b0ab4bc6192d2d52b60c794ac8a5b1604296547d8b0251f2443c285110d4c06099930082f705fc0bd582f883a5a92c16c6110bb160ae40b85989ceb39d47405829b052282428e8b28b053147c28c8a00b04f15040f457a9af524a92a74d4e9266160968ea943321e1608e6ba8d650a3a30a2c10c43b299d5b7eb6f8e7eaa9b5534384581f80be184ac0ec23f0a913fbe7f788e8b0370104021907ea7c317ac02093e0b033243c4b1867090af243c42b5817870a3482c0ac1d303a234cac09c0f50241604616a83d8adbf5b7c63a4e319c6238fabd7d7af1a89603e6158c210632306a6b4cd1d1a0e0c646934c279ad230b428c8c269ad3147c6b446c990361b242cd5809984a358428f8d5cab33351469283851ae9028e0519598af470064bd153e1a7c210a2c03d2d105195fb6bf683b8b00304cc21357f386b25c9c1a857f186b25fb61b68356a49b178c92657e9803e0acabf0c5e70bc244fabefc5e30bd217bc91946138c260ac2bebc03726f53c8e3478f22afa3012427096acaf971b7438357c59a6e0f7465357af9ae60c646894a5594de292c18c8a54af4700a4145817706ad5e460a281e8af131c84bc4578d8ff21fc43ea8f232f131c449bc56a7ad4e35e20d1d08303464372bb7d26b03954bd64c7803725e95d6e020937a8f1b1bec3c65009807e) (ReplayFast.packedGroup 6 0x116c37f87e50b0a089c3f085831c2e396c63483e31c9215642d08f1b105e0e247458e568cc308c4222845b0b0a160c33086ed0dde260472485592dea168a4c1c55f2c6d260622d86eb0dde1bb41188513047e5dda330c231088a116c2c285830cc2260457d84c315ed26062c1858508b611141188661083e11d411a855d0f3e17644c0855929e51576412855d0b41260622d82310e4e20acb7b466188ea08d433086d70ab21c9cc538e488daf15243f685a08cc3157436b44758cea168cc2187cf0ab21c9a118c5830afe16142228e5508b6398c5f18231088226246718443089262bc2c285810afe39745808aff0f3e160c72a87e5044e1f843308c6b0e2611d2330c4c316022bfc37f818b264e1cec73286610a92153c2728563038a07247338273070238bc70d466183ca058499244758afe161457f8b010bb2160c72a85811cba130c9528dd50c3a1e7c37f87e50fc211d43308e65211e26044c188c112da5ba41938ea503ce3d146ff872302ea399c27483e10a9e1f02752cb0115fe1e7c2a6854926be153c2b183db1cce37fc1f087c08cc3130c2be873b0ef65384752823f253219842a649898b0a15fc22289891c993d160f298b89313160c2bf8585088a39542c08e5d098608c42218b0115fe114c4c481e503c200b4023943c9313160c2bf8585088a39542c08e5d0986398c5808aff046211043cf978e90ef0114c4e42318afe11142c285831caa116c11886ef0dd6143a23ac381070e0e0c7fe8e651c361cec4168786846315fc22285851cc62c0457f85831caa160472e845b089611347ec823103164b64044809100f61fbc3fe84750c8e4e5c3934231888a16142c0857f1cba112c226806f0b063954a678dd50c3a116c37f822704621f846358ffd1e8a1cec732908f131221dc72681ab0986053ca1ec56109d13d162c2857f0b0639542c08f451cb93ff61c398b29fb316142bf85831caa160472e87431e8b53dc7264be3888a16142c0857f1cba159c5f14ed984d207125f1c0e108b611142c285810afe39742458be31bfe08743d381dd06960f5a5f1c57f0b0a11142c08e5d03ba086ca9d826d17c6386c76c86931ccd3b661ef81131db13a3e3cf84710a95398e22d85f50be6398c7fe8fd9310a3d12731c6c3088a116c2fa85f30b0a15fc3688e6288df52cc3e04445888a2f7c747846f088a160c2bf94b90ac239c2747d61b08dd3a2e36195db2f7138be1f18b34965315a4c444b2584ee101a237c4450b02160c2bf846f17be3a2a237c583088a20bc2c08b291d1a1b0c22d846f0bea17ccc61446f8b0616045928b27088a2094717874b08de1fc422d8727297e15a4c5498a3311538be2228b290b02160c2bf8e8b10563a3a594cbdf08892c3e13c85a288df2c3c2378b28966b1f04a1e97b89653160c2c0845b0e2639ba237c44508b61bbc3f887ef087611ba587c45b0dde11143f887ed08ca128c25088a088df626c254444588b62ca422286ef08de10ecc50446f88b61114c6385810afe11943898e76888b2ca422d84450be651d2222cb29166a11bc58798c70afa15fcc4c844488df107c20e841b2e251116b0e84451c5e1e7c2ec846f11420934c398808966b2c3c59498c708b616042bf98c51ced2c3e594843b0b0215fcc6394a11cee2ca4b9198c7165252842c0857f2c8252dc59a8b372c3a12a41238467161d5906c5b845aa96f631c2bf858129422cd459b8b2908b652dcb2098a109461bbcb0e564188762ca2a5bd4b708b55286594846508765282a5bc5f509012ca6c6498c70afe160c7388b2916561604745845b319a590423284810bea5874a5b98cab19b16042bf85831d1611942c0857f0b063a2c21e94a0b1971e7c2ec846f0a956326c6385830afe39c42c085611d15631e2d08569318e16042c1961b1cdd631e33a823704724fc2c62c4df1229630e3628ffcb183119424058bf8dda1bbcb1c58bd83ce1e9c1eb532d8e764cb2c5bc5f3089562c611c8674b0e71fdc28584a09dbb17142eb8726962717cc3934915887662aa2a1c41d314511c620e85f51db9116e48a84712dee2c4c238891508b616143f787ed2e6a150cb4798730b4608d411b854b0a924d8c2678af7316d61ce48a855b08e15a3e2ac94e1046e168a5efc7f10fde61ca222c5c90b9a11147174b1388e248dc48a85850b06150c7248e170ab216842d1882f04f2395c18e8bde8a8711c4b0d891488e35a3c48a85830afe11c42a1843b316239c22a1c4712d1e160c2bf98ab1ce262c448a4471ad1e245422d857d0b0615fc20f98bd089a2c4c5948e7109961324b0e84a3095211c42a1853d047209349e184eeb17b107cb47891508b6160c2bf843b087a2ca4738879f099258742ec846f114209042b0854a9627133c2618b131c5d62ee3f884a2a95710eca5587fd094562e60f0802cb16f11ac2ec568f8afe161448a968f1c9962d61d78782b167354c3228e64ad1f15fc2c285832d1e3952c58c56109cd62be2c2857f1c9911d6261972329ee14443fb8743047e49bc2ec84750a995e8623597a09c5f587425184a908de091c587d54f0bb1128612084a10a9924562c285810b0615fc7178b0f1d16397448a98ab8a22143c12387fd09512c3e2c18581161e38bc737856909cd629ec21873b2ee92c3e58798a6a87f50fc20158a79c5e144c11b85a30a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x12de063985d096e1d94421d43321b112de063844928664492063c4490d8a031c87094332365031e36186c530ba11243ae8ec7220e48d49199495245a164422486c30d8a48cc06384b102260c6c833847d241e0ba48bf80a3108622d2063c4490d8a1b0c9199495245a12dc907847d20ce00ec146889510ba031c8ec44b788921b143619233292a17d422a8483096e0a346fa828f213e16b42d7834b23b24644756cead05d245fa25bc4490d861b14919888d112a228c48984b7091a106c33f82e923b245fc45a932306520bdc1de915b2d2e561c8c8938b032a0dd4ae9549588fe11e4833920f022600ec04e95689d8f61743ae86c508921d2cc46943322821a4ca1984490d8a525403095ab007a0104824908508fa0d2c88e90f5219e00f482482e9218a195c1de93232ace229c2d78ec6b12f58f4c3055ab8d8a44e42c885f5084623a447988f510be22ccc4b87133132120c88e95ab0962028c17490c4ab57106c33f82e921ea4314ad590b5050e18642ec589988fa412408980c303f643d2c4bc8eb121e23a448b85f52c2e1c9c86785c90dde44b42949551223a13c423e84472092123408984b6a92b50cc23c911d08fe4124089803d292a108a076c4df09ca44b4842804101da3be2c46d4332cd1622e01e809b0182215442f88a311e60b44c42c5ad085161ceb4b926727ae4abc9c5531ba6360552c2ec4492fdf5fbc89086c522655fbebf786c530a750cc91357efa8664852bd8c4af18d95e66615851f1ae55e461c89538af1f05840e357778a3a060496496e4ae8f60c4c228092ae471a8cbf5571381ea0c4ab85c73b0a255bee0e99472a75f096c2a9859a92af09e4a5f4401905218fc9dd4363888a61da121c3f904ea255c05a941930b2090a0c4c1892d3d0d869d78154863f1d1cb85409985b24b4a04bd3bf112222bc44a885d111a49dc2f4803b02261b0c11180c106460c9418f800b012e026417f8259080216cc326829b06c20d8c9d955b3835256cab5fc0512afd2e965d2938aad130bdcb25564185664d040318310827304e444256158dba534aaedc395069d554e13a8189073e554aae0c17f2b825ba2a9dc3b12a7153de0e883e10405081e2aa8206a8e7096c2a9988d28e614daa79cba1063a352a13dccfb170e32f413d83172df52ff65fe83171c7153a62f482f90d865afaa6cc0e104353cce09094331e65397e1c48e5ea9ab0954b4454b9934261f2a30c58b28c152de1c882b2a967323ca0b8c2ca9431a2ca49c0e105e950f62619798a72f20bc939c68b0da53c8e07a9615105e37cc23f86d28a8f03d4a6a44cb9e4653a20f0c1e10996151a121c2450486090411f82350cea168c3f7855b2f22144a7fed563191d3f762f796549fb3011cc4b4fd787de05fc4334fd1b07e266c47297ef1a962e4469694d91a893f3611f83d69f6b1d0419a837e9f5b166ca3985389f370ea478c4f81905a0ecc2044c11982231dc7b9c82d30a53c6e40b97b0982330446124f19906210226e2c4af289131ce3d0974698230e9478c8b6b1e36304498b8c73102e624463c85572e5a20c463a84b32616250c4b68f73189a0f8497593df059637127b9cf1916d651ac18d8c349e3309dc78c4f6b8722101a79dc3a5080d3c6e1368f19880e0e946124ef1873a3b6e39e87869d8704dcc494ebf8bc60a3a758c6330c761762752c7f707ad3a2e24198670915398e76e83509cbf0e1c6e64e5d8f1a552c1a84e2f8bde178c8d94e19a926030a66fc5c70b7e191a660c5cb0b86191a5f1c5cd0b8a191a5f0c28930b92e9695292669233533cb4b96c28dc70fe441786a510111906320882907421e1a2d8c33306ed0fd60ec8216859b02440e4412182420b3417640c5807207d4062431f8bd23c0c9df42cd9e3204847eb83f907ea567c7d6864f1f6a3ea2090c1210dc60ba476d8f1900760a3444a885d07ea0fe4371959f1f5a027476141219e323e6c1fa83f907e60b347b5959f0cbe0ba47d682e71db6027401d831f02423e041fe85b11b150c7e01d83f504760fe41f98ef126ce07d41468cb1195e0f7c18f8cc1063a1a2465e4121868e3dcc76d803b051a223493b812b123204841a686df1fb9246601d85b1851a246418fc891115e225442e831f07ba02fa090cedb109a0fd4126823b07f23424197800d2c523f4415e8ebf0242043c5d242cd909a3c641fa83f707f20b2c17580bb0b6202847b983bd1afe0d747c0834d1fba17b436f828f111a228c09588bf05992bee940893e8fcb1f9479d4af78176122a4c4c705033619ba4c0d27302ad1f96a198fcc8fc31b74260470d83c20532330ceb10521157e01f94568abb0774137855f0431116e11b840e888b1c6c38685d88463615c99c4227846211142c28581044e629422d447583164d8222dc585088a160411892371c32168c2d08279105e397c5f042278462116c23a85c30b8a17d42f9855d0cc208d411b82750fc2168436b87ef0fda152c11384d10a2a122c229844310ed1f862ad82308cc31984118455d84621574330c55b0b45157622285850462260c11a855d0dae156466f455d8b0608c44c184450b0a3384268855b08b611d42f982310896114c03085f50b8a170c2d087ed0a9621dc24544758462260c222845b0b0a160c33085c908ea08dc13a855d26c633822aed363044f08c42ae9237088a) (q (ReplayFast.packedGroup 6 0x16842d1832b06bf1fbcbba4003825e50cc001432b8dde11c2169cb91070a2e3214dd23d2cba458a076d2371ae5031617a80ab05d9000e06380ed0eca43c41fe829b0c0242c400180c5292a5a5a062c00301da1d9414d860121620a1c2da875b226e0314841834b219a011c7988f35224243c41fe80c708921d2c030842b0836023c19082f700ea561c1ad92af2b5e44ac09b832d116e23241c582d3005a543409e81630fde1fdc36a840907ae38cc5eb8df92fb65b9408683bf1252060443342d381da1d943ad9137018a420c1a590cd05361804858874b018e43c41fe800306420bdcac3835b0b6a4abcad7912b026e0cb445e88f1271601d4143812f0bc2018420d802501f610a4450803d10ee411a001c0ed0eca0a6c30090b10bf616d42d9875b226e0314841834b219a43c43b08755025e178445588b1025623c4169832d06be0d6c001958685a703b409785e1000a10a2001c8ab122e04ac1438f311e6a4484030842b08360cbc1e083bf077a222c4a790c1124a0c1c9728003223602dc7ec84bf2255000e45888f1115623d47988f371e6a3ccc2148003007a117c823849325ba094c119429b81da1d943ad9137018a420c1a590f107fa04bc2f080c70c4a25544af812b11660a6c169835b2ad10b4e86683fd06420bdcac392af2b5e3b0c895429b81da031c09785e10c4a2574478895524ee1d943ad9137018a420c1a590cd21620d747b1829a833f23ac476819d90762594b328624818b03b43b290f1018e04bc0768765018a01040a785e122420d3c0ce9047022607d470c419d851601042f0806108360114016812d02960ccc895842911d223cc475891710e220ec0ac862503f216d43009131097e42c42789587271611ec94240c587fa04bc02080ed0ec21d543b285e1018e025421488e911e623ac45188cd10be22cc41d80c50c4a16cc30085fb208e02ac0cf82271e62430485882d32b560c941e1838b0232067445f42fb85ee5a5a0cfc0ed0eca4482076c4492266067c224875d01da0d2c8a040ed889242140cf812f018e1d2c0d3844906b243d417d86f107fa44e407683c52b6a54e43688e28833f11240cf90ce85f707e498d88e6833f11240cf90f485cb010409881a717ed067e0cf835083cb044c839419f869e011c1fe80c708921d2c030841b2266067c143861903ca0244195912d05f60d6c1c39587078a1c9438981650bb24cc4016938f05ca0c421e2cc1118b50cae271954b2d5a4cdc4c1974485f71ba409b9893117a22dc48e88c9097e14741c541e58c320a1c2249133008e252c030841b2d2e61cc9338309255e129c05b802d2a1a05940af87ef2886547c049419f87fa0b0485a835d033e5b0c1bc93772d3606863f787fd0da9067e6628d1c825f11240979107089204bc8ec8449025e46cc913875d246a4864063874b07fa067c8c8834f03ca488427181a10512523476e8a6b0d120bb20f2c3fd0dd204dc0f283250226419c17d888d02560cb41ae95ab22b50bee146828f0b5a3ab4bef41e5826e1ba445588ad0256223c197828d051e0ef401d97df22fe0ba483341a188924864030841b0dde138c7ec95af2a96079422092af034222b4447828f0bb65f7cada8e8e83430c8419282f70226561c833915b0156565c8bf419f87fa1124913875d246a4864030841b05160d2c84f803f034e37d444a8893112221bc46588af1df20e2c19292212b56044c0a5915b20ce565c0228fdf22fd04be063874b096e46bc8d5875f0eb21d4c8db832b06964654869908d007e37d47d08895112216cc2da8965260246b409785f52af646d2097cdf51122259444688a3235600fc7d085f9089238bc378828b083617646f6812f22de4c8c95e91a90cba46d2097d1ab0de200fc7d085f91bea22444b2828b083617646f68601229a2254437888d114617ec2d984491c5e0c9c7bf8f83235e0eecab7819f22d20f141e1894f257a46d423891a9116a0bec0978155034208ca6f6d35f0cbe46a496091b4917f0f1416882fb2765067e0fc83e1236219b426f95b5236904be0cf812f2be10cae25b90d3089238bc6f68619052a0a1c8c391af0eb246dc3af91ab018e106c1a79195051e2234448888f114604ac48b88af12ca20ecaef85b30b6a17ec45f916f1f82413c089957b064a0c8c8da82f70bea197cb4b95870bb2023c1ad87130e222fcc1ef832a917f0ef445f82d29f83011c7c18061083602ac0168fd9025a46b4196832f07825334aa84ded896e46ac224914d0c02434c7178ef52bbd0fd6030841b03b2599c1fa8269012512de3b284b722053316c488409080e4cdc3f68831046a33141eb8dc707c237b2239c473114112de3b2875b24563f147e092150ec21d54063844900c2106c2f184b7231e0a2c1a591d52f8642741fe893f1f425ae44468893112218042fd82f71146232c45791592d2e561c19295ab01160ccc08c8113021a0e2c0169065033a21dc055920d22fa570c99144b78bc61d943ad922b242a106c193828f096e2234448888f243e04ac457883b0dde577c2fc85b50c02456414395ab065a04c484e84e32b5e4abc6f094230da156ae1ad83852ad3561ca4ac2f706413b1e14789119122223c4b2883b2bbe16ccabd44b7826e0a3c4468891025622bcc49835b070a0d74190891122b1031e224985d018e12dc90c87652355) (ReplayFast.packedGroup 6 0x57c0e35073a0e642963f78408a0e70184933906920e60054bc88092a0e741a44c180610c324bf49339697050e106c049802d24da09cc97081c6a0d348dc1f9841b010a023c13b96770fde1fc43f9882d20d20a1cb4b926701ea4c449f6963d2da2088a834c08f010a023422486d10836025c0128029285641a491f91c1184e063c2898141214a069c0638c2ca0d3023c3268d791ae6349c28f83870fa541566b98d5f2a3e131c827c7ef0a25412e3728cc70a3638f281fc73d28553fde089846e9fbf08e40e34901862624043fe93272fd53f4e18e8d3e9f9f0fe407c80b504a13f1682e91e923aa47cc25c85e130fe59527e0d2a5097a097cb5a8d5f11c613bca4c88db0a9e528c6b74fa1a3f647b27c1c381072e60c46b497af02fe098428d87331eff57cc0d84f639ace344418c8d40984f309cc114f3981263cd61d398629e6324a4c314eb79a220c6c5cb4ead9a2e0c6c5cf4e97831e144a747cd3f0632343a746c8271e7134760148025002e5082482d1ab0226413a3f0ceb70c551936047808d185504be04b8025025a10ac746812f022634748849103215a1804312895512ba257c4ac891710ba244c4598965018612ec25c83250646557c96086710aae164c24683e32c5a192432690fd220a241423b896d0a4e14f43e087e1220134762108d1d11d642dc41d965c9d1b43fc8578877884218049d2412f825e108488490ad207e1804312895912ca21dc88286710f76439a43bc62512b2259443b4e19818e35e243bd2c108f643f2097c8eb10761894300819f216d025e04b812f0bc221dc3628e19033e108270cc09710ee1b1409785e11c3242dc300862512ba23c4b2a904b0446431c17c96629c33025cabe812e90ef025c09785e110ee557489348778bc21b04abe90af0c0218944aa895d114649dc4788877217e088cb2a90429bdb1804a2b4d1d8d8217840cf9654998b185439d8446825f025c097915d243618046629181044641a48848cf5abbe5154af74cc5812e04bc8ae86012436112417c91092fbe577c62dc95512be49dc44b92810521088e1448061083601147ef412f825e025c36085dd08921b4485686010c4a25744ac891312ca316c14490ff2206088c96090fc98b7025c360812f215a1774300862512aa228c93b90bd10ef0be4328962900160b42111d0ff00c2106c43b903f257a19bc08990bd0c9212ec25c80b70b221234016910508ee022c2b08d5e825f025c36085dd025e0674148412f812e1b042ee803f051e223c41d862b0c4a04bc3009159210e1d641a6915e833b22440ce888e812f11242158b192fbe316ca18921922b63f3c7e9923320ce044c361809700764efc111889511224a8448988af12ca12e419183250ce258b4bc196b698b7112458c806108360114662802d0512316a662c0ab18b72ff490c915b246653a48bf4bfdafbe50c20f2c1e524792c6622486d100c2106c8839669227e5f8421088ed12ca19bc95e8bfd0c9e43140428b1922392ff6224912500c2106c33792bd0c9e431488e8289016e21dc01690490116044c5ce4b19851202dc0164983808a0bd2494c3a72a71247620d830f27ae0c3404c87fd2fd6134c9c746d590525e1436a48cd8fde0dfa464c03d2b4d22fe2da8704916f3fdc19748b18bd64e8204cc5cf0131210e23c84e68ebf106c22097210bb11d5611c8312818f031c09780030ebe1d54044808d012201843508b9d108654e4c31484391621fc43578d5510864f2c6b94843895e210a458c41b1bfa057c0c29361038e35cc11c85190626359c93388ad86664aba455d617069d1d5622487548ec35a545ff475f8d4209ec001812f018e112420d875f291a0b0430c874b2866437487084b72d22178438987250bb2108433f819f21c51d7e350827b000604bc06384492f321d568e1957d21b9134e20d8441031e144c26985d88ea71804b2f46a188921cc21e1d80309dd09ee224806104f61b443f485a9105e08dc36a87fd0cb21a84b9194170d0a144c0499733008e4dd4b26427b800604bc13d943321b909ee063812f00060f0c3a98449286643842248061008a153c2d1811f0126523411c85a1104a1fc43f79637246e163c20d85e1084223a447588ed11ea20ec48789650c4a16cc86c84bb058209ecb1795870cde0c4417490e284f70254056963d21ae09eca7a934a8ea7031c0978003078611243a7943321c21784210819f08fe438a3a7d43321bd12de870875921c90f0e224806f0786163ca5f85692de208e413c848309161fbc3f8874f096e471c82a91bd0bc2044cc4084208e9f15ac91b8c0719224d2c28e83111d2e10ec05b874e896f5bc43f894bf04f208e4129856d246e10ac25b84f12eee305c6638555062632149fa938a896f163c91b856d297e09e4b7887f1096e1fbc11c874f0876119467a85551d191d3e91b98672d1e4e2c1898e3c896f08e405b846d062209ec2aa8bfd1b690f0e91b8e2918ea147412f98ad1ce63a1c220843b1c9e0f0c25b854f0906122cb1b85a10b4633b43f787f1046e08e413c85550a265eb473c86910622133c9af44b7896e471c3ac91c8896f161440c83eb0ae2156c6768e7907c65adc3c888e311ca2cd446d874f0eb24c744a98491237d0f0ec568e87246e38a440c8b190dfe0f0c2a785710ab633b473c83e30f222cd21e1c4830916))) (q (ReplayFast.packedGroup 6 0x242c2a7886515ee046a68ec003074a3472721d137286248aa68ec4490da2023c1f3864d0742000c0cf8097004a0e0438a806100de14ac71e817f0876040c68e86e51dea06c443988c11c860eb4928872f2dd25b2c19386ff1efe3364825cb87062e32f27bfc16306ad390e3728ef503d609f47214ef5831e147c77a92509c8707ac372818f0b163ccc0d894bb028a4a1c43a970b1c862514928982b2d0624840fc93dd2c3d390e841943121393476001819f012e023c22486d10c9a38f41d0852b02fe0f9c1c0806f1a3a06ac0a78e429deb3a74bd64e43af5a37ae26390bc9a3b000c0cf8097011e1124368864d1c7a063c1d0852b10e6230468e92512f5a5ba42638165064e144c0a687ef046a19d268ec3ad0005193604783a100060e0422486d1085601bc278864d0766331c29583e717fa412c41596f12f592ff6399818125924b92326c08f0742000c1c084490da210ac037864d074a331a326c4f103020f9cbbb92511bd648dc3998e951efd0f9e12f826104ba2ffc91b8bd68743000c0cf809707021124368842b00de0cf41f3808f07320e8471e9251198e5ddc12f825d17ad0f9e001819f012e0cf41c084490da210ac0378c2b1ace03b41cb97771af10cf618f814b254909ee61583811af25ddc199831f1acd03b612f826101da351a0cfc2b72d2d000e22486d1033e0f9c19e808f20d2112419e82c101220a7400190b72381000e19e844905820a7404883e7033e1b440018d1d04f619340c7833d012211241609589011e10ec0cf8bfd09160094177830705b211dca5d85670ab609f2707c5a30b42383611c87f1062134762428bfd81c20f9c0cf84490e2a1b4417682d517fa4344a18919497fb031c7078e428c9b106c030833d011642c401682d701a20bba19ec27b08760f9c0cf90b108921b44030841b067a5a5c5d29267255e052c063985f010a3834016433d84f60f9c0cf84490da2025cb61903f031e1b44046899d1dea47046bc864d0a3e415213dc3e7033e42c422486d100c2106c13d87fd2fd61abca549697012e618c00b8025011a50ac839427b87ce067c858844900c2106c13d80970582005c0128bfd2182023483983f7285634740c68615067a051c22394c7313e4c32860c27b08920b041f3819f0da240fa5fec27b012e009400b844905820f9c0cf90b10da2018420d8bfd088e1854a1590c120e71b444ce8ef523825a6a5fed4c7114203dcc31427ba71609ec94290732d2d09ee1f384490da209ec5fe923f1c312ff69c5827b2d2e4f5c05b8bfca183023481fc0c730bd2ff6030861907ce42c422486d1083642d46bc969b1ace062428c8d731abe05849b0427ba71642c42248061083602440459073053a4f5c81f80b7005a2ff485b91c107ce11243688e9504f63a140b290bd8ad213a285bc3e7033e112436880c7216a3ff25fec3e7033e1124368923f17fa000e0018ffca0e7023c1f3819f08921b44834c0c724a140fe30c938b27ae106c030808b216202dc0168449207e1334b69935ea07f0f9c22486d1018e42d47424ecb8a3a39ca253c2d905d90f9e1f384490f0a40fc30c90b108365a5c253804505de0b6422290728e372d7c610831d1855129e81f969708923404030906901264fb43c282951342499c39e86192162106c7659073005a4b5c936871b1d3a4d7c253506988921e1481f8d0124ce5a5c30c8061083602240c483a30de237f409f814b038e2e9411c88a127ae41cc38d935ea07f018422482c1012e005cba3844905821c5436890b720d2091c11c841b2162025c0128017207e1124160819f00c23a74bc786d101263bd407a97af1ec6146cc0750b7883642c404b8025002e40fc22482c11a02067c368907306265ebcc31808d301e3bd428d8f631de3131c77850b1850e00a404b507388920f9c38a86d120d3357c85896689deb1b4491f969d17f93bc60c7970a9d97106c00a8025012e1864b4b928d2c7a5aac1884e9d8e765f62680c7fd0fe21e1a239c0fb08e50f9e2248d010c921d2c38a83e7286659a474e8ecb0c553a7689f87e1ab9a10821f3c715214e1f841f38e699f5248ca3f0c71522121f848834d0188920b0430c948d0f0a106c387871d0bb11c56bef97e122121774883470b8e161c542ec419f8892018483982c10c324bf40cf87852a2220b411c8ef10f0e561c3fe873b0e6e129c188871d26bd067e839809120d248dc224806f216a067c77a97e11a0250c48904d01afc262443688e9508763404a1890d90eca4492680cc051d4639a407482f51d3a2044647825d017636042ab80e11a013bd690a91ab21fe4864bef876507cf3bd4315419f889248dc83490730122022c85a948d0da2018420d819f07ce5a4474a843b17ca1d8408990b7120a0344016926f098e429428950b78eca419c068802d24de131c2898b198fde5cb21f3c19f089242d49139229220617741478fa9111e16ccad2419f889242d458c819f08925f84210419fafc223cc44b83e72fc244cc0cf913496331124bf0923720d241cc048808b216a0b04a4683fb0da2018420d96911d2a10ec5f287612866108408988f311660c8417b9587254a131c0168b1901a21d9481d50b5acd25f7c858d431214f42c436290a6a1634864361923297fb46bc5fe90dca0e741a4030841b20e6025c00b80250052024c139926b215b) (q (ReplayFast.packedGroup 6 0x127e26f8e8a86831a841a04471ad1644821f3cb5f2eee2e5a1a0c00326de499cb4b86192b120a541438001089201bc215841b06820c1cc0f97f10bea0254a5c86ef0e1e0cd43898711106a2e94952985f069e4a141c084790b46094c6af871b172a0dcebbb95c48683000c03080930657011417542299af6351c7e08ca683430b5417540bf8172499c00182870892018420d8089072a5e441d180c72a1a0684c2f40b980c21864933969700060a1c00084490836005407c80932efa0e5404a80c70bea1e14bc882872efa508cc2f4095a662176432f83108007018430c92fd2b120a1c0008449083604140468085011e5a5c93380f50356032406c8ad72ee2049c13c8341005a37f416b87fd0ff21a9435780b927160dcc00186931abe2e9411482870c320cac933809507020deca60878c812b2e94933835b2d2e0bdc11483e7012a02fc8de923b248a49049778f5f232502fe362918320ea622c9164095812a4bdc23881f7007202fc42d885f12f223cc21191ab242a486490e92ef2b164632238d26706b64144837907120d64bbc7af904c87cf0f9c81b9099311642221f3c6c52072422cc45909e86e71a443af4341811e5a5c06c977115ae0a1c30c926700020f9c5d2928506e6210c1a0437388e21d04378979306f50d0604783e7174a123493380012d2e03d406c812704f2106c1438619011a04142248373068214ec2af849f24cd14ee9528fc51d2a127e1cb878486834eeca1187ef0fda0d0437e4373811e499c1f380012d2e127c04280f52832036409382792ee22b5c988841b00c20a1cac4861925fa03240d5808d089214ec09f835106e60e5c2af864b04864eeca1187ed0df9192e30c828708361a3c2ec96230df9157ec0497ee8a770ccc0a643e78002023cb4b80250836018414386191fb2052c1f3928506560d5a1f3c2870002023cb4b926703564e2c3a383e6893f023cb4b8287000206ac3fe86af27160f9e34884d2819307641358251024e032493643a190421e1a114c53d0af506ae32c865f27d906764088557177504be28f92de82371c742fb40019c26000208cd2851749025e18482ee800700b442c81768003000422490b4800304bc0018001037e01840238093056e025c0b184490da219340018001037e046408d8061008e024c15b8097074a01bc17a80bb033904661f3811916e50676368813f027a067409e8141004a053c1c086d1315a0e84114854f0ad20eb467681ab040a21ec46f97b91d4508a6a6384810dae168cb1987548357264c47088e310ea21fc10281fd0a9e155411486d7035632121d0cc6119b239141d0820510fa21d40d5818102fe38cc19e8dd08743153c2aa86d71c71067617a89a5033a62b4121d7cf033e33341f18e10833f0f74681419d842a58da097c4490006046c3268001029e06fc030804701260adc04b813f074a04f4a6383810da201bc0ce8119033e21d44708e1d0486000c15b8097037e046c17b84490e2a1b441d68165069a5a4472183a1257625ac44b828f025e44ca121c3812f720eb45f2419f833e12bc64481ab030205fc748833d1bcd067e63681ab030205fc72b833d1bad06765eb8bff16e6067449d88e110ea06bc3b0819f17c9067617a89a501c22f2c1ee8b86821b199c29e84768003193422486d10006000415b8b9d021a046403086191faa046c0ce8485008a0e54049419d88921b4415b8b9d0c323f54113806108aa06749c58d55095e35cc12182ef008a11ecc44809284870b5c183981f0cce090c23b80930ab60114245419d88761abc08093f51ace50646b78d3703aa1e540ce893d281a14ec2a784bd09d2357a0cecd3707da219c0c0839518550006326811b05ee000c1c084490e2a10ac000812f0e2a44cc89f9085220e0104983957111e623ac476911d1166243c4b28323064219bc3388119022604343258813209211ec0ce913880030bdca188001213e48cc913803f2d720a4444a8891122622bc4b283230cde19c408c8113021a193c325881320ce483c23d922d033b16443dd84b508065e0c24f4001a862157c0ce8291000200fc8438601113258a22afd15d0abe4282326c0030892193415b90b512151d4e3a98af795ee50c490c4af7a862455c84c855f8c02157a3a9d07f215e43fc89280410ea5242e08d82f708921c54485943122ae48643008c5b0c49242e2248715025e4492439c4550909193632682f490cb15a469f486385ae0bba326c00300c20114049864d0c320e547ea464d8006018402280930236112436894c7216a2e74a1284490da201bc1d78d5501d202ec1c08d791252351c40c886301c25f121d9cd55095e35ca1d0d24b2452598c8b2419f97fe2dcc28d8bf91de22fba08dc449216a000c0cf8097002e11243688061023602440468f388237000c0cf8097002e112436880610742046c04983b31ae648dcc1883b8876711243688003023630ac07683a11a4e0e04215806f0766359c28d8bfc8767000c0cf84490da2046c1d08061012e345421d818f1aaa1a741d983b91d3a357a1d9cc2b01da005c049806f03620ea46bc41b18afe30ac693817f07de0e0428f88170e5e06c4b64946310e621d46bd8889128a1ebcc15411b80061124368842b00de023c3268d1d18fa30ec6638b730876039c91b83b318da6014647869d095e099440b849d2c76) (ReplayFast.packedGroup 6 0x32612382d50cbe17d43bc80c906fa4bc42e48345069d07963bf87870dfe0e0438f8d3f03ca0c746af41e5973607945bc427b8ffa1fc432c877f0bea1c3c71041ab8002112407a81ab062619343fe82298fe217d43bf41b1832a02e4000844900de10acc31808d301e06c432c8d01067e3e0c7b141b1832a618c0428061083606c413580d526722b5c07897f7286e00b20d8c1950172618cc1897af03622044046980f04c21124037842b307a155c1148d471a161a6413d8f831a8210ec69e84ad2f7909eeb098d3e8453000cc31808d301e021405c80010892018420d822907020e0c3c28d690bea1cf41be96c30abe14ecbaa926d08e6111a114c3e330c660c4bd7855710220984335841b2d6a4b7c9f288df0a3625b47b194d7088210ec39d92f701b25dc4a70976d14c202520f2c5572d6a0f8c3e388de836334646bd83191a9506567b980b881db2e6c18d8d128193106c22095d72e15031e32c865b101102e6001806100de10ac20d80b9032a0794046808515ae5dc43508a6b185635e407680c907e609dc093962701e6031c19e8d67088e5ddc1c0855e818f1a8405c81e501920fcc0ca977115ae09dcb138d552622345434e92371ae6023461580ed1af201bc0d880c681931d7c00181e5011a02e43508c2b01da35e4535808500c201bc215841b1a8e0e24bbb8d670b160fd41dc83f704f60c7c07983470692032411443f58d4202e470c429b8a3e05fc1c394fc83cb065405c80030002112414d8089008e1a2c6158d79173a0fd4c3192371ae6147c0f284710bc62bdc089943320c90fd6a638d550bb635cc1fa82350482514433a45db8a3e12bc0f292152afa11c21fac66b246e351c40c83f5194e176c11c8313061a1fc416582d50b4234dcbe2854f17761a4c6bd45dba46e351c2d186750a9e1fc4412830f1af60b2c16a83e3177634da1fac26f042d0a6e0ca80b90006000433580610836024c3508a6b1af20a6c6b99237311209d46a398630a9e19d440c87f1104a0c4ca65830f1af6090416582d51a6e0f7c5dd883d194d0a6e00180b90d4201840498195000211241fa8b9d1af229ac20d829b0a32359c6af844103165db404a429b83ca41ac90a85e1007a556c14d43f5800602e43508b9d00c2024c2578d55298e3cc21f3d2df16f10656000868b03290dce52989b7062e2922195c0a72e2d065600180b9000203640308045012606546b98b9d08920ba47988a6b0836531cb3d830d061e24746aa802d0472093c3fe86110bb612bc9708752832b48dc13a98630cea0ba41fa40b98006000419580b9032a251c1749310832b0cac05c8277010a023491b83fb00c201bc215841b164a10341c087ef032a35d46148a6507ce034c06580d52a0209541b9977724de35921f3ca65185235d41c0806f0856106cbb8812701e60dccc2b950086e70954bbb8d650a26131c6ae4195865602e413b9463011a0fcc215841b032a35f45398d17185a1a6413080d915ae5dc4093962701c6355c256980d0a9e155ca428ca8832b0cac05c827728c602341f98195185e036460d89eb0856106c56b9771024e589c61184ad2852240c4a0944930ae30220cac32b017209dc5928381010a01bc28f970101b22b5cbb8812701c609dc1f9962704c2518c592842b083650dc07983911a0e34ac68f97f70d3212b4c068557192d02e605c8ead065648dc1f983e7081a101c3f983811252000c030806f0856024c00a804505d65724202970306e610ecbda885910860c7c0ca96dc90b30c6c6868d13096258644839682880b306c18d8b5e87cf02e4756832b000201840378253046a08f41398093002a006402282eb2b92197c1f38859080a031a42cc42b08361024a2f838106e6110404a437386e63ada1f3c6b308561fc419f84091d6e0e041b9d77707ce0c6c60d40b98656000c0308373072202e2421cb93171a2e6cb668b5e86e70dcc220832b00060004030841b28d624a40498019008a011c175865f0c96210c28987ef0ffa1d542064843aade0d5c2fa95d68c9708dc123945108190fd63f8830e86e7000ca63832b246e112403097eb062608e420383a7184e5fba195c00300c2192c1fa80b9072a000400186b30c96210c36b83f50656197c03080b90702617ca63806f0856024c38d80470d220d04bf5831329a20dca195c061298e106c186830f01f25fac19e832b00590fd6421864b0ebe21641dc81bf011253cc42d80030dae00040308691123a0b5417483f5113250cc84c906110fa474244cd07f21da410c43ec1f53059216e00186d70002112403086c50d22247416a82e907ea21f4a1990f510b6412243ed06723b2216e0898b7c90b31acc81f88438006192c00081ab0d221932325c6b300060004037842b0836618cc1b808d301e210c06383810c965ddc7b18441063e0a2c19a809490871accc31808d306e0ee4063475f8d26000236bca53063a26da326d4c700c2106c0429725128e03d416b8313005a1ff426997ea86e75f6c1b983e68c97098412a97af30b260f22afc41b0b9a18541be97f5285514ee1bc837d2f8e5dc21a0c441017f1d1cbd440b9a98e5b0cbf5844706261854a4d40958d2219fc2ec40038172499c14380610836000c0448395017e0dd4a864003a4ce5a5c00186190002106c9b7834107220a1cbf88407069e17d411c83350129)))) (q (q (ReplayFast.packedGroup 6 0x273c2c2841b083e51ac4e383ed0af2253c394839d081a270c11b87330a2e274a421c81b0a9e11cc4da825b0c9a273c256859b12921a5c2c2841b083e51ac4e383ed0af2253c397872d13863c444e94579883a107c3c587930f2a27944ea88272ed615322afc235081d11ce32689cf0b0a153c20e841f08e6270c1f793c513c2205c397945b13ba1a5c256855f128222243c58f4913aa1e442bc89e48abf205cb418595136214643e389d288e709b47b5415b834211cc0ad94b51375056e4e18bfd02b627842af93bd108626d44ea923713b2205c4189459273a08e44d8928f0a3e0a54a878a0297fb270c0ad89e10abe48dc4ec883113ca516ca2c939d136a094c11c89b125064a3c4a28295118654120adc3a90abe2ff435280230b96594c11c928f02b60aca5fec8310739157e2af8bbb13a1157e32689cf13ba1a5c2c289e1102a157c66094b513862ff41f7872f111226544a089d9095a5a0ca9d89b08abf27844ee864d139e26eca5a89c3132a5b3c2af89d897fb107420f878b0a8a27543c8983513c9157e03780912d9a26c2239c1a10abe11ca5fccbf91696206c5a94bf9902a205c5a24a8b883e27ae0b984e8881709b4205496b84da3cea2afc26d080e0e94070939f0fe209b420380230b96496ca5b831288e70684239896b132a27ac2af8bf91515216e42d8b4e97f3298c2a98a66951706844ca864d151622ca5ddc41f16831c7c2734af790624bca2afd237296a095ca3580bb0c9a2a2c57b855f15822a8c0748b41306a2b625a0c57f28922534a9d896b13ee2b2c0e98fd68abf1934545855f1776154cc1a896b16812eee0e8946b00561754a5a834517764b0c0a783a5069d2eee405972c8abf0744208855f07c2512497593eb05061a6a57bd4b504ae51ac05d864d16022b3c556858501d20fb40e89835169e157ca7b8879108a05fc4948a0c95171074240868b14962d142588b00949712bc2598b0493d719345168a1d246e28ec25794b5144628ec4f58a379f02290a4f5c9a5135724a44f449a5870e522a4b5c41d083e53242a28235114f1fb4206419d87c2067242dc5531681216628d89e89087107420f8fc890831a6ca244753966e2b3c1f097108abf107420f972d0fda151427fc4ff0aaa155c59b44ff9476154451b41a1883a068424189cb0ea61a543f887f90d4a068427f8a2910822ba412b841f083a15145728aed0176210c57a880f0aaa2164335855f05d2504c11a83d9157d216620e81a10901210e20e86930901210620f841d0a8a2b9412b8aed0c9a2b6c25880e91036154cb1d84730176360402988412a4a2bd2420caed1036154c12b864d15b612c40748d8103a6166c4a1887b03fe00cc4a0890327f611644d582f708221e44a3994f7157e04cc16a8841112a229c6fa88b5218513fe20f841d0ea61fe40d0854515ca1a9457689cb0c9a2b6c25886950ffa03a4070958d24c62afc57a83ed0f2a0754407884315d2099427f4843af2e1d4a27fc5850836107ca908551301a250449a888924ba14dc27f944e834306843eec7dd145106860d0885b15e906864e5854f0ea61a9457688c715d24c2c4a1896d10f6206c132841d10b206844218ae5128f5504a6b485988fe2162483c73b2e6920f620d841f0e5e1cb45538f1115c11d4e3a9841d120e20f248ec17309d9241e3a9868b120d242e1988350920f242c48346cd90521b32485c41d01c21212483c54f0c9a2b6c4e5875328de2ba4257826514524b3ca36880b15ea166c4a1887b10b1240620e883d8d1612023a9c9cb107a10743a988c709011d4e3a98aed0cd61a4c57a880f120202ec23f80e105d228a41888241047253242d38ae5288e1554a098abe9203107424188c78ad22b7a41ecaed1396193456d84b1083a2ba4132883d145221f457a85572892250c43d88590cd6231c0d08483108653fc57248c788fe22ce90b8899a866448a42cc557083a2164242487d883a1a4c240885b8aea2b7a42cc0bb29ee509455f48438ac22b7a0d0c3e103422afa41ec0e1083a120c3eec57715bd1f1e20d841f0ef3062c288475f87c24f7a3a9c2570daf6164514464d8d5e1932350cabf0f22509c572464d8836107408084aa8c5b26ec18b8a4a8bb71a8c25141dd83ba53221fac41b083a039c07483f48abf1fc42d3453b8a3e146c29d8b1f0e762c32238c41b083e05fc0c084708a77146cb9a8b0c88e71074241447195563c4458643f595f21f74545439d873a102219ec5bd0b9218b49c3427b84c24a0c46396e884530e4478c41e5a88253acb5b41b1863a35120d5c3e11775065638e87848293344c18b8d44817303b46b940198aae096ca00400394d6292418c8a528003000434580010d2602e40018195036206ac00c80c9a9e635ea00cc003032a02e40d881ab02920004224806100321c6c04480c9298e331418782291239052636b8a6a8193000c05c81b10356065400c871b01120184224841b05120b5c935802d0292057c064414987f2018448083130292200c68081c104a1032611c96108033018405c80030362531c66281950356000422481990126005c00c8045008e09ec1878313048208e410b97db0472610c16a82cb0cd6079440580c90f0a0e0419e83f507c660b21fac40311ba237c467896d29f260fc18e854f09de2e5219ecd471a8a326cbdb85571fa1) (q (ReplayFast.packedGroup 6 0x106c902862d0c9a1652316c0d7083a483420d92050c5a056c2caca57091e4852013d10308364814b5e8027235e0adc15e83a522b2489c06b86070bc60a3c446888f24ee20ec95983190c49009eb5e808f0122505c01380d707fa4752013c381083a483420d9205083e0fecb9693173122008c3f787ed0fe220b42039337046a08e42a684ab03424894013847f242a48a424786c31609009e1c0802720ca57248dc921502265e1c5f24585806a181c330454790224ba2281c82d081113fe198837906ee1fdc7e644fda26e17acae544738d321a5c583864d15390e7e410970c8443181c9dc40d781ae21f457a41dd811a5af20adc41b083a5f9a06bc15b1452038406b866b08e5035e1cf8ae91022056c514850300462a141f884ff01ae13f40ee8ae50aa22b7c2a3883d15e2241c57085850f7a26644a488db0b361654110864189ea14da2c2cadf09fa056c514841f0dfe24722a3c8110afe107c44489910f7a1bfc27344fd82b61f7206bc4fd15da0e7c574815b145210740838adb095e272c06b85338d161212280c63f089513f635984fd0046214c52a44fd80461acc92a439f8dae056e2818023150a0fc420e815b15e220f440684ff09fa2ba432083e10b0a22244c8839f04ae272c06c96a5090619ac2a787c2873f19040ad8af1101a140c27f8023150a0fc441e84fd15d216144a888d12ca20c9c4a981d10a66107420f886702f2151c5708181030627ec553850115ca156c2a287f7283e0dfc1cf938c8a03008c54283f102b62bc441e880d0a0613fc27e8ae90b0a254c32081d10a66219c2a38ae1129e236c20d85550a6e51f456f85010ad248e22c2c5810b0a2b94b0d8ada8c83190412984fd15d252fc56f46418a06107c20e8abf284e2b940e9815b15e2203441e8023150a0fc427f858112a613f4574853310ce151c570818113f62ca456f454782f2271a281c41d083e1e4c35044fd89fe056c578880d107a008c54283f1083a107c2bf825b0aae13f42cc89411292253caa386a089ff008c542841b083a1a5434e84a315b513f628c851f15c21f1c4fd415b8a66008c54283f102b62ba42bf881104b6155c4838ae109fe2b940e987910a0651f42a38adb0d3a253c27a84fd253a14da2a3c02308361074bf3844b0c7e4952281c1d3120e2b8412d857f00462a141f885992f3a25040c08183126a27ec55385370e7a6124281938d1112190434c8aec8a67008c542841b083a039c07789cb2fce2b6a27fcadf083e15845a0415b82b62bb427f9831139513fe011925882b7231c4804107883610742ed402382b6008c083950915ea192c55f8793145214cc27f8aed0c9a2b6c2a380d915d212b49758019059619ac177464b8046041c0ad95090a662bd427f8aed1452193456d841f083a509c57282d50a8e036457482f104b612b433594fe8a67008c083815b2a122bd451483e1157e0b5428bc0d905d513fe0ad8023020e542457a8a2909fe0f849ed8abe89ff041c011815b2a1228a427f8ae904b64f9c1658af501ea107420f840115e24ea44fd92831282233c28b944115ca509c55f451784b64a0c4a1896d0aae204420e8feb0176251a27fc6a51e450e762a79412834313fc42d8a4682b71a4cc178022820f5024011c1a102b6041c3a8802328b62874418972c80470e743aa8023147e28743268a2d09620e9498b8a3b134a28da011c39d0a9e4f140bf825d07de0d6c32680230b96106c20e841f246e4cdc9cf8bf9074a1fbc3f687f105663d2432583130a2e038c533857f1496166c4a08903108a29bc52b8a5f14c629dc9fd853328cd1d564d58471266e0e944f64751820e06843a894b507224cdc50e475194464cdc1d28a4c88e30e9c99b41078342056c1ce854f08e21d44083946b0c9a106c20f92370eaa2c2c56c8ab7169e03a41f681d11e2208a42578b3316ae206c9e347558c9a1d5455494b514ad1d563aa923713ee2ab4a5a8a6693ef0f843c98257095e0064a248843a5d619ac4a182cb10f60bc405d94f68eab51ac55194b514a1041e3a8946b073a095c2a7864d0046172c20e841f06b60fbc0bf92371086041c5608acf0b0a03a42579449128221140e781d3159615343f687f92e5a10341598754820f05fc1f782570a9e19340e883e113ee2c044088ac52546041c9744ac58a3e146c583890715f927de0e8817f07de095c2c280e9108a08cc43c88d529ee510405d82cb05d5210e12b8b0b15b22d3c2c280e903a212bc7eb894d26165a0c5ab8f9b16b51d461ce864d0ea203a449489fc8ea31934562946b073a095c2a78843125228644f989f70f260f840e8923704520e442048a0d14221fbc3a8930a90871934562946b1086074449489f6958b106c20f85830b0a27f43bc8afc90871934421894d125227f450c92371b8a2832421c3ef06b651ac12b85d50046170c2e885cb0836107c46b886702f2060c42182b3158a24a44fb8a012882145c16587fd061d2b1650c87c71665271e20d841f0a21210e2ea85c30ba2172c20d841f1252280458c85168af309cc1d3965288e71074242447183422bdc0d0964f28d6056c2b7839d0a9e19342b28575162a2be40748c1116222c7456284710a76074c40d83ed25450e761ce923713b10e761ce8af713b90e7623989b504b619344e7854f0d2e206c256859b1292210c4f0882d0c9a) (ReplayFast.packedGroup 6 0x2c5429d89ff076a035c225844d0c7e023458e831d13a1015e0bc854f083a107c02b813516562c9c12d94270ac62b1c59987932ca220441f0974d119e053c4c893690dfe1f0209ac057073604d420f813909e64114a1990628273106c82f9433208104d620d841d083e04d409c81ef2866482c27991fe83df106c20e841f221a13cc88c413983ea106c09c84f303de139483e9433212d07be279841b03de43ec463920683df027420d803d084623a447a84610b5a16dc9bd9431222904e620d841f07ea139409c91112866480a09cc09d03ea07bc12d8583083e13e427d81391022104401e9433084644bc474937b11ea57b2208c09d083e44047dd922300761ec44b894d3111a16dc47a849508c504e620f81392202488c01d85ed2a9a25c209cc09d0b06104420f803d084623a447788f512f2118422e85ad0b6e16e421784970e0220dc7fa813887eb07d420f909b2866420209ac41b083e0fd404e80f7007a108c47488ef11ea245c4bc846108ba16b42db86530caa04d48f0848f23cd04d612d85830a9e13cc27a84c11f3e04cc09a8201212621e4272888923c6204438040f78836107c07b439b8ac22cda07bd1d309e6473202bc05701ee2d2c580864d1522124c1da80d7020e0c645a240f780ae074c0bc839b01ee2bf427bc41b083a13dcbf389d289ef0c740838b2e81ef05e40e980570736146c37080f709ee27f45438885139e09c6138808d3025221618e8401160913de326815b137e0c740838a9881ef146c20f831709ee26b438b84eb110a230407b816f1361230620d841d094922160b789fc89ef146c20d841d09ee038c25289fd1396273a42bc41b083e415c279905a89ef13dc1fa881f07d6096c0e9858106322214422887b12825824b0693af013a00e40608857097113de20d841f09ee13ec8f046e1960e056c32689e1062e2a721cdc25b0836107401180d70dc2146c39a8a15153a2c1c0ad827307e227b4073839b3176103a1cdc381073653945594735876a124c4fe46e181ae2cc457e83b50927056c0bec41b089a112c322935880af074c2c081790a9e17542e185d10b9615d4460825b0926008c06b817d0fce2cc45998a8d076a1e44408952107e21a740778a0112822534b1d8935108a22247eb853700ae1814370873511ee10e23f3c51b0fce20c44f9939d142927ce20d85008fcf146c0be825b03a627cc4f680e913ee0ed450c89f10f22204434e8fad0fce58ea4fbc25b03a62a745a98bf916b60fc434e87910c8213dca3949f38836009c50a89cb811a11320bec4ad095e272c28d89ed02fa2d4c1da8a1093db27841da89b093972cbc0be89d28927106c2498b31166614c44d5c4ad0a022cba298c3e3103e096c0e9937f0b36053c4a1936912da1bfc4684493903e0fac12d81d30b02106c20f851b135a0fd44d587e723c213dc29888450926530a3f3c7e7091e530a4d6c3e316b6286438f816f075e0d624d5c41b07ea125c8749433239923060e9841108362d2c59589ad169e1e4446083eb04b20f8c1fa89ab10fe236ca3e8201040614dc24b8039026643a48e680eb11d23f724d5c3e3102626643e1866b05e919062c08233110a253c49b864089270fd420d841f091e124424991e1046613d44a748c18f22074c2c0841b0046035c54883b507e21a740778a0d03020954ac78885126e14dc27a894f101e112c31f8b4487eb106c20e841f23be13cc8f241798836107420f8f112e6a144448387c70e521fbc3fb87fd02f208fc11b82470a9a12ac2b9862d06d2231446088dd1356285459e8b071396290c12a81d32b1e2a7401196b716b615d41fa49cb920e1f1c50a89c70ae22d2a4e3c5770a7526ae20d841f1e22241c3e397350fde144411b85731356147c4ff89c70aee27a24e3c7c70a3e27fc20d841f0a22091c20e97350ffa12ac4fe823f0fee1534502872902f218b41b488c111ba231412d81d32b1e15d44a389f09357254cb9a87290836107c78889070f8e1fbc28882370ae605e43168369118223744628247083a1ff4255823f0fee15345068b3716022c542bb8a3b0aea09540e989472b1e2a424d2d7350fde15a49e48a2e92a75cd43f7841b083e5aec288494780465adcbdc83dd28322b62316c41b083e1f1c4838f1113e62acc28f8aab0ad22ab22b9c3810c590fd620d841f0a2208fc20e97350fee153412387ef0f8e241c7888aab163e27fc58883ef0a76160458a85732a3e28bc4e8825503a60fd4ae0491d8aea2cca480c41d083e4e0c47e8ac7284e2c9a47ec25903a60802468c79110261f02463c03b2c2921f628f856916551f9e49a858309e613ec3f3485ba46e035a42ac0430bde3b5c294483d8e7a0de23eec68b19811d5609b83bd065e49d49914751891e595447e8f428daf05bc27546a183b60f4a325d3a30e0918b62078cce804f20b49844009804e50cc20d9113083a446c890848f004e002408280d9208e00f404e80c110aa217c47a88f3310a117a004c41b2226107488d9121091e009c31689cf0c961acc34591350bce193c337896112d223d447880090851192e20d9113083a446c890848f160a292c5809237063a035a316c41b083a193408384a3094a1fc411c8595881a4952013d6bd00de009c2ca8929246e4d640be8277164a544c1c0839114ee29344f68a672e0229ba2cac41d241a))) (q (ReplayFast.packedGroup 6 0x1f1c4f583a28057106c20f80230a2208dc00d97350fde169c3e38a0d08c6139c0158723169d00ae00d841f00461f1c20d8511046e5cd43f785a7141a241c5a5846309ce13a41a5814f0dfe10743fb8545047e1eac4068a8b034228ec12a83d70ea5008e011801b3112008c01580d7162900ae00d841f0055035e06b80230036107c28c80ef00562c7a077c0d70b1e008c07b813481af008c00d841f161a00ae0b784e88047006c011802b01ae2a2c58640d78036008c0158b2b132a035c2e885cb0b861754500841d083e28cc07784e709d22eec5988723069a0d2c1c48b3307c646548cb9185233e434442a919a81df008c586802b803600ac5dd986908b900ae230801b132a035c015851d01de056c5a9831d13c100ae00d899501ae03bc0ad8a11063a26c2011c01b04e2008c5dd82148047006c13885d50b8617442e58a010a3e2eec598401b827207bc00d8023168a00ac20d839a805706643a581dd092a2762011c01b03de00ac011851902fa2c7407b8b5282fb006c0f7841b08961134046809119820ed406b831d1375006e015802302fa006c10a417d8056008c09c8a0d0a3a2d2c00dc17d01b2006a230ca0d0a3a2d2a10ac5190a3628520f7c41b0a02106c2258643027200ac0118a670a3229da09cc13901df5c7c077415b8836112c226808f198104e609c984503dd04e6239802b0046147491b856901ae2c7418e8138820f2614847402b8836107c2888247046e5cd43fe87ef0f8e241c00d847f089611340159359020e505ca0c85948057023c01541078ba203649ac82bb05da0c4cad4402b8da63302011c0230aea2c32011c01b01b200ac06b815b16562c345998811042a28cc12d8023151a006c05d854f0baa170c2e885cb13a6039c18d8561165e041c593883115fa074c9ce84af14024b0c0d28d80842b056c00d8213042a00ac0118a8d01ae17542e185d10b962cac586936908c22cc428f8a0130aa0e9c41881c9165e023418d89d288c3106c416840f08231dec225415b90b600ae24b815b005610441388460805700ac59984ab0ade2caa255c02b1666125c2ba8270805728cc0ad85d10b96170c2ea84971402097c00d80bb0836107c1f1802b165609c427b871f15fa13ac0a789ab2d61056e24b815b1619125e586978114bd124e374875487eb08fc0e343a38a7627fa138c58f08ba2c320bcd5d10845056e2ea85c30ba2172c500887d1661009e1db82cc8037006c20e85328037106c00d815b0895006e0bc802700360c9c2a7841b083a2d1428c851b163a2d4c50885750aee15841d18b57147e2cec558881104b6074c3c883ef0306113404689dd04e2124c52542718a36146427885310046035c3f3873482b705e40ad827115220fd4092808f14cd0fd618d89d884e305e40ad802700460fd4138831d13b10fd6506851d16961914533415b804e006c19385190a36056c1fa8495863a0c6c01180d713e20ed454e43f59036146c28c85830a9e106c20e89b113c227441d185750aee15844e189e5136a27541f781830e66096c3c881d307ea273c249c4a50946038c34a864087eb206c256869709e9056e30e80270a3605e42a7841b083a056c2268485011a19ac22e89fd07ea096c24a4179804e05e424981ef08e5124e28e856913fd03be20d80ee88e715a458f40ef8fd21134225864326b1009e01389070f8e03bc4d28473092627a42bb89fe8927147c2318577147511ce5a58a15138e290a077c41b2e6a1ff420e841f0a22091c255823f0fee153431683ef0e521f1c483854f0926254c260849717f203bc5a58b3d160e2d6c5a984730afe1e4425684f5929e25249d740ef84aa106c20e84ab07de147c1c38b3716022d145a7858103a61a5c3c89687111203bc46e89471521125e3e3841b083e144422684970895130620d841d141a27f412d844d0896121430e866b092a284424bc6432ee24d6224ac4ad0d2e1b22249c56f0f8e124c2ba89fe892715d4231c53b162907bec18817c82f35c7c2e5841b083a1214c22844d089602449e04027804e2c3202bc16f074e0d3a013c027166217542e185d10b9621f402b8a00804f15dc519801b0a9e009c06b891d064e0f8c20f871f09d60d440a78381120251c4b5b4027804e0ed40be401b82f2006c0f78a330aee2c32230c571165507be00d81ef026a0fd42308a3b01ee14645214461803607bc2bb813487eb15dc42c8a3a826b0fd409a445d962a146c4ff441182e61c7c9b443f58a322c520f7c5690ae228ba07bc41f0e3e1b5a00dc0f700360fd428e874b083607bc4ff971f0737112c2268091198107be2b480f68273106c4ff89cb13a103de00d83f50a322c541cd81d30a3a28342a78575169e203409c885701ee00f421188f310e205bc3c8936903de1bfc3e0899902ae236c09985368273146428e8a0d07c604e21fac01b02f217542e185d10b9600ac595851f1402015c58641399252035a02bc74b08361074bc0844b0fba121200dc17900ae006c015c5691619006e02b81eb02720fd420880d707c6117406b83e303d600ac00d846102ee0d6458f871916451186c2280d707c607ac230445d88ba11865ad952715a911761d68a5c88234c5c1d48b1e87eb15a402b41ef8836107c84984f3212904e607b841f027213cca1990ee8273106ca1990e880af015c09ac41b163e) (q (ReplayFast.packedGroup 6 0x14c4513828b05120f543c582ed0cd602ec145834f06a2053c37f820528221f12083c05715e6041c406839d15dd041e02b8af3286e041c57183c705120bb433580bb0516535c4cc887f0abe289c103820504aa053c4fc83ab069d0f1e2aa80e1144d041e083828b050e015c552831f07265e7c1bb883d069e0d443fb823f1dba56bc2728548820f041c1cec3ad05fd0dce136828b050e0a248b382f9228d0bfe322948c820f015c579879305120bb4335828b15de203417f948d069e0d4430e86ff1dba1efc0b78997020e27e217fc057286e0e041d589f905fe097412a89c901aa289a17fc057286e102c0bf805715e609b407382ff0abe09b41f88a2703a208cc1138fa285ff1cbc406879305120bb4335826d0516231446a899906d61efc37f835715ba05cc51382f928810bf6144805705da50dc138805715e6076c13683f105160a241dd841f07aa0f4c0d9853108fa2b8c3c581cf154a289c2c0855508fe0dcc17f82f905fa45ac1ae917307560eb44fc94d515dd0dce14582870512458485991450cae4c8c451888d051e0a342d79567229109c62af8a4483b7015c0ed826d05ee0dcca1b80d51435076e02b81db14f209c4529828910260964a1b82ed149e299405d866b2a2909c653c805703b609c4001c26d05ee000a138ca4f105e015c13896f115b909c602b826d05ee0a24409825906e650dc1768df3017619ac1ce41db94f20a2c14483d303b6015c1e38270881703644e443db954a0f8c51043c794a60f8c50d427180ae0a2c14483d303b6107c5298a611436204c12c820680af145c02b41b385160a1c14483d507a61fdcb75405780ae0f6c24d8271155e102c4e04057893a0a2c2968f19262e0f1c02b834f06a2053c37f81b313b6283c5a88b4304ba05fc1c3851f101a56ea0d9c52d05160d441a783c71dba138c37f814f00ae4c5c1ed849d0bae17142e982870b9a0a24407972d286e0bb415f948d080e1fbc3f8847d00de187422482390a1e22842998a09168e0e1cc1481b28a6709b418d89af13be5b344e6452d874a0f6a24ec3db13c60e9478c840b16a9126e1458287073214ca205c31b04d90f6e138826d136e0c6c53543c99dba5e8a138c28904e10f1e9e283c680af0a2c1d3964f00ae398a1e3c28b07520ed41a783510e3e3f2a1b3ca170a3e2d621b2c7f10472103a136c26d06ce0d94b9285cb078e12bc2ea89da86cb0d9c13683c905160a1c14497252a7e4bb418689b70ffa1a543f887f913b6038c120823929b60f6cb97881b1392099c4e289c10afe102c1f7828b050e0a248c5917906ca454a205c55f0ba10f261e4826d050e0a24a9f830d0fe208e4205840d14a5102e13683c92a7e1ff4a6d8289050e0c3411c87f108165cbc552440b84da0d9c1e48289050e4bb424d8aeb1036102c14382bf291a024403789f928761914577440b850e0e041d583ad13f2102c577449baa7e0a24143830d04721fc4b97440b8a3e50ecb41806f128a0b0c4c28bd887930d9c13683c9063a0a241e385d514d6126c1ef840b16a9126e0748265050e0a24a9f830d0ffa1a543fc8241048e536c557849b07020e0c15f8091141d126e40f83eb12764f94471854f1212127424d842b08aa14542a58b2d16721ccc0c1852c879309b418e828b050e0a24a9f92ed061a1fe4bd28ad0878f16b4143828925da2c0a1b3c59504da29942ea8b43050e0a24b92953f061a275c3f88239063a5cbc5734365878e0f241b2836727651756143828925d9172e2ca826d0b5a17542e589d68bab165413685ad096612c457f45d1939227141ee89b28b9712b44e645c38ae2496a2dcc55b08ed16b608086af17c11656136953f050e0a241868573847221822b7c57702e613ba103c28905da0bac33580bb040d09b613694171491158e31f93328abf0384a1b426d84da2a0454a831d1492214c4de453b8aaa2342298c28b05121a82136c26d153e1406144840b8d260bb2136c40b0abe287c1369459152a203c298850114fa1e4c2b787bf132e24a44f78517137a09742b1853b14f64f1454d84c10a3e2a244198a8e8adf0a2433580e105e5158e29d8a7b125227bc1c38a9b1f0229222afc50114fa1e4c20582890a2e0bb491b89bd0cd62a3c9e7868b152914ee1c8828b050e14ce1bc83770fde116a205c5330a0229f41458351069e102c54f83e1143e4f140b98edc88171c8c205964f1f95145e14485168a670e9452445318dfe0a2c52483a506a11406145828907a608d445383d4883f079c20f44fb85160a249be44f984aa59442ab88d52e9a25240d381a089ef1fdc3f7855f07ad132e00484ca89eb205cb374231801208c2260c72f02fe21d44618985035a5ba4255c76b092f053ca8c4495973e2e5c28c8b9a88e7183c15d935288c71dbc93f96e488c318042f1862688bb096c12c825717a9107e14582890f4e0f6a20ecd5f08373f4c5ca43a389620c7469e439b90524eb2181c8291ea509c634582ec842b0a74b7641ef8e7a07764159730834320442cc417d922e55420adc2612cf104e640b8a02826b4edcc1540f786620d3a077c3e12701035e34e8302805705cc011c0e10439006e93889428013002420d841d083e006c0118f112e6a144448387c70fde1fdc11b85a70a8a00ac1d184e709d2035c391834d034215cc3a791b081af107c00d802b0046) (ReplayFast.packedGroup 6 0x3cac2248eb325fa0134b0249dd9e9a50cc7f049db82ca00b24eccfb12bc63db24c6c6dd0dbe276c79744ed8c9e194479295e31e110ca64e2854f09dd00ee4a589bf138a153c4ec832900763c747688ee7029e263427689dbabb23c3201dd43100763b7a194cf61129626fc2ff854f06521204af181f70d8a18944ae88f108423c747ed94e91ed90ca62ff82e908fa07dc362862512aa257445188f108423db41948fb083ef3ee4a198f2a8077252c773803b03ee57bc44a8fbd10ba596a4ecc94b137e3d34a188fe093af04c47be49d58c6a17424e2c9c50a9e1fec3f9952493a706940d38ebc936b26d472649d18b0e162c4e7d4f11ac127164e295e5138a161c2c489cf19d233aa4e7c5870b12155c2aa8e76939b00fcac849cb8bd64e9a4e4c0810059271e7bc84f31eed27162a7823d048a53624e1c24b047a1dec0e349c189de560c27341f3909e07ca4dfc5df0bc63d324dec6dd0dbe26ee7df95d91ee9015612f80548d4f1ff43f886ab0d4e26c43c149b7989630341ef8c0e89ef195c42c445b872213dc8dc837b0fda116a4dac4af096239fa4d9c04528fd26c638e870f0ba11a2641186890e9e1b4a4d7cc350a3e36aa4d6c93918de146463449398a3624e24d5c5eb0f6a20fc98349a5aaea0d124ccd4b129ed265e0b481c892ff15a427749718baa07124a9d4431ce901960348064928f18e431885d0923b206c9f7490783ce1e9cbac49018992139a468c26926ba085a463c29526a2183c4d048c586960dea460c0ff0059229e1ca9478910f0e14bdc488581b6033c2e9460383a64f4cb5996b6887312c48e544358f2210e421a8603091e254449b93f68b9b1734307860d00da00b21e8c79f07a207a2182c69d060921f63c88551111225040d0462b8ab2169c11b94e08c53183c14385f30eee4a64c3e86650ba116ae31585ab0c5107ce01981f28c231844c324861812261e2004c0091bdd1c2e004870a812b002404a485b80125ca219ec0090679216600494ca90af00249d84099801202621b1c00906c521560048fd890a700247584445801211123cfc0090f3d20f60048f4a906700247a247e9801261820ecc00903b11f9e004986e8fbb0024c3d47d780123e523e3c00928551f16004984e8f7f0024a1147b180125dba3d7c0092f111d56004978c8ea70024ae94751801256fa3a7c00917a51cd6004974a8e030024b1746e380125872370c0092c611b5e0048dfc81e7002407946a180122af234bc0092a19059e004816682c300240b0465780124cc232ac00924d1194e00493c281a70024069464d80124de2320c00925a518b600492fe8c4f002497145d9801249b22eac00924d5174e004926e805b002401645d1801217622e5c6c32ae116c67208cd70dee37da2d6c009010a625c09345958dbe534a2b1c0392535157e41485628abb0a2c14383971079151e09886df110d14ee2bb848a86e7096c1b943678b820d9a299c25b0a8d0a161c382848a630f8c29d452d8bce1d4228bc0fd2e7d0bfe2eb82fe84e3175c138450190565bc224ec81f0fad126e41892ce883f161c371418d831a16c2205c81f30750f6e1138fb68793089c79443c780120bdc136938e80231604008439d84b64dfa1b9c81127990d9e2e497aa850b147cb80417b850a05ea180c3892d250bfe3a097c885fb17a493e42718e824b5a116c2552505081e07f97fc83b71cdca9641b3a7ae5aba083c51f2d06035e1c384c1128903562a9897e80af140408381db050e035c15f82070122035c0d9948d050e0afc14482ed286e015c17f855f148a03541f183db1482279c145828907a609041ea87f908fa01bc321847f114228f41e396cd145506ce02b81b304e1081e1b981db020e035c1168207291a0a1c15f82fd2866454217ec26d05120d7417c917507d2223493b8221089245da103c26d050e0a24103422d84da0a1c144914a840f42ec17c90aa81af0e0414482ed286e015c13683f105160e4c1d583ad040e035440983e3073a157c52289e71482288420f83d507a605fc397847d146a1e2c3fc81cf0482160406b88a1145503561368ab5142e2d6412f817f10321cbc11680d5062e278a116c05704da0fc41458289148a107c1ea83d308fa2cfc3c587f9039e09042c080d711422c22103c207156a285c5ac825f10325ee447084c106ce2d3459096f104da20bc18c8b54840f0a24176866b286e204c103839d1326238446f822d12da1efc17e87c2845b0a2c144878b0f221e4c1ea8a2513ea2a84569822d159213042ae851f15990bf62a79437040e0e744c988dd119e09b41f8828b0dfe1ebc1ab82fd0b0215441e3822d03aa157c1e689e7148228840bf9543060221121e3c28b05120f541e985310fda08d42d38a3885fb50dc10382fd073b098c12f89af01aa279a17ec20705fa157c51042fd85fa157c52042fd9326238443a828b0dfe0d5c0a7854f0abe279c1e48a3502fe589428e968d146108b651281731585081e409828905da19aca1b80bb04da0fc414582592d6e238c46e88df10fe25b410387bf0dfe0d5c0a781fd045a073c0e883d315422b4c345872f30b62b42103c28b05121e2c3c983d501b21a2c4e2831d15a1041e0ed805715e60bf40838abb083e14c45718a27073a0eac1d689f915de09544068206873b015c5799437020e2aec20f8ae3078e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26844e284dd025a109c4de49c593be279c0d280351ef23d74762836d138a4d0c4a549c58fe608f415c840d077111863fd87f3048a1ffc1cb83ad13961bfc4e2877f0b5e1b644c686df0dba18c44ef89e7034a26844f48f791eba0a2c79e962b128e007c230834493d3162c2c495d909ba5fa47a749e78b16162477449df80761f94afc83471ef1272e4ef89cb13bb0d344ee49df875a0ebc0d289df0ef627724efc7f30ffe1dfc38f8c2493973bf43bd8f00938b1d2c4e249c780761f9479795f91dc92716beb8f1d006a534a4e0c0352b21268601a95b680ef252c4d080772b3926fe78994331f0925761898e3a92b703842bd46798cf21b4a4acc413082a3eaa48fc4eb12a5217e7ba885f1ea923ee7f08ecd2a623d9203bd2d100ed231602f885e80ef00d4028807690bf0ae4956407380a201cc0888f2a90a32dc45b6851916e9118617183d8819b3cbc2798ed2807703344a5803b10be033446289a112960ac43b2846110a1231601d80cd129657d44e2854f118a3c4c7cc8f8513821b644e548c5938a00ec066894b2bea26fc2ff854f1382277c36c8c01019a252c4df895d12b623c44bc842128723f8242fcf850bc250c478948519e3a03344a585e1084200ec78988eb107603344a5885126d63cda428c0cd134121267c2824b0ffe0dec7ba84732bf63b0a2d6c117178514a62948041006e3aba294cef300663b0217ccf2f1fe23b92066c58b019a0be42d6885f0892135c0268529118a56bc47d884910a2010c45288e90256247c7648eb912363ad248fd57f056121467e38ec1035200d403b48499092214409588f3114a14bc7ba8fbf12370d7476148c590be112417c80cd118a23ee79b8f1d1da63acc464c1a92a61231642f84d7009a112406689dd28663f1ca9b8ec090bf0be47d594331e4116b617c80cd138a153c2c5858927d204b400f84d71f563bdc4238fe889af162c2c689d285f303344e2803b0a9e092c2c5823d0ffe162417c95d906f6135c0e393e9025a0ac442f8ef31eea069c2d6835d1eaa11cc7608f1d2be257f47ac485f8562162c4e2854f0b12135c9f4812d019a50cc4238ee48b5b161c2c58c450b5a310c6244847834e192e0208bf689af0ac417c95830db2135c06688470c9650cc7a6484785f21ffc01d87f309ae1e0c12595d906f610ac0668f751fc21d7422680cd0b0e3ee423985911eaa0d746f4464b8eba12fe2f5864a85f30ac44e2854f09d2139c01d824b0ffe23144e2854f09d2139c06682f9097e0d2c23988471e5e3c747868eb32b3600dcaee4847908e50cc7df4847908e3dd4760959b0352014c01a95c7123d211e02188a511d223cc48b88512b3656cc75c44bf9eba3c147aa834b114a3d3c47489172b350be64e2854f09ce13a4215834b05f24b5425f8425138e3efc1ae8221113e23c44528f2e897f27142a784e909ce0d2c7e38f7b06ba12fc21088e924ee088225fcfc70bde3cda17cc9c50a9e139c274883911d20be47e388a51e6d0be641c88e911ee246c1a5842b05f2271c7ba8f790842108c2d78005097d0be647d884706ba0882066c03b049e092c11e82451f2603344f38f7112b23d4417c88071f1d0be601d89591ea2033417c8f8509ae560c7cc85cf0bd6108447488f31072217c7c68ff31f12578cad88f6711923b524acc03b13ce092c3ff837b019a10ac4ac49e785f214a64e2854f0b16162429440cd85f2271401d854f0b1616240668f710a533b841a584e6819b00ec7c28f87019a112475e8f8d0c1a4bf402689e71f1200dc21188e9122e0be42948f8f09ae3e642f5960493cf00ec23e8f9713cb179cb0242f9938a00ec2a7858b0b1216349f4801f05f23e1c4e9c60d088d0be601d89c51f0a0914127824b047a3e4c77688e711e621c447488390a9e13a4aec87ff06f6162c2c493e9004a04b402088030fe6161c2c689d308e63e347458f510b223fcc1898f892bc611f47b38f970da60be43618db693a700ec122824f049608f47c989d302ad201e27984252b2655422d6c03b138a1fcc3ff976885633cdca198fc6807727942c5803b052a0a1c4e2854f100e1fec3f985890b5a13bc9f488c713421c94389801f05724dc43df92cf056116b64e2858b0b1a00ec9c5854f069a05940b789c10b92112c2c5858d2716200c127823d057211349b785ad280527962c5858d00764e2c4e287f30ffe1c7c3bf839712b311cc226489b8bfe3e9a339d4331d8111864a585ff0bc611844ae895911e225944528f9d0ce63f6c4e6889a8ce71eec945867313b10d862a88ca283f301041b0403b938a153c2c5858900764fa409681f91dca3c7402088e711e621c47f2815883f300ec2c589c50a9e16249f4812d28663bcc7ce803f03f2056443688931be900ee1a6803a884b13cc96a43299e0a3d1c7908f1d1da23cbc79b842509e63fba066c54f0b12163430692fd003a3a2a01dc9c50a9e093c11e83290076049c09480cd00fa139c4e085d710a9277e2a789c513821b647fd8fc713963cda01dc9e50076200c127831313be0af43f9823d081a618a4efc9df085611324f2c03b0c8618fc19489df085627142a7824b047a1ffc273844d2bb206fc4f1c37f28b20ee24efc9df1e423fb42f6942d1f55277e01d860d08924bf402689dd13be3c747608fb90bda278608b929693bf00ec2f594330c1a) (q (ReplayFast.packedGroup 6 0x12bc2478fb12bc611e40758f6d1fb63b7c14185e50ca219bc4b0896912ce228c41c85bb10ba25e49978605086210b4061870703a210d45fa41579f7200ec3f288030fe6161c2c58157095a123c74a94891f61055e2c5858d1359048e0398fe1137a162c2c6894b0bbe1d6438289751076226c0918157127231ba0abc4ad1f71048e0398fe10bbe1d644de870512ea20ec44d86b30066161c2c6808d17ca3ee2066c07300661fcc2c3858b0ffe03343bf83bc819b3ee401984491f5625640398fe1137a00ec3f285870b1603342478fb12bc611e47b68fdb050619442f281570246254ca2183970e0a11cc4b98f5502fb181c2dd415780e63f8401987f30ffe3e143c1875d1fc5048e0398fe100761f947d580cd091e3ec423c8fdb0bca03ac76f95e31eda026c32882830066161c2c581bf1de6023401c81232b9e39c2091cfab12b201cc7f089bd09e610b421788831375033601987f30b0e162c3ff858d1c92393428d851918ce62d47f14073806600ec3f2824b0b1608f42c684d51f7e01cc76f80eb1f620334091815708923eac7e384f3038e13947a08fb882af03340918fc7006600ec3f2824b0fe608f43ff81c70f0e13941cf4123819a066401d87e509aa3efc01981bf1e3a3bcc099803f2be221b4449817d00663f1c06681bf1de63c740cc803b0fca13547df81332be221a448b84491f56566c1a48f74819b01cc76f80eb1f6200ec3f284d51f7e00cc2c3858b0b1a3f1c0ab80cd0892048c7d58fb909e6123c49c8e54819b03347e38f1d00761f941a68ef3007e13547df8133129617fc2f189cd05225554446851d0692245caa88f7482af03341a68ef30ef60ac2066cfc71f0a00ec3f285870b1603344a984e51de6069c091894b0bfe055a091c0731dbe03ac7d8803b0fca13547df80330b1616342248fab2bfe3ee2066c0731dbe00ec3f285870b121c7c38c895a80e7033438f8073019a3f1c01d87e509ca13547df8033024611247d584f31de602ec2c3858b047a091410b8f9d03ea304c67b851f19e5055e3b2824e8247252c01d87e509aa3efc06684e51de604cc78e85e31f863e72039c03b0fca13547df80cd09ca3bcc099803900e61064125823d0332071c0ab886910da3c7448b889304fe20dc091817d927e252a091c04d1f8e00ec3f284d51f7e00cc2248fab2b36016442f40cd817600ec3f284d51f7e00cc12585870b161ffc7e380cd1de63b9c2248fab0246254c1a581bf10920dec45e847311f210947aa41239f8e00ec3f284d51f7e00cc2248fab09e61dec7c2817d0ffe4f540918fb882fb1dec3f9823d081e092c2c587ff1c4631c41a5838306f6376a066cfc700761f9426a8fbf0066162c0a7845908923eac27980cd0ef6270c7c281a718e1033601d87e5029e02ec2c3823d048a1624066817d1fb511667e380330b0e162c15883bd92a60e7e04889d08563252c2ff874b049f273478e40cd9f8e00ec3f284d51f7e04cca8180a59e4e3c72039c09d01362762019c0a5006650cc7e3803300e600d4a1998072d7e56cc297403380e60e0401d87e50ff6092c2c3858b047a09143ff8eb303963cdc0d480331dca033427289531e2e0e7c1a583d7078a31e41ef8c4c819b3acc79b80731e9a26343ae97d71e3900ce7598f3700761f940a7803309aa57644f38f4c80673acc0398f3703523c74019814f1e5e0be40999801119221a42d780cd2b5905f63e88f5a82e722c478640eb807611ec3f24073856201cc052c6731d6501de374832e80e726fc23080730b0e162c4a983ab13a101ce4df817302fa277423086870b1601cc63f81a50d1901ce230868700761f943fd8587048a16242c6852900ee3d347728f1d09aa1c8c1a481a52af2104c06682f919263c5c1eb8f0d18de321c6458a13084e0144434886b1022382c62a83bd0bce20dc075884b03aa1ef422c8073014a266a03bc9eb00ed05f64df817308c205f428e87570b0e1a1c28c8a070b12320c2c68c6b14161cb401d87e50ff6091429480771e9a3b9478e84d50e460d24abc80cd05f2323478b83d71e1a109c028886910d6203462883bd0bc220dc075884b03aa1da422c8073014a262a03bc5870b16093c03b475780761f94afc834d1ff213cc47d417d8d0e161c2c5817d18f606944ee868d93d23b920bec51f0d0e00ec3f289dd0a521a347a684d506923cbc17c8f0d02fa21a2346c03b0fca1fec3f9858b047a091434684d50e460d2464083d7189e1d5c1ef840d18b91d5e7ce8fa51dde17bcc00468d9fc23c0427585ef084e57644eb4687849608f4bbf41738dfe26fc230803b0fca1fec3f985870b12247c0b983ab02d205bc2bd87d50d0e1a34b848623889a18343234173937e247c1a3814f138a11842c3858b12a605cc4ae89c71e1a3c7478b8137006e60cc9bd85eb11d223bc3ac87570256245c4bc832f2b36554431184630a3230524aec03512ba252c2ff87592b2125762c5858708c2093e61385870b16200c12783a50572190c4ae491f93be1bfc230824b0b0e162c11e81c5123d279e4f68f0c93bf00ec3f295f913be279c4f6cee51e3a069445849e793be00ec3f295f913ce27ae0d289e893cf279c4f4d4331de5279e2f681312aa9277eaec84bd1e1a50cc4dd49cb8b82191a4e2c4610496162c11e85890b5e1b644c686df0dba277c0e289e7034a) (ReplayFast.packedGroup 6 0x8e4123843303851d5eb6c82428dc31b843ab91fd0eba47ca3abc75b0eca47d2380c40708121bce11c94508dc346948d0875923391a1e34390588d1b19543fb83a08d0f044c08790208cf3374c1c38c648ce7090411c87d7042d031e14a884d047a0dd406385d08cab1c64329c8210fa919463da90f88c5b007c3f446298fee1fb43c046119a9214646a0460584260834051460385724dc22ffc71306b10d0e1a185d082e71f740b945df86720d422c4c0570b1116ee2f0965e8b271784b30458d8726561a2c5d7790dc1162632a83d88b0f387c6e5838718b115f609f802c8aeb074c3c8846e8a8b175495c424d9066152211dc23b049a049a243c0d1090e02dc177452f85ba19a2296c79f0a8914a63f787fd0da51486ab196f31ff913ce70f83831bb113b63dd87b92491135e36196c089ab174c28840b590021fd43c1400f888a003a058c0b50162092a247c69f0cf1118618b8d1088bf1eec338435382de0d4a20bc64f082e179436e92c5257d00ee3cf803a807300e44c08f6883c7078c0ef802c88b720ec2d544598b46168411b8ab888af46ac0d39098886b55d43c6443382be05ac1e34431907a1f7a217c33108b510b626197a085c30b840f1944480cf019c03180a2884712b45b844198a3e205cb6d92950535105605980a288270e4c380440f86125f520d1c1a3081e06a40d29076881f402c0d390068347068c80943bd8bd20a3a032cd510aa23562008c01100c90e7e008947e865700444d94329802218a217cc0110c210ac60088fce8507004419540c78022031a053c011014d0a0600886f284ff0044c3e42518022494a127c0113081092e00892aa848b0044b21423d802251720a2c0110289087e008865283ef0044a4041f58022517a0bec01125f105ce008862c82af004494c415580224b6a075c011250d0306008880881470044128409d83a21e4c237407384b20f74c389382807700443799674801f1f743c14005801e00140604033905661da008c03b0fca00cc03981f70022028c05d803d1dce11240ab809d0cd63b9479095f90a5a4c1c792832911d2578c09188a32d123c2204ec1571e8e055c019801101463b9c224807303ee00f401d87e508f23c8479b89c71e4a108c279809d091e23a441c88f5086616cc22f40a382aa055c03980a30bce00ec3f2847f1e8d028e03980a31296004421088eb107623bc4bc89c70bfe3bf479b8c011e260d347a686dd2aed028e019844901d6011400881f700e6200c0b9847302460d6c7908f251dca271c210848f11d204ac47a8ec301463c34784813f01561fa20b9c03308923c1479080eb03ee01cc7928421258e3fca0aac1571da1004600888e700e5004600881550e9605cc475883b03ee01cc4a585ff0bc23e2a0aac8eb107601cc0aa894b0bfe4cd20aac01102aa05ce479887111d220e40ab80730082053c01d87e51e9a135479782f903323cdc01984491e42161c2c58c27084a0aec7824155802223cc438815700e6010401d87e51e9a13543bd8f2f1e6e3be47894011843e055c475883b03ea004403985eb11d2104c019898d047a3d1c276815505763c14140817c82ab01cc0ab898d2eb61d2c2f586ff11de25e447988710b0e162c0aa8f371e5e309caec819902e508f60398157131a5d6c3a5812b107207dc019803b0fca161c2c5858d08f217c4792848f1fe63c1414384730576183c9b8835b1a9e354c3df95e70a320cd47bd421f91d620ec0fa801100e617ac0fb8eff129507d603985eb03ee00ccaf5806109ae17e47c5894a80233aac03985eb0dfe23bc4bc88f310e223a409580411fd205547f395d91eee1b7c45880112b2a5d6a0abd43300e505560398041029e00ec3f285870b1212f495397cb09d6580a091c05f05764ffa066c3e327c9030e9638420814b12cc6a940739f8e01cc7f089bd0066030c0918199010202947d584d71296177c3ac8705125a1492052c1570246066406180731fc226f43f987ff014a1494499892b10e225d438198b50332033401d824b0b0e162c11e85891d263a640b784f31de6071c1c083a702aa180c71f40a5833203340398fe1006600ec3f2875d1f0a06fc2758ef31f7212f424789bb1f6204c423c80eb1fb6029476f41578066048c04880c30b0e16346a94123818601cc3f985870b161ffc2c681231caa31ac28e8e650efe19146a941239f72030c0398fe1137a00cc01d87e50fe6161c2c481230a5e3eac14095eb00c2135c2fc821f1296177c3ac8b490e0a3a644b989750b7620ec22b889b1f621afc23c8fda8247030c0398fe1137a00cc01d87e50b0e162c215848f08963ec4af184791eda3f6c14185e50ca2048c3a5875d1f0a0af46134123882a1c144b9897b0b7624c42168520818701cc7f089bd006600ec3f287f30ffe030c3a5877f08923eac7dc8123095a123c7d895e308f23db47ed85e50ca22622091c0330fe601cc3ff877f08923eac3c1874b1fc226f41cb84731eaa10dc47b89790e0a17b478e40c3819a00cc01d87e5049608f42c4858d024611244ac8fab1f72164c0ab808d018607d428c84f31cc205bc0e385770aea0e041d38ce71cda180c70f41f5819a01cc7f0803b0fca162c2c4858d1cb2394c3ae85770aea05bc7c28ce11cb613ac1d384bd0c06385a061c0731fc226f4753803b0fca162c2be8589095a))) (q (ReplayFast.packedGroup 6 0xcd404a426b81420ee41fb8a03278217c412785c90c16183c1a08a4300fa0214bb889dd1312548c13c826b06920d1c1998a23304a1a4c5004a438142280c1dc85f12782183c1fb824f0682182c2e4974f147e2694c3183712a460d241e1841c94830c4cc314a3f802e4d5251ed6970c3206ca51dc64f0fc126969b789a49473614c89949a5945a011c04987c7068e5a12365c237042d162e365858a89f71bc44d244cb89f6132a42cd53f10b1215e02b8856813316fc04c47518e8e1d421b3c5cf06cd1a8602b86a08c83015c32048298f4220a2493c815124d1e8e12d9314885b1e8c21642e181f20b823dfc0570f7d28de25893e28a2f061c28b4a358116020c02b802c918f0a5446345838b0652f21a0c341299d28ce1f78f1a8def0f8437b424f8cb2093a34bd7550d2d1d5602b875481431a2c0504a31842608341954a2d802a4e6a2dcc23728b1028602b86890141109e05595a9005a0d0e0ef834283b346c42c891aa821b55bc16e973281431b4422486370c5e043404480810b720bd421381bf038206e450b805701760284053802d308e07645168929145f285c50e41d980ae029c01681d905da0a0c1a189f52faa128a516c92900ae252c38982ed0ba24d7c16e8a01145e50cc5164a2fa39e474487384d723b528b683c90eb21ee43b402085ca929713ac0a58356884f043451382f50da216e4091810d0102022421382ec8a8b55bc275446f9f52434a213c529280a02ec0cc86d10c6e18bc31f984700ae02ac2ea802d025a057c2a2834f06b2071c0a5833b028e0cdcb0b82530c9a4d7c27486d30a9a202c23789cd084e28048ca4427a866179c213907688df153c37f898b137a2804c0a8575129611ba515ca013049289e418933e849702bc059824a8b731b44294810d0102022431b862f00ae1a9436b81850b7206fc5138099251e17441208a29867605343778356944f043436885290b720e5423945b98d4a020404486d700ae16e4512c47314434a3c50fc43312cd16e60128696821b1b4431b8057143e0434124c9870d3e1934a2c82f505da08d463995a8821b287c50b810d105e5bc450e410d8da21124510863f077226743e98a1700ae04340228529012600743ef8c26821b2884177810d105e625494986d30d3e121405b85b8821b1b4431f83b9133a1f4c61386d1089214a450b85150a1e08fc11b824704920e7c9d58015090a04342454a2184521b4450f8123089214a450b8a21299e015c17682f5008a02ac04985d9003e5a147da8349068e0f0c50e4a238786254a510c6d107ee048c2948a1706fa08fc11b832b05e9287e50b86a50c5a260c0494a1d9a7e2e5418b8d0e93cf1bc44f34a1b86f65d542ec4a19a1e241748f98cf523d1285e06c8a1289f3308c69784f9193928566b08d3f07123092509c68b05e9284686c94332355283e4068b348f8f5d543e34769a49e1da2506cd61302e34fa385c1730e1602d2505c2df05dd0d0e02b834307b128262219698940f051c051482986720f523c0c8290f01280e000844a9403280c5004a059a5a346c1c28d3894075edc1f183dd1a7528066558c99193527fe19b83d293fb204ca1f49fb9f5e57224fcd76d0ba127de7418e0307be389a1a1c2dd06860f5a4fad59f18e64d7a4f9c5d30a25134e05982e6805300a426949f19022006c2cd49ef8c7e1cc21d0c73b074127b6193965090a32144060467787ee208c33b86d286e70f841b949eba196447c88b90bf092643b24f4c8230fb1279e377814c93bf18dc2e849ddaee2049c1bf80f105160ccc01646d58c7e1b524ecc79b0181275e8069433203d19a63fb866893a305ac0af802c8fc3179c3f049cda36a271ea1990e2918f213446349c5aa2e327a4e1c8c328a524e649c8d44937f35ac617851b1aed21c6198887092971e4c69945938b76164c424c0432075063e0c7894a8e871d0c42449bd9952325c1c28c9a80d301a40c58446828b03ac0a284ea937717642ea83b8936716f42e487269337110c016498da242069483f46cf8dbe44a219ec829067a54f436787810d3e26c24c5cd2b1a960e146be498986620dfa4c0c9b7183125d641187d492e709fc11e83568d031be41a846778cee1a04313888292d309745c247458e8a507a4b3c2471fbd0dc61238371062507161b881c492c31214245895d8ab657824adc11725e9256628580c09297131c288493fac8e134ca5649399842146c6a0493380fa5072496cc391b5e36e2495cd350f2635da493c817101a3a7a48fc5eb0bde581c8a148fb89d6304247cc9af1b4d00ee01d80c091ef0c2415f48f58ffa1fc43c148e78e8e104a464c60d2a9d217e0aa885e8cd319a441e48bd8aae335239cc7390569226e23488a087330e641644251918e0942441c7450181018e03182b28c5b00743164871872a507a436d04328664182435d72b056521a612d82571735070e1d581c28cb7196c42fc7a10ba118b6009862c90a351843a185d09097387c62c89271c2d19e633c8e469093110430d483797a22fc41c28bbc8ed3373c3b48e3e90132fac2a88bf290071e942e847ff87f20be497847fb97ba12b45f647f58af61e7cbbd47f3a6be12023f2ce2918ea0e0c6f047d19d023a242ab8cee8e8b1d143a085d08f7b2fec42842e385c617420cbc0a328c2065a3c6d7f92dcd1da61c38c5e8387) (q (ReplayFast.packedGroup 6 0x5f202ec5011ee609f201dc00301b2000c4d6807d0c72032c0508045147e024c1cf805f007608249ab951330c603d40be93b505aa1ff43fc88f503d20d1cb9e403b80fa028401d9513083900ee4d6844900fa000c022809300ba01ec02f839f147e047431886390196028427784eb1462150426e81e908f6173c39b84a5028a618c358882d00750516001804505aa4ed203ec003019626b40508449008a337c03e82370472047c51f8145041e4d5c19584d50006028402292372de21fc407a44d5800626b422480a1010a08e408f8a3f09aa294a206c693309907661c889fa828b000c03e811f147e08e412989ad01420214224861d00de0514206841d246e30440ec8359094a53b4254838108fa0eccbff89270c15076620e835906ae0e441a2946b03b110360018045023e28fc11c8237135a0284065844900de533c3ef93f10ffa03d43f4821fa46e07620a2c003008a01f408f8a3f047226b405080850196112403784ef08f612941e1897f299e1f7c3fe88fa80fb26b400180a1010a337c0658449008a04740a280eb00fa087c104823f26ae0cac26a800300fa4d5c02280cb297e0284613806f0b16103451684068b1702842c58a41933a0ee43e94145800602840228145246e19d43f880d901e9051600180d90006051408e89ad0142112420e8a4109521fc42064a41814210740018045147e0284065806f06b21034516c3910fe223ee3f481d8828b000c08e89ad014202140658449008a051403e83c30fbe1fbc3fe840d01e9032e0658a2c906720cc2a644d5894a5b5c23d8a4686574fc426a84c311f61384b1a40d3884612ccbd8407d80fa034a08ec241023a0caa503c71f09dd046608c969693f742943e349d98d8628ea4e5cc071d3e12bc73549ad800603644d64143805a050c503450d8a1a112a0ecc1d9076526fe8ed91dd0f6a475a4d6c003008a024c030844a84130114104820f073d26964158eda880b10146154827904e276249cc4790ac2578417749018ac25372441cd5d1abe12cc5ca4805a43a50cc8944365894a0d9425141af835e0984bb04783827e5a8a211cb7308462da23bfc4a5094653b411c824710091df62598bdc8e170fdc441458b808e26943fe80f489f35bbc4a941d9814a29340ec44c9879e11deaea834488234bac69642ab85b20aaa1e8c73d0d2d093e6158a411a8d08c63fb87ed0efd03c6078959e83b3349c6b9943b1855000e00182f481e7337c23b40f1b17a5782042c5c91395000e05080f101e6140c0018001089618c412780f10002112c31885f1014203cc281800311ea1044c1880852ee25e9c1e8807b0b9e1cdcb95870b0f0611cc4059713000608c4bf997af0be2000c1188cff15ae07dc0ec82eb059627d41a8835918e628ac2418327029e153cc1e8a01137e60541ce86f709f212b469b41d9af5e000c1188cff15ae1f4c0ec854f06b231cc0a7983d140226fc49c98152b025ada0ecc1d9286643642c890de8823015c07a8095008e13241aa424f8e1e02520fbc56112020252079c0f100021044079417db0c6195c07aca2d147e1fa4c3140f3849e07dc03e80f130620bac32f8057008e00041cb823b15ae5dc4225823100f611cc4a38c7301e627ec0bb96ad01ea5c4cbca80ea81e70ea467f8057070219ac0b2802d01e60b5c05b84a50906162c349854f02fa1e2c5009825137e27f449c41f7849e0bac02b804701e20ea40508a2d147e618c9b7942f0fd21a44a6387fd0cae1ab420e83a90a0207da127c9ad010a01f400080f1014208ec225824f0efa015c1758357128e0cec4b9802d05ae59142c549ad81e20ea4050867f00ae000422589470c370d5c264c367083910e6144814b2ade0b6c01643d18c6202520fbc347147e28b402b856f04fa07dc1e886fd09c21324745426b999233c41ef8cd281e309ac21c80f11649049e25689ac81e309ac21c82772a12028430d8be3010a2b5c093930901e603c43f6950b2b91186e13583910002186a464d225286644c230dc26b08725424aa493090fde1fc430d805704ee2b5c09380f1149e572221cc26b014210e498b8409080e1fc411b82390002280c9e088c90952294e61380a51491294625984b11bfd293e6398094949b10140768285171a292e18d8d0691f7591c9b1809489b733945c384af19f510e613582eb0d261a4400092370cbe0e0451f83f3014201bc501861d27825d3c2e4843929da12a425182410472091c23c8465081a07dc46493e909b6202c39388fb07665c0c305d2911ab510e6050923708720294c048a488873182c050974f246e0e4451684392b92029452483b30f1200045168057184e10c4287943d008e3a2c26f8357064e292c202851f01d9292e6538d7b1ae6349c13d8c2a887348dc0508371119210e46138a49a42a50cc8904439a46e02921d9cead1af10296b5083b32d4210e40524a4789ba139a522c6e30951290e32b831294830e246bc4a238aa635c24abd4e30dad09ae050826b1406288c4ce8a410be25d3c9e0860f2e265dc446487d31c76255c747969a9483288c4ce826b0fa6028450193c10c1e17c4ba78a4130c60c4c11c94bf083929060508a032782183c2f8974f30c60c4c61382471191288e0508a032782183c30585f12e9e09ac1be82472ee229024eed26708950aae15585d093130de43a087268683) (ReplayFast.packedGroup 6 0x2ad410e4ab98c2e012c1ab843909d52ade184858c956b058c0b886d682870a544268289060e0a7c16b81429567033c06d802c82cf033c06d816690b71f243e6871110b516362c6969682cf09a40b389708c27129425180ff0c252ac614e82c291f32fac712831d1cf10c66ba49691063223e2557c2c32b0e1142556d0f5286647622cad7d721ce46247838594955712b42598bce955308240a24aa78962386a552c42318d612c46444aa38d32253a550c9271022206c75148c181f6230254fc16f07710d9e1a3836695032a045bc48c7895a2e0242dc8c710b52a1e400851292b3084410580a28a7f4d6c29f8959150d2a765e88b8307ba2f1a54dcbd117e60f8c5c14a99824250cc78a4a95848a4f02548c5d906fd2a3e7168e87063a2fca546d0ed28664742545d0f928664772544d03d022243b2543c281269127164e28d5c950b43cca1991d6921b004c4864a8197420f845c74493a2f646349048493242529f61d78002900f45448e69189100e474a53dd137286648aa428c4db170a12c467148018fee1ff4400885094b70e540014435886a55ba4eec47313b921c619888710fee0f5252cca170d66327c52d8b9514b235746b1944b1a6129e6327858894ef1e7c2a645a5905e1692531ce271bbe0e147404767902e59ac40b876691a3298c4684a6f8c4e1f52535c011014602bc01646878d0e044c08b8ffe8eab208c3aa86d280db17540364a6382d2298a533c47b303123460b488d094cb4ad43384a6381b6033c2ea934c882b02bc20a47e983ea1fa2530c671259a0ef251fc48b147e12124e0cde3070638aa0d0c5f91381006e408801b0341297e13281a08d031a044f24a5d81be1a5a52bcb8d17422e7c5af8b9b101a29561308106862b0c545ea43e797222e6c1f38ba0945f2e445bc83e31741289e01e9564901320245f64a058882196c428406580ca0b1c2578ba08a77038429d49cf84ae2dc24dec26504b62d724c5c5551d310d8601b804320150b1e2ab836085571a2c16382aa92330c5c1c28d0685570aac368474f868a55bc74b4689905e5bc2230c4611a810aae155946f105e16842b49317145d16262f48f03052111be6ad8c250a3a358222ec27f1625110e135925f202e045c8cc42ab8c6e0aaa195c6a512ad0aae195846f13ee110cbbe86b100ae0aac9ec4443ad020cae31f874f08861a2423781c902d2053c99080570c6e18bc1958a27142e14a4a0289bd2b32262c22e85570f46250c43d80ef140a015c639858905ba17423a7c4432036453c0288918888711bc0e4816902de057c0b5805714aa1ff43a789cf0c6e113499384430c9a00b4267857b090d295623781c902de057c0b58057139e1b4c3f792d90886294e062802c8d1311bc0e4816902de057c0b58a2713ee4c8402b834b018a1754016806d0886611c34489cf07ae28aa4f2c3512b7a0d62237c63f08dd24668d791c513ca46ea30dcd49062e345a237ca171e32186c47d846f0a52400c4ce89190899186e237861d2036471450b80570d1246ec08b8b9b173e2d7c5d088112e0646743dd87b72a8911bec04846f1e32267430d8c269233037c068869700d61f1a30dc9190e8e1a94a71861b149f05d4282c0df009511bec04862f0c6e015c2828c270a2213142e8864908dd186e34b80250dad141630d8c270a0a309c0b2817500ae1134221802d01a224e6242893909151df635288588c373c643178637142e015c613861b149e1a9418980990ef9186e613862f0c6e015c3598a4d0ba2192430d4a4f98422d7c18b8c1a88df1acc2374a4d8e2613142754a47848e5c2a51fc4650af528c6ab5829088df27343f0846e936f4654a1990d08207040c0754981999607c428f80a083e326dc4c08c6507ba315a050c1f10141186e30d87e1203928b62f489a093f709cc3d849f98316533caa782b293ef08e49e842d385a62e7a4edc44300d9272e85490d5084a436a4d6c69b0f4525d6144866491f72d7c5cf838917211fa6a2685d08f8b183cb20477d848e27e23a4c4eb09de158477042f981820be43a44737803a007cc13801082f305e429146658eee1c3c3328157048a198c4d84665851219944a34709aee64d02381c5f30c8d1b3e4a386cb8cc619940ab46b1ad2e11322d7c7090b5e1c0a30dd2fb2031182e30593c08c2f05d44ed460b8c1a11322c5c23726c5150e96a90a88a234a94933850f0a22185cb4f42ad92320ab4b4b82af0326553a2a0c6e3094502860508dfb07c2391a118c7190462195226ac569091509ae26a826b1c5a0f846f844ddade262b458944d584d60f8c1ee8e08873f2fa45b5851d17e10cae3e28974862b300c1ef8bc8843f178c6f6420f9d963a12104cccb048612cc5be41d999a212bc5ed417d8f7205164e58145180612c47334145895a12cc5f340cb93ee032c7b7411f9c4638ac28e83c4823b1b3c86540f587c63802065c4ad0ef902860f88cda80fb0c5403dc6af2fd5017662e851918c5016e21e8542807708fc36540038076000c05080d907f20fccc31403b80ae000c06c803b135a17cc00180a1008a016c7b9870f02f9016e00180450126016c02f89ad0be602842248085148a290c0be806f0006028402280cb0126017c0ec821e8077000c03e803b023e01ec107805d26ad01ee001803b023e01f40018045135a18e40508f730c36)))) (q (q (ReplayFast.packedGroup 6 0xa7c36b408f8b421bcc2d1404b809600a415e8003037e17c432c83a7011a02249e0934f2e9e1d0c1a4808f05020ba40d79862811f1f243e68723011e09123a1c04b00520af400186590be25d3c9a78089011a0e9c0df874306ad0a060258029057a000c04683a705011d0ec31841d0f06216234ac929000500a6014844a813f178404f4659875a29f219fc8c10951083e9288abd198d032e397817f2d9100a6025820f019619643fe804b00060adc3488695067e00a433946958196012c030807b0096000c1d680748ce7022c51a865b85ae2b32065c04b011a032a305c289093e57822fccfaf2d5a27ca24fc02d1182226a065c0cb0096083e04880008197012c00183ad019504960928bd681bb0c543de831b1d29032e0258003074a0e4c15b842b0d2601bc1c080dd06920d3410782e9061e032a107c5f5011601bc17581af01971bfc02b8cc724a214ac0bf872f2f9a1b94c2c97db2eee38f43a180ca835f531c189885905ae0904123814d2ae6240424f40dd8096000c1d282b701ba0ba4187847f01a228d456797ac81bb012c00183a507260adc34980dd0116018417583570872050427597ad09d60d5c02b831310b2534419d80950bf21104107414185b60cdc51a40dd8096000c04583a5056e1a4c0378381068e050406e82eb0d22197c0a780570856331c92897db2eee38f43a1843b012a03c439f893f09063ebc2a785690dca249c28f81ae82830bac32f8057298e0c4c42c82d50fae08e4123816502821a4430586750fde00a456085f9041f09ac1078a188c17015c41a8a8712a629245549824811f0fe4bd6408d811e023400145d39a3235ec18d8ba08b874d2cbb344638c82506c566421b8ae2038413782eb0b861a8410d404b88c661640254463af82118a2d8c4df2ae5165684881a5203d164691b986288c7114c0258463246e191441596f1083913f61cb926688c7015c02584530be218741c0860b057218d427e82e9246e19fc23f80d101be0254c44844d0b4216441b3842b1016118a27ec04b246e13f22c8c30f159a06cc3fe802888c7331c92884631c7913f6229804b0c1618d415c85f105d613f424185a10b461fc411a8239062627d227ec04b08a61a4c17582cb0cd60e042a7856909fa5eb40d5c80b288e09ac3438a8f170606ac5e344fd85d6197c2ad85690a9e182c31a80570be21744335867504a608d4639826b11f21a1c547879113fa2f42107c11f073e2afc18e820e886720f496c40d9822e044c80040af87ba3812025c04b01b202ba140c5f107560ebc21940af88a602bc7b98280815f012c02b82e908a617c433f80d101be02bc3ba83ad0c62251c27ac95930c510ce9a7974f061e618a057c04b01be034433f805705d2114c2f8861d07021134306809527820e4c1b381b3015d0d9e41e893e862b24b418a8ac318790c564968daf1b650a061d2860a820f02940838a568097012c1d484530c160e940254197ab3e1dfa092caab17a9012e09284530d26012c0cb867f05021e2420e428185d60a0416a98628503015c4a386d90ef61d2c50089d7151610741b38594832f012c305845282fb0c4c2199406815f1b94928852b1c7a113421584f480975f042298645009602bc22980570c6a032e04a87132f59012e1d580af08a61a4c17580570c6a025437586ef00960ae4a6382d50c3a0e043c4834d0076144c22689530856400cc128a49062a108c5f2840b08c6583a025c3ab08a60bac16b82b9298e0b541fc8693015e20d432f80570be218743358635012a09fc34a86eb19fe015c389834d009624fc4a99003050260945be8144815f114c34982b9015e0eac06580dd8f125eb2065c2eb0cbe1e2402b85f105aa531c33982d706261a843fe80cb01ba24fc4a9900314f66094464817d14a9032e3fe80570ce60fe4226819712a629240659824832f00a42e9804b2c8d02be1c983ab08a6187405786e524a2331c295851f134e10640288196815f114c34982eb00ae18d405783ab05720b54a6382d71d1607dc27e814504121a1c54298250b222fb227eca4913022a32140d003304a1d5c18a40af88a60bac32f85f10d2611e41d5827d072620d402b83810c6a113404a8281124201d40578f33024f1b94928851f198d02be175865f089a153c41a80570cd608f44b980af0cb60f5c16d98bd140a09042bd88a11572051402681971d2a1ef409386871c620f8c4284197a00613f2057c14f04fa33fc17582cb2b92134c00e8025015e065c450878b028a08244fe86870b622dfc0ce8bc4850318d41d582eb00ae0ae41fc82d5298e0b5c14087fd0ff21fd40258357127e0d9c4a9826b30491fd61a386fd0e6e13843fa89d285030fe41408ac106e22a1a567d7bf09dd13f627e922b220640a42f6929689fb50cc27e901294ab458c89090332fca48524acc44d127e06ca490c3930a0d174e0b885d312b1141e3729251198e14ac4908a5489eb1cbc28c81830a0e49fc27a406d80da00b2566c3c706192b2e18486d69317262c7504ac9853e00b2563cd7d1aea155c65441078766292c2029703020e02e2525ca4b1a4d2b16836810f20692b0e28c851f186d1dae40b876a8a7f0a0429f4ac1a5e20c4a55fcc7516d60c741e24abd8a3a38f210dc21b2676134a55ac2e906122ad2265c4cb26792aee01b8041200d2ae61448ab8956b) (q (ReplayFast.packedGroup 6 0x6ce0d980b50d165eb20d9c1070cfe02d4025868b005217d47c09337262e54e420387272ae6585c11a834f18e63ebcae482e708fa07b42494107805217d402580b5020e1a2c20e8f730e4e26ccb0b834f266e54e42038701121a08dc43541198e1e251a083c68b020e3dccc314107816a012c34580290bea1c9cb0b8741069e618c99b8409262e54e42038faf101608d463995c908fa07b408340b580961a2c01485f500ae1c7c389867f012a046431180b502de000a08cc2510582186422540b580960d3c01487130e3e1a2c2fa80570c46000c4948081011202d4175811909d2262c241411985d600a42fa868b0c46000c59488350cfe1584000986308960fe416a87a9152902d623f80d1118e13a2025c68b009500a6349868b005101a64968ac4805300a402b802f0cfe1a44034804b06a605bc3a493850b0101a6014802f00d2012ca9c841c80f700b406882ea80d300a4017804b01220b2431a82bf089a01ecc449553273211e4ac3928500d101ee014802f012254ec02582bf089a01ac02b80b505d20724164883500f6120c05b835102d6143a03dc091089a4c840e486350cfe0944348975100d60a54426857b0cba133c26c853f0e8a01ecbd940b5859218d433f8251057e1a4417580df01a2113417f8367036500a602b80290d0a19ec3ee830280530ac402580b500ae00a43228119000602040fb82eb06b2092c0b041f788fe0344277885509cd046615880290c8a18c402580570a0607dc22684f505d215c4241835909c204622b8c05708f202dcaf084ef087e185a27ac0290be21914318867f0096015c04a85030fba0bac06f80d109e900a6014878485631a2c025805705621704281841c823323d4226811930c62b04523831285631a1433d863f0fba1e02137c9d3089908f6455835882e719f40b941718ae2058c0b8925d04de62fc241823d0562619a334c82b0f0d197623c8a770af507ee464982503f64194a1990468927103c24945c18c8a1e122c1ce5117e212c474241039f5e040c0bb449393d62a34a1984928b031f243b8457d850e216a264c7a107ad02ce05984c887a30e5c1e8457580ae290a07fc0ff28f515be2c78aa087e70fcc413409980ae02622b3c08d2f8115361c98a5a8a1f0a2c2be44278512109a260c387098110d62e0893e8847160443e400985120022162c7fd0cd10a9e2aa8574818f0a2c063420b87de160a017c691005e06ae0018622828728d4226402f805e050c33f86910096038406f80d106b20d44bf9813f09ce28d44da9732805f050c241865d00ae1a4c348804b05d602dc1ac8351041604fc51a8453136a113415f82c504a25ccc03595870db20ce437c86f5005a2ad401781ab246e101c11a82370a92144c4a99003101223220d5c1ab04d626f415389fc881f3dbc34087fa854f1d7454542518be2275211ec6af04370d0424f421192e633f4682855119f1082e27397330c6a0b041528175054d06aec1287d3119229ec1fe87b90cf1050e0a1923708fe11e4349867f0d22012c17593370812101c3f787ed046a08dc1ac83510ea604fc0d5820b0af6254c2a693630869082e203823708121fbc02b817509c2144c06e87750e0106ae0a1804b08121fbc348867f080e08dc3a9835108f207b499b8693246e015c524982514f61f4c26d8be5028a1d6c1f08a390c6a025419c8423070e21420a1c47f0a9e19ac02b86930cfe1a4402582eb06b20b2c0a198590ad25fcc207821b008e113415f81ab2b0d050e025835906a204fc23f82eb0d2219fc3498057106a082c3b4827d02ea08441288143028228d44c089e505ae2a6403a823c8287113415f81432b0d09461be87511c75084602b8a49304a28141be8331041308242e1420b8d2620d4025835906a204fc348867f08fe015c2b785670422082c0b88e5d1432254c12888010a1e0afc22482c09433012c02b8a0506fa5eb2502ca4905b61f4a4dac635089e1864161421b86a21a4433f8335058a086c04597f289e726d427949fd84d626da4dec0a113ae2a2c4db8bc329a62a224dacbc30a4212c463383892ea513ce5e18521096213cc6374341887e0cfa162c2c50681269e2048e0d080d07b620484070fe207b244dc921305521466e38a511771108e2118a5118a5197e0a586fb1135136e26d88510966197a4c5c0b7118f052c016465f89b6231c4284435886a197cb99476980ae1a4c33f8691009620d42074681896626d216dc769178612cc29042518cfe1a443a88295109a019c01682eb0eea0b6c340825092e7262c2ab85531d3524b608b81132009248613089bc91f328d416148c1853a5b0a3a0c5c90e825dca44dc3c70cae0c4241ec14105911f1ea7182a90ffa1f1a3fac31b17891f5e8729433236d1f3604489c88f931fbc400478b8896114c030936c8f13306c68b83891a15188e31184528e170994b8a437d86fa527cb82949d0fee1ff432f863d0e1506ce0d995868eff330c677838519a51dd616b8ac885c30d1417082b48a7f138429f440f86a20d6409f97f31f5e5cec023942f05d60afc16486350ba20ce4207823c86fb527c14e82d7057e0df404585d8858b18d415282c48eaf2f6c5be8bcd07ba2e22355c43d0d56128a3a1c31d2df11bce6528ca90a323282309d2852d2e184a21cc6e311410a9e21c82a72e650a0614f8aca835f) (ReplayFast.packedGroup 6 0x39ec234988930da06cc1f583e30a9e39bc084872d13a2229c6ee838503060da442285090dd20b3c09b81d1116d160e59488431c95124659488431cf1105e46f896d11c6236c46e98450ace089c0e987910aaa4fdca6f8455250a160c406884d162e38a472783eb07c614c424894d711121cac20b484d89620c7470a4537aa566164594856703322e0c5f9884317d648dc5e88a9b0072159c5f98b83153614da421c55b311114de2b38bd104b261144c9841d2aa620da01cc5550f22074c12c88e310fe236c47e820327ee14dc09980388417082c6e6483f9652159c91b97ac8d1b0fc455143d385aa0f4c120868c878b20fc72f8c41070a0f1241fc9c118ed20a645682868f9717a43c041718f965f6c0b846858ace1a1211dc72f0ed5001e003823b0d09012e02582f4810f01fc043802c8e13183c38448278f9227ca404c511147919c628c982a83371edc338819b0b5d200691487b7245515be2b7859a8fff04b401647958a3a22c2049c08d01250df61be96488cfb178443b455d943e0c4a159c5c92efa0aca21ac5cf08690d0638c867c860715743ff41d58f2a07520c2c5e7257d0086010834082bb06140ae41df83be27fa0a3c25b060502ce0a380b28e17099c2b3870a8fd317ac78f42e1803a0b822fccfcb0bf1175e02b87e8886b175c21a44239022108a32fc28b0cbd0d0600983408cfb0eb433e47ff8e7a104a39cc82b0f0e269439c47fb8aae0066a24884300311f9e1c980f68fbb14a496c47d58c7a27523e5c25504ae09645b347b980925fca3d6c8310f53133494945ef8bde44942f090fe8bdf178c2f792188f0306a4267437992520862031c24706f6018a1bbd38b06f10d7e203835f081106460c883768eeb292c5c6477181a2015c3b4c08113a1048666c874316fd001e05d8007286604823b0c5670dca38f428c92508eb70af4001421d8556618a10cc56730c5075ead182e683ab0754a52416780ae059a054c26900ae086410e93250152075c02289c8819f009c0e4856700ae09a40e380890baa0ed4c318029019e218a3a9c5eb0e0d1ac62898446841b083471b468da8d2267a33ec6b10d1908c633e823089a729dc1208313284e134a3a2cb9f1736125428f92d916bd1d0615b80028e6f15347ea471785ee0c8a373c5e32a6500c642e80308dc7159c01446d5811a00a2033c067310500663c983e1003100ee2898057110a00ea362c0c514691ad618382ec8d63015c41086330c7629ba348c7df05d70bac4cd4687805a0a8c1a2415d82ba59622c3c0570b0d1a1601482f48d031f3c3e58719048a191a33ec0570fce195233dc693292519e62f48a308cd30b0400141098456042410144b7896e1d943ae91408c571d8460245f58bea18aa07aca1701e9197633481950fb9194e1b58295298d18c604383c68c5710ec5ef98b1095117d621d81ad8fe21ff4b3f41358a3e098409a81ac84df09bc22945878fce194a2c0c5ed0bde46da2b8c8130f850d8e31c83628a7f14fc6528d771aca130c185453f8a7e155c2a98d6b098635c229fcca11956130c16344f5856e07b2279c559098618ac2d387f72de9133e01a9534899b285c0144411993610446a5449b84f2503a249d0e722a2561480f4483830a42b223fc79d104a1f5223ec91f22150a1e143806b005911e6b9b966d0dc50d4e944835287f31c5cc2543f78316071a1bec5eb107d0d9e8ed90232a6245521a9c8290ba10c3635a87ac861715542ab8d6c860709544e742ff9a6e342418d8b8e84930b74176421382461ac2106c8bd19b9076649086e681eb03d40ba816f02ca0d1c0148057018a14a436a802d282e1a0c0018249089a0ee44dd806b06fd03d627580290da218bc31b81d901ea0e54086835681eb076402b80290da218dc12486430daa13bc00183b9089a0fdc07a82f5019e084c10680db06ae26ec3c18a6a81eb00a4368864300ae18dc12486d507725bf41fb8003089a076431784eb09de1a24282827d0e6e03d424280ab06ae1e0c01640f5a6be02dc07a41d980520bb207ac4cd005902860ec8ccb01421d5c28c84af01ea33820ecc1d91995092624d824885d7009426389f285630a74a634125824a38742598aa684a3123425a424b8cb2114a0fdc7ff062507de3fe831f06fe0644b9141ed837e000a0d9c013003e0d020b8d621181d058e2908bc3063a12c42c341079406114a05ac08112e100a6349802880f700941a182e68053012c0148057020e06cc0f680950de20d3c05a816b02be024415f829f0eea01ea05ac04b0052015c08381b303da0254378834f0dd61bbc33f80b50bea058c0b8847f05d2037c07080d12e764f5c09d85131e1625642d182bb04720c320b8c16303ee00a402b804b020e06cc0f680950dda1bc44cf834f0dd61bbc33f89b106fa02d434582eb02e20b5c0fd824b04a2022c15d89f3298e0ac4135811f136e0c7429042b18fa613cc524425184d61a1a125cbc30eae26da0fdc26b136e2ab454686c50a41058e0fb804b0052015c08381b303da0254378834f0dda1bac377867f13620fe405a868b106a0304357816305d611f4249416387f20c2418582bf0ce603ac0b1827c83ef012c0148057020e06cc0f680950dda1bac377867f136202d42fa9337262e101c4d38235046e0ba432e85490a26254c46481fb253d07b631a82a10581))) (q (ReplayFast.packedGroup 6 0x5c321800325e620c42668401142e400c47d901b20a647148dd803121b914464ce94e30d2d005e321800325e61fbc155844d24ce01ac32f82d714ba190c00182ab0cbe0c1c16b840125e620bc226806b24ce133435280570916121428889d312a618dc21c8271002e200a288c511115a4abc37d8ecf0a7a1414305465f8c86000c155844d099a2024c3986370cbe037c177461583a208cc46a83cc87870f0c9a241f3aaaa225400681f28be34234a19907685270e44c48411182d23b62075c04901d60a1a018c1110bd20a4c94b8895001600c2223c2f5018a036c2094377a55e111c30a83768b7f015c38987250c9916f692187b72489031e30785f1018d0646151819086c716f42df8362908b1464c3543f5846a0fd20a4c1491735210e01482f2907f4e2c0358414906704fc36b481584c625da19cc33906ad0f4615483d09007293c36b449f80ae127a3f5c0d114151f0e3da87bb23b91e8601a90088f1f4e4c2bd452d88d614b2267c5e9099d1e1e22a81d48eab2584177474d8e862f02395c4cd0ea91c86a1298628ddb119c2a0465780ae1932136c2f704da195a346c34d05810176718805d0a36147c71a43c987921a32186c3c906191b3e1e493b28d9b0f24aa346cb8792222a119c3c904651a061e488448ccb0f24433465b87921faa302c3c912a116b61e4894e89e70f2444444e38a1e286a0e2c473038913462f9823d0ba10f6e27196ac81ef13cc3f780f687930f6ca1983c881ef1fb407b42178bba4ac20c3d0192866402a05ac013003a02d2051c057078e0b5c2ea80a282cf05a476c8187264a09a40b38216883b159c20e425d84ba13447b98a1c89a313442b394172f5913467b9825c89930ea4c4844c3897a537a12ec25d282e343a039c14f0a9e01ca12ec56704ba365c6d4831d1755118e2ab846288bb0e0499b4007800e215212ecda904ba24a461a425d8ace00a45d58d0f1b56066412e92371b4e26bc259986b074a624499b978b1b5a32d46c18557085e118c6c64415805a1344126439b8e421c44350433d8cd6118a058c2c30b1a0b22003c00701610ca6003841485f3001c3404067800e019a081c007020505ce003817285d3001c22e4283800e181213fc00705f109de00386ca8023001c0084245800e0a0a053c007014d08f6003827e82af001c122413b800e055a075c00701d5030600380c08147001c05140f7a9c2130cc0e407f859203dc322800716261bac37685f32ae6585c6e189b301ee01fc05582890c860ba415f823d0092038450d9707121a04ec09e807b068623dc18380c1014609dc98b86e90a921adc32d88b30d865a44464427784ee09ac4db89d70b5a2a3213bc27904ee20d208cc70f0d9d03de003811912ea01fc0558dc3162603dc4b795a88233038408c42af800e0aba08cc2d900fe02ac08c80f6855f0c2419441198512046207bc5f3136608f45898647009224341389883055501fe05582890ace54e407080f7067a274403f82af05aa02041cd8b132efa28044eb89b7151a045c169439b851202ac07b80490baa03842b389d100fe0abc04093992a721caa157c07f01ee0a24055833d13a20ba4040804906961754a9c89b30ace0abc4d985672e565dcc589953d30c501fe07b828901560cf44e88dc3069601fcb8e82bf16260a7cad4932109910cf619e9719000e0a24365870f10a50cf600382890cca0e6c2b3953905d20a2419e98628737038407b82e905aa0e6c0a795390ace02ec50086cd08f64a14c228fa1014a329c6b9916d1af51b363a5988f138a47dc87991f90bc6556207bc34f01ee1bc436686cf800e0a2436746cd81ee009c2b3953905d23404366841c8dd315ec23d883281ef03844d98dc3047a17cc374827501ee024437480e11366370c11e85f304ea280c07bd5390ace5c7439595a901ee0abe157821c8e57271417482d514022a142bd93f50da2029454646e981be02ac14485d5038d1ade94f95071cfa155c73b465ba45e50cc89d45d78e9a27c2171c7f710bd07d635281f50c6e18bc17185d68c770954b714631a1ee50cc8ed4015802a00940d74537802a14da308c3272dd1160e1c497b886d7238446e88c3119e5b541b54463928621ec4a088cf08c653da2bfc7110e4217422a3c5ff0479003e3c3863b001d14de012865a835f06bc42c4509ace20a743fe82bf0626063431840cd8aae033209ac51f0f4625144c28699129225042ab857f102a0e1c13d872f02fe1e34b6d954724f21a3409a86010c3e1e3c2a344ff8fce3b8c4e844918c865c6a231d56d2881082e1d6820a8873016c21c441781ea28721b4d587254a4e2a167d091286641e203dc0570ba20b9c3d0807a844f186c48c86108417015c39e84ff121646e4152871d0e1e200a0d9c2d508c50426b8f92370a6e6164594810919da0c7466941098a6e54ac59481091c5a0c7474341098a6e095cc228b290ace06cc0848e851c5220341f18403083a554cb5441098a6e2ca4258831d1c2a2ca429b831d2796089c2aa879103a620fc13a952b30b24a1422a93f9127a24d4440899130da388c084944704d504264078257021208043e1814f0d6e229c10542278a6e2ca424884b10b06586c18e8e24836714dc12b883f00ae611413a8b29044e238447188dd124a230c43f8417092212c42c194ed2c364a14357842b1c4a) (q (ReplayFast.packedGroup 6 0x20402b85d510aa071a0f4ca1d002e10720efc7850209073e2f4924c831f07a400841438dbe1edc3a940ff86b6499a079c439148903b60c7814281970e1c06540d5870e18ea03dd1272866486a032c6b30052019491b80a502aa01ec6b684b3173101ee20680290a76019491b80d5194a21a45cd86b3014a015c6bb807b07c234d4a3580ec80f748dc6bb880f0a7632940aa830b03a601ec22a93f9127a2204089820280f714ec65281550616074c242928501fe02ec06880df00f6185c10182a71a6a21e437f88cf13da0d5a06ac6b300ca48dc05280290a7612cc5bc840d17420354242845508ce4fe449e893511b6220446b899117421e445bc8553103603cc5408b8f2c1a4ca424b965081e7015ca35842f17162e341e487290e661cbc5cb81052eba4cb426289470a190356014853b16f2154c2068ba10f22074c91b88691036015c05d80d101be0354540946b085e2e2c5c6807b08aa11ec9fc893d11b622041e481ff0e5e053c503810480f703fc355802d0c2e078c0ef8337290601ec392835681ab1e440e982a72a361bfc43c893501aa537c22a84bd01fe185c275406581e6103403240f3805212cc0798455301606c2079c4b301e606c20aac561318103ce014853b0d66015c08494bf2de215ac28084d5301608e43f787f1020a034406f8155039e03cc21582eb0e360e8cb7295c48747248c49b831d19364fe46a540f3895203cc22541cf863a350a0aad61b07450196014853b0d662de45c88ba1145e019422a81550ad20424a5f96f10a022d7c11a87ed020a160c47088e3124a236c9fc8b9901ee1524baf8b9682ab11545bc8ba10d6602945cd84650aae05545cc40658052602c03280a482ab2e445bc8ba1145e1e449fc893513221b0c2b84065a50a618a00dc7230e3e04147c880570e4a1c4c2e885bf142e1bfc1f3842d00ca25144a08943129a261449a896d11ca1daca7d87290fc61cbc235801b1a9624ec18b8a011a32511c0aa401b8e16015c37f801b0f8219ac50082e307aa0d0c16e81cf066213ea0e7c3d5290614bc19881cf08aa14e4691446b8a7e11ac1638a23195511ae2a780570a5910b66528d451aee1e9412c83e3102a1f8c507842d0615019650b870b0b3a16642a787bf090211ac23380648f4b32946a28d771aca0f8c39688148f430b5c05388428e7f08d405a46bd86621f9c77181910092078c75286968397072c8f841678112059a05ac057016911a623484848b8b0edc2e0452f8f4a14ba1b1c5c506c519fe33f87ea8d1f1a8c24f468780261f1a341c3a506b119362f492bc85c71fb417141938326276a21ac73f08690f563d283d48087010c3d0458384be160a010c01f004109762b3825c89a70a242694103921a040a309c0410fd117862f08eea85170a2c343453f8a7e2712186c6bd06190b8601282e086a7015c1a941738d1e05ca27bc05709ed07d62328612820b07d46ba9237020907d640f8ca911ee35f42c78ac703ea34e43268d79115a1e4c0e883e127d64f3c25980bb0cd6502c975464d820a207c65481f51a7223dc6be8a7514e21acc418868b118e2102082c8f71afa07d469c881f19520f846a488b7020a35820fac1f50c9a22dc50b861b173d19360fa8d170ace2e7c18d8d7928b208d453980290d06261c639864c83eb51ac45b8a1703e9246639b932091ef10346b048c7942e2e7c25792931aad207e0708684820b1a2c1fd8a17173e186c3448d75103e098c29d86d128da32a408280171afa2b1c69c838101ea03343c981d10dfe3fda082c10503eb617c539802905aa4f641209811288e07d4c2848bd86620f4a45bcd791a920c74456c567173d1c76387871d0d4122ae1ac887d2fe5222e8ab82212401222631682aa910b4a94137487d80921a1243bcb8f1a5a0c7469b486b853a0afa0b6c04902da28fa433c62f13bd0f5616e83d4849b58e4486824c9053499c4ab96968fbf5b0c41487de90c71fc4be9433d867a1e8a42fd8ab0e6a131c19f485b8472621a22dc45b12c5213619482f2906705bc1fb4809834e5552401c4f107851cde040808903c50f1e1208a29078d034e0698aa48cbf159c55f462d802e4ffa305c2bb00050c8e3618322862309b4188455988ca52aa29ed6a91c523a146af8381071231d428497e317dd14460218aba8a17010401f900e81ef156407b4443a632055a1b4c0e90d0109c69c5850b06d1017602e8e95063a1ef20cbd4ed032d072e8f787b523d5019e32186a5099a260c317863700ae005c17682d90ba218b436b8003037e019c0c4c33b06ad019e32186a50c5e18dc02b85d1000606fc1b889e704821cdc9474017802e4bcc3f786a51442183c03394e30396507a033c64325e620c400b8067080214440e4816f1419019e0c4801725e6208c418882f0fde190c20086a5142e09c428889f703924c84947941900ce499c13492d902de110a288ca25002d09c600b92f30fde1a94a71941f280a183c0e5c1cb0a22259c9ec82d705b2022435294e300ae09c44ef4511808e20ca0e5c6a529c6015c00b89f703924f6416b89d08313005c5108017143e1a940c4862d002e4bcc3f793d905ae11cc04486968313005c97988231062190c35289f7251e50643078189039609a45154031850e113200bc03101be1a94018963d002e190c97988310fde100428887d28063) (ReplayFast.packedGroup 6 0x26146f082258e5e0e1c3b541e38ace0f12080d4ed087a4a1402b83ad08ce26c42e040fb9d0e159c5f7858f081e09941fd83e301f6238c18b899304ba10741c081010e3a170207dc55712924e242b3858f081e015c07d96df30ea01a4322847881f7159c5f7858f081e015c1d786a703c6008473c823101f627444b341e387c621fc08996088317252446d86711ce610eca55877908aa12f429a41618ace156420741398ace2fbc2ac8e4f01d2115424c842b027202242264139831614543fb846d00ae1054040844c81c739fc2b3849d081e00a407198c11cf1038e2b38bef02c204e40718e868387159c1d141958ace2fbc11780e90562393c6f081af0ca5064619e8372815f132c05741738c8a0652071c67b19d9033e0b980cf0cf6038a067c0cf1c0905cec488e2881c733b41fd841d0726038c63a85670385038e1fd841d07260f740f587ab033222ac38c8e85071243443718a612345033e9a3842f083a0cc402b839303220d3c43e81e2802b2fbc073825d01d2393c9eb82cb298e0a54a4b8e050456089458b8b1b019e33b400a8e29074a4c5c4948f73312239fcb4889ad1d0d0056112822b17de039c12e80e91c9e525c70294c7052a4f5c16580cf19da0a7c35780150602038c1ad805707f60f740b9838107461f9438e89d106b105ce02b836b13265ee47438e8502e60d02067c0cf0cf625ac7438e2910260f7c1b5840287a7238446188e317de098c1f583fb078e0f4c6f082b10466060473988c12f590ac607380e904ba0ac472743d391c2230cb879504878f07440e98e051cf2241cc5e86111bc10f167c097ac87470fec29e42318ace4994118421580ae0e041c480691d0a0854a4f973905b2214a067c381266e38a402b80cf074631d41c480691d0a1cf4371844687470e0499b8057019e2344134816926ce576c199808700d1033e1c081af019e1f92195cf7308390c2e3b8800286030a84a6342eb96f22e6c2ab8ba084ab051c4908968849f1e643cb88530c5108c6c22840e83e71b8c118412fa46e0ee207cca0901d903562f481a503e65d5a034cd5f049e01a46b980f9020a035428f8c2b074e04ba127c12f00d235cc07c810501aa147c61582730a3220cc6b340d5849e0e0409780d52a7230aa127c12f01aa30ac13980691ae610346bd82eb0f4625144c288c301f204145368a69135a05bc1d38d3707ee10bc6b38d272bee5464a6240d580d235cc2068d7b05d61e8c4a2898510ea04bc07c8105102229b453489ad1a6e10bc693872f04f60e1c25580d4825f0bac07c8105081a35ec0348d731a8e0954615824f025d095612a80f9020a01a46b985191ace0bac2068d7b0ace618c014830b06025122185d86d01490c062b382eb081a35ec0348d7314da29a434d87211a6d0956175840d1af6351c0348d7301f2159c5368a690f464b7cb5398630d3634dc16a887082c3154452f40f981f23dcc6a340f9881a35ec2b38b9d00d235cc13283fb02c20294014853b02aa329c6b783e306022354471899330c64f5c07c8254860321fc46d960927f202ec439416182c20bae653802b8aee00aa0b0c3fb081a35ec0348d730ace29b453480cd30c603e44208d3681f30e041fd805701f222f4b4e40f985d6506407e896701f20582175c6a911ea1ab422240cf82d2033a034c56b00d20bac6b340699af601a42a780f71ade58dc2aa8ca685d701a42a7988918562654280824f020a351c6bd851d0e5a15b46538a410fa60f8c2a692cb060101a618582eb081a01a2185c56d194d0bae2b3859080d315a42b38b9d05d602ec03442eba46e351c6bd83e30ace2e7412b81eb05d60b2c16a94f9133234da175c5691c1d01a6c44800300d1095616594f881af203412a822d0a3e035a12cc2590aa63722046c6b3035e0234aa9841c811b023435981af07022854175830b031a28d429b95b886170a74bd642eb97e22dac1c48bd083871424bd641af878a06bc531985904ea4ff4195830a835f0f1c50683c50ace20dc02b838111a20e8c0d7832b2fc506be1e28a0d0746163c17583810386132c1cd81af13c90f1e1e2809114190e8e321971c86571dfc1e28567106e28342488029284a5aa41958a630746155c3e88e2d070a37921d1c25726160c7471684631be10cae5068381078a024415f829f00ae0b344e8926127950c2e1e2971f05d75aa42b395b9106d06be175838106a20cd41ac83c5141a1244b548567106e00a40b586f50df204fc18597ff035e56e2185c5670052124441a80c100ea0bb414082be85d70e0422e892911550ace36a8081037606d44e88283814e2132090c28302410a9e75f83e91bea427a141c74d2095080e92b8d91062e2f2a0e2c2f510c6261a075c4cd05ea038450b8057099a0bb416c8867018a0bd4033862f15ee008c352844d038a21f421a92f1158203ac0ffc1bd04f9071635283710802190c0e29407251e01ac15941c587725fb47da40db94022a32011c68b05da0bd439586a506e20d3406d80230e561a941b8834900ae18bc0ff883105ea0bb41a680db05b2219c38986ef07a607141358a84838b20c43f6872b06921a941b884010c861adc06f85490e1a08d4195877d038a0ee206dc05705b2219c38986ef00ce18bc2f986a50c86036c2bd847b27ea134c5d2844c81b7036c1e3828283ff129c26841c78112))))) (q (q (q (ReplayFast.packedGroup 6 0x153c05485790c861acc3718381015e14a4342848f018a008c9af93270176037c40582130036028406798150de502861a480c10ace015c43383d50c925c7c05480fb069a15e4359877b0dc617cc07e8449280e03cc05086310fc2058207ed71f0ace015c0cc844d0dda02043ff80a1059e192c40340cf80f629240a487e10de64b0c87f803f019d02d6060971f015203ec3bd86e30be6370c393857b015e0314011947705cd02a607d834d0692030402b877b0dc617cc13480a90b6205740b380b514a502a6060834d015103ee02b88230f5e49ca060c0c10ef617cc3ad80fb142e040431a862281f71b8c176875b01821dec22680fb0c8620bc09786d306922adc0fb40fb8eb61b8c176844d0c1a030491b812900ae207c3bd83810be61bfc3018183298e129c16a85d10dde1bac524857f01fa08dc28980fb304903f63ad80c10ef617cc33a87f106260dc407e4183818248dc0c194bf2f59060e06085f30ef61d6c226860d0c06060c31180750b3e08f426e41838dc6168c047823513ea120207ec0fd298e19d4047826f0fde20942d88512820350d424d951f161e09e422697630fde16c449986b08183159c0c186350c861b8c176812900ae207c2f980c114920e943898723304a174416e82d9041103060c182bd089a18d432186e305da04a402b881f0ef60e042f9861d074a0e4c0c587110c4e15fc9af866305b212043e78a49018209fc3ec87290876153c080418b83060e9431a82b90c8604a402b877b1b8620d42688a4900ea531c20741838252207c3bd86e307021bfc30e818b142e18bc395802306920714082801b138a060c6ae418b80061dec2f9862283071db49b9889a82c3165480f90e7145a4542094c349030604a41ea81608253060c1a485f3035618d41d282bd0c86062c3bd81291346370cc5683188253015c2e886ef0dd631cc11a823f0482144c4a9867502521fc4189820e83571dec0e185f30355070e0c581830692015c3bd86e30be618bc17183d7046a08fc29489e28317060c1a485f30c1e062c16a835283071dec2f9818305724dc40c581c30d12008a0e1c6a50ef6008cc56882f05d1062e15c821283071dec0c181c303060e9491b877b0316015c2f987130ba218341d28195800611320c5c0570be6254c3e481d90afe1c440ca418383060d3440f875b03c605840c5826b03e105863ad80570ef605820f1c183103e1dec37185f30b8e173c0f1872303fa2604c058201a6be0bb20fec75b069a07c616781a513ad078e1a4877b03f9060e1a4877b0306078c0f881fd9b8662b40fe41f18eb60d3440f86e30e4607c416783670a16192410086b30fc2162487342018dc6384c2538cc683fb1b8c4a9831f0772190c2b384a72f59078e0c1877b03870e9466f869f290d060e02b877b0be6060c91b83a50006070c0f1895283870e9400180570ef617cc3e481c303b2078e38988670c4507662f987272ae602142dc85128387015c2bf858b261d0656306860907e613e20c1c75b00ae1dec37185f30306062c393865f0c860ee47da8685018a037c2ec418b80ae1dec2bf98ad0c6a1834b7f89528307015c0b0c5f30e26219c3ea862282731bb43ea410197ca076437240fb82e2090c3ab86c709620c7408b884a81c7142c83d40cfa41229e487f40af8dc60bb2019d617131100a639e9340802b01a400a8e29005260d4743402980523a1400a8e290202207c6768b17163600cc63a83a5246e39fcbc588411bc210bc7024033802a54ec7144029802a3e047144015805200541fd856717de31d43f282152fc500a600a8861038500561fd856717de00a473980331d0a1cb405788e111c6230c4a480cf002a039c0ca825c819f159c5f7881f19da095c73f85190ce2153c071401580663a1405788e11186238c0148e73002a0fac2b38bef103e33b412b95531bc2060ca628233064e07440e98e05317a39e2019c861002b005474283ad002a3a1402b803310421c6412797ba8067207c00a8e85005239cc676856700ae3a1c07d96b71cfe23844618645134a19741e28de12a3a026200acc75005239cc1f5881f19da159c40c80af11c2238c4618985002a1dbc30e83d280530fac2b38bef103e33b412b813918ea00cc7428819015e238447188c3130a21fc06787ab07c60f1c00a83d302c20d640a7820103fa153c05d80290915058630e8e850dfe370c2f9908f0ea23782067c0331d0a02bc47088c311c604e463a83eb1d0e033c00ac56717de207c6768257078e0e4c00a40cf98ea159c5f7881f19da095c1e380cf002b37840bf8015046500ce0198e870d260d02019c81f19da1eacb5b80fb11be39fc4b6882b0c8a00cc37f85312dee39e209cc139076e1cec0b080fb03ba39fa07dce87103e33b407d80cc82c30edc32283a08273159c5f7881f19da095c7428819015e238c4a4890929de08d413a8e7f031639e40b080cd0b363a1c2a7879b0272152a0c5ce7f1292159c5f7881f19da095c12c855303a6062c20740af90320fec2b38bef103e33b412b96b708065eb40578e868203159c115832b2e86103c08081e2845708acc1a8068845724a4743822b12d601a2115cced04561bfc91b8c751d0a2c5c58d8e7f2d2226b41168e05128a10bc43a8de104f60e1cb70863a84573a1463a8b17163648dc73f9691135a08b47028945085e) (q (ReplayFast.packedGroup 6 0x14c17b803f001646ac15c91570dc6006c0e690ff005a1124813803500a219842d993051122259490e921b24f64742005c02d007e014c224902705ee015c7d990ff02ba00d4982888d112604ac465800b27ae0b64371814d0faa486c90a811502161b640d48781001a013c8e883fd07160e3cb5c872f0eba1d8c35c921d0de2463419783c1077e1b3a005c02d007e014c22490270702021c87f815d260a2234451938b0c7a053490a810f0f024184005800d018204a421a887d10124262094c02d007e014c224902721fe0574982888d11460bdc30680570d421744183864905a245ea043c02d007e112415f4053805a00fc224803f0ace00b40298381010e033c3218129198e5e04bd6412980a604a481340cf80025a5c10e40879252014c1c09337010e22ac1ac921d080e08dc20487ef1ee63c6498b98910ace4854067875d0a2653842708211242d021e0298381080e08dc11a84090fde3dcc78c9317312200b401f860d0ace17cc90a86e3019e0bb428989f50b621202029d21521fe46ac371803f0036073402982bd204e0ae48ab8643243a486c2b38645134256140cc8087024e62b49a587b723a1021e8d583a500a746ac371803f0036073490e90ff005a159c0009697204e455c01a930500a2224c4bc8053033248540d2909910fa5614087906101c2021cc318069246e0c6c05c86610a3e22fa043c01b0dc614a407a863f0bf211ba029d0ff0dc600fc00d81cd005a000481396971342455a01fc731007e0bdc90c86e32436429c029806921fe021c15b91570c02085c4aa895f24ee225c57d4087810e474487f803f05aa486437190a700d2014c90d85dd05ee3ecc81382c3156200d498282952d72223c1ff883b0c4a0e042d985fd0bf619e43d983df0d960eac62989c31b8d021e01f86e3214e486c17b917b21fe0bf43264053a1fe486475f90ff243246ac90a86e30eca555c90d403fa43200b402b80530dc6486c2ee90ff05da0bd4062803f05920b0414780450446561c446833306b6239c095918d06a20d3c76195af242500fe37190ff214e48640168087213200fc2c6821f22ad021e37191d121fe429c90d8a61069a1edc90e405382c201a2016c0530dc60164226802d0ace014c043869530c5021e029802d0ace021c00d841700a615e40ca4087a35600b422681230dc614a40298003280a15e42b3921525b25c7c0a493d5044e1d12029d417240243fc09790ff02ce062c8d58053005a048c0ae9157051e223493b888b06ba46340d590ff213200fc0ae828f112a21bc8d5856700ae1b8c90a80c508ae3be466392130296021a0d5c053005a048c8ab818b235643fc0ae828f111a49dc445835d231a04fc0c8c6e30d89062e02992010dc60af485390ff243217bc75d895f112e3afa0b3c167074a46aa0b3c02d07025cb420387ef046e145498b8567019e4852097d2190bde059c75f40538dc6486c87f85e9204e00d4148889112ca224c46c888d24ee113c321920100a600b42b391d105da031409791ab0572006c8ab888b243a181c14c835b0f6e062c17383bb07ca0fec2e183ad075611fc283418b8bd21924336831b2b0904be2f480350522225442792012b66485202cc731214e01a2016d20121fe00b4097819900b248643738091204d016601690ff05ee48040ae805923560ae415e9157204e01442c24059a1fe00b40ae812f0a2e0664342920107020164a99902681830bdc16b80ad0315016687f815d05ee015c02282bb22ae14dc30380590baa1984060803f037642620c5d17b116a4822097c02d21fe0bdc90086e3243617a409791ab03161d0415e91572432429cb63418ba402409c227930505722234b629156825f43fc371921b0bd200b417b920123a20ff4147888d112249dc45792b30642455c85382bb089900b60ca812f21fe17a4342818b05ee480402b80d10ed2011402b8199213237d444692772566455c02f802d025a55520c5c6e32436066490090ff204e014c267418386b60db4af3918c82cf223c41d8ebb02c31b8c853415d8bd204ba0a6c1292b4104be371921a825306a490a40c185ee015c87f915723560afc22492012566227493b88bb111a37d484c887d018221548c6891b242504062d0885b0b4503f612d819081f7080c6c587f5040637e2067c5032a720372017c723005e612a060c13f0a1e0ca456640a9808e243404940a18e5a1d9a036cbe501a60e1c28f8de71baa12c45df40238b42168c3f797fa801f18cc3b9877700360a2413b800e803703041a6801b0112141200dc0c106920d3401185f30ef6006c1d582f90b621b8c06282ed05ea021439386470c1a0e9c301856700ae17542b4856108f601b441a84430a8202040e0873705aa0912011c023069a028437784e881431a14050834d00461b8c17680c5015202d637184808153006c06080570ef617ccaf0935f01be240431a802d0102188a050c5f30ef6006c30194c70182159c1d58f3480470d340608023075603043bd85f30036180c2b380850aea3cd2011c01b018208e41238ea9074e107200dc62f0182006c2d280fb069a1dec37185f3015e1a140628023308e037c0508dc30e4e0b9c213873f18e5028638987f280db4c94a03850500ae01b42ea814c80370d24060856700ae02d4389886707aa19242b0971f0c5e03ec2f9877b0b62) (ReplayFast.packedGroup 6 0x1a8c0108643009e006c3d683b9063205b41ab833307c905b6027801b01ea1a2c2af86430f5a0ee4c10816d0632105c4a9875b089a18dc31781f509021194123c6b7119107d607a868b0af61e3c15881f5048e128494984d91199105ec4a85a90472299a18cc04f0c861a2c2af87ad0772006c0b4831907e60cd41ab43198d16173c20b416d8c5e1a8c18c404f8c6e190c345855f0d4600840018643009e0aaa049c045012505a60b681690d4600843988643083622241a680f482db05a406781690f5220bc345855f17be254c41887ed0fde1a8c0108453089a190c4448a410142163443e80c5068e0efa0b4c68b0f5220bc41181690d4600840af868e82d305a40b6441b808e024a20bc3f308ce1212012c87d0dae009427143b1a86643e2139c2730762024497340e3860e1a82021c5110086038a20ac5a33112168411b904f041d015e02b87cc821f159c08744138ace18aa036c56700d9103e02b8690805f159c017413980ae04e207dc56701f501762b3805c83ff159c0ff42558ace0952202c057123103e602b80f88807015c4fd42eb8ace0baa200c5670f41058e2b3816283d3159c0f440658ace01921ffc0570d79093602b824c87fb015c3ef43f78ace21da1f9c05710cd0fa602b885e800f015c00343e78ace1c821f2c05715650f7e02b883e8293159c0a440f380ae03ca1eac0570dd105c62b3817087a7015c3ea43c780ae209a1e2c5670ee904862b381208783015c4e843bf80ae2a421d9c5670e89051e2b3814685ff159c17f41278ace049a081c56702050e8e2b38850824b159c09243a180ae239a10dc05704350e7e2b3878a85b7159c16d420f8ace083a1cdc5670b850e3e02b843281bb159c06e433f80ae0cfa1c6c56708090e2e2b385d28173159c05c40d38ace034a1b9c0570c2d0dc62b38a8086db159c54e436b8ace0f9a1b3c5671241016e02b805a85a7159c169435d8ace28ba1a9c567073d0d062b388fa828b159c0a2433d8ace220a194c56709b50b1602b82c48643159c207431980ae19da188c56714390c062b383b285fb015c4dd42f98ace1ef2052c56701490ba602b89b085c7159c24a42d18ace106a122c56704890b1e2b3871a812b015c04a42b380ae2152158c0570f3d0abe02b87b08533159c29542898ace5eb2143c567178509fe2b38e3c84fb159c663427b8ace1b9213cc0570e6909de02b841284d3159c92842598ace5c0a12bc56717c9093e02b85d48487159c13e42418ace2daa11fc56716e508ce2b389b88463159c5cb422f8ace2e2a115c56716f1089e2b38b908447159c5c7421d8ace2d9210bc0570ba108562b38bae8423159c5bd420d8ace2e8a104c567176d080e2b38ba683fb159c5d841f78ace2e4a0f1c5671751077e2b38b7683b3159c5ca41cf8ace2fca0e5c5671735070e2b38b5e8367159c5d641ab8ace2d820cdc567176906562b38b708317159c5b641838ace2d8a0b3c56716e905862b38ba082bb159c5ae414d8ace30120a5c567180d04ee2b38bb2826f159c5b3412f8ace2e62043c56716dd00fe0438d71058e35b2014c0290c1e00fa014c0290e1104a618689411239045637081de81d75c7c067c68b282a000a050c41f01d5014e34582f500161a2c0299433224d014e005805308f60284327800b0d661f82050d433222d014e00588990016153c398868b0d66033c050801b00a650ccc0d8a65224d0286509854f0d1604bc78c80cf1426153c398868b282a045450b86ff0be6611cc4a801713d20524070870b05d6271427486ef0a7e195c09d861b0a320282067ca130a9e1cc43459415142e015c02481291e3204dc2f9984705da03142409895002e27a433380cf2b3e038421895af151a2844a9783fd041904de0948a130a9e1a2c097c0530fb6038434594151e321acc54694331ac628445009127225259cc4858c1d033504a62a787310d165054359801b03da014ca199127202200dc532405380a6072a026c5e30099045630e87308223015c27f410f9aba35342578b948217015c15940ff8bda073a064c39b0afa1ad2060c72f0b59026e275841c812f0eb4b0940878a4e60e41638553195501de2b380c880c704dc03b405389da16f2027c60f0c5a191a026c5dd224d00fe3b9870f055e018c188402d81365244b25400b807e00b4029804d002e006c07a86a506e251bca368401242a1b8c005800130120444a128a58809b00fc01686e32436002c000902700a60bdc306804d0e0643fc90e81cd006a0a444498979009e455c02886610b6a26a48e8404f807e00b490a800b0c1a0134381921d0002409c87f81050eba46ac37181cd006a0a44446812b1146014c035926725de0d6c0c1918d213223fc43e812d0dae0a1c0608096809b014c0268087298d01363a5803f005a014c02b804d13a6013c43e80870a6e026421a8946810f1d2c87f800b005a01a404384fd2355021e016800b0002409c371921b0bd200d4148889311962254427921503520534b5f831d22ae03fc1c6404f89e200b490a86e32436002c00090272132069487f85e92cae22544988522809b013401f802d242a1b8c90d800b0002409c027921d003646ac3e590fe809f00b40058001204e01ac0298013007e18e40d9804d0dc6486c37f85e521fe4a5c087906101c247447b985871401003643e850e8017))) (q (ReplayFast.packedGroup 6 0x3ac048800b000e0004033811881d703ac3e9800b0dc646d400186c3120a1914067841281d7033c06887d30892002c07586e3236a000c361864501da3a52075c0eb038b190c00b800681d71b8c8da800b0d860052007c1870362002c07590d3262e071415d914d039a1b8c8da87d329d245bc0078289298e023c26b895d2351003e15d8569001e2ca4047820f089211620e6c1cd0ad207140fa86e30106139c24382b283eb25fc0e6c1c5262e03ac14490d30b020aec8a682f70892469c95992772c15071698b80eb00062ca420e41b1a366434c37191b5001638bc763417b85ee001a079c8ed017b2594aaf4027804e00a2016c5572616250c4b6887b1282233c4a684b310220fb43af965103a253dc3c992eb017a1f0436f817b01e600b434040e5802600744868275055d00b6072802c835b0eb401441a588760fa20d0c39307fd063e00e8686831300a445b416d8332095203ac075000d05a6345984680730f8c01c415787da185204ec3e1013905261c9886a826b60844a941238e8e0ff2060c3ef018102e612b838901a50036062800c800f048c3988006813731cca418216800f026c034831b06f20e3410c9237017200a41808123000e1b8c1c88715078a0a143c682972b96429a091c123000e1b8c10c801b0052337c17680c505ce3a341c58929072248dc180881f013601a405c838d078a0c6c06b822a8247001c371802902460d1c06281ed10fa14a40e282fd089a5a5c188837f153d048e003801b0dc60bd417681232b520ce41f94123800e006c371869f01ea261c188410380ca0762003c09b000e0c6c034868b0da202fe04d8007063601a434580bf0492013c1f9896f0bbe31cc8b88713046a101443e8102817f026c003831b00d21a2c17680c52faa026c0038317063601a478c804f1a7a04cc9cb84af0291001e04d8029020a08cc00383fb246e3c642049891266e54e40ab80b905d601a43f787ed04560e3409a851f078a46e407e82fe800f086434580bf0052001c001800101d6048c29483b3280a0b4c3e94007831202ec05f82190e5605a4014818f02da0d740d0971f03920524175814f040a21ec003894305c61e8a0d0c2190e56063c1ae8029068226da0c7d4a10431062605f82190e5605a404d80290d160bc4165804f03ee041411388190a52611c00382310e5a0aac34e83f1052a4d0418291b91152088c3c9865a817f00a408281890f5602fc04d82330e62089c034923708124cdca9c840701721fbc3f6822b071a08dc116813512820f1446791b906f60bfc1b883272a51062605f815782c2624411340bf87f61cc410c409b8136344c1178029020a02fc0ab8069096624a41c696831282233c0ad8a4b07220a4c2178409266e101c1c582ff0fde325411b879303a20f84a5383ca82b75a0c4a289851186147c40b838702fe5ba411d849702b5055e40b822f04ca15e4395945b1836346464a822d0a3e251411484c11a0d02fe04d8d13045e08640ab8132813708bc0148105246e0864685868b1032098cb8f86d118361e2430e8053022e4a4405f809a82af12bc0278d0c817f20bc34580290da2611cb8f86d302ae1a7c0d68637000e5a5c05f83b882db325464d8317045505a66a58d19062e058204dc461046100a64f781690dc6524c0c4816d13de3dcc01483af058e1b8ca128659072e1d2c17682cf13ae026c16c81a500360ba487881a11559026e1ab956f013505b601486e3284a0e5c0c48f7313de280438c865506ae05b49c841899ee627bc20e802913de1b8c062834d284a07b47b9816506e60fe403b8a01031215a42b081ff031e11320c4c9bf28662a1432890f6805300a438f89ef065505e60bc8068805300a43c24119a9da0292063c351001a0d62014c0af0052031c09f834b10fa0b5c16a800d0d0e27942e4818926a60c24414844c818f031c08c8358818f00a40d885f30eee1c3c136864105da031c3e241b18d0a23d4b1e830f0f8a037c1e841a78362072a014cf7313de00a41aa871f083900a67b989ef10fa0d442f9870f005213dc0b2841c831323d442c417984560c7464d416d8f061072099c0530431037600581330036037400186e3142250cc524907f108e04b4062805681bb04cc00d80dd00162844a198a4920fe0b9486540dd82661b8c00d86f1059a0f4c52484a701b904ce0b68133057a00020b6c00b02661b8c0e6981b085223a441c9433225241fc887817902da13c496a90ae82f3002c09986e3039a606c21488ef12f223a441c912920fe4484887816d215e109496a911f02f21d2426c4179a252047486587950e0905b600588c508e6432c1ad86128267002ca19800b1422606c894907f2242069c796875d025a04cc9bd8179223e1b6440141699ee6086206ec6850c7a191432180df01c2037406881690512049c07c8569082905a6c48840906be1fbc07c95730bf20d6206ec0dd246e083c594828881bb1d84a9d80dc81e70fc40738664800f190c00380030c86005c15682aa800f18dc321868b002e0ab407982ab010211240dd877925b20e3c0e3800705be0b12079c68b039211243ee404f8e6205b402781690392006c0b681890c6e013c0b4940701e50626351802102da05a42828189093d05b602781690d46022439884492756176c19f89670036119c0c483f2809f1cc40b4868b0abe) (q (ReplayFast.packedGroup 6 0x59c39783c9024a1ecc364861d1079049609181df0482207c0ae85570ac22a12077d449128625b443d8941119e155c3c983e12ca203bc24b932882471e6c2b2931301e709a405ec0bd0187077c2068240817b02f40ca881f02ba156c4ca9869026e030cb5b838106820a1c4be949d0b4d030e46e88cf017a06542ad881f02ba58fc10e94410596383a05ec58f017a4fd406940bd903e0d9c0ae963f0ff6087205bc79d26c900b60168151073901c603896e6805b4c2c4a1887b04ca00b40a980ee80e31cbc1f7930b128625b44a28985118621d44a0881b0a3e0e1cb74829b0b2e0894b6d86df026201c430f9601113e2274437897911760564383832f061a1d7a053d135286648a204fc00f030d0236c3a8bdf06c609e2029c0d108d1013e062804c807b1b8c142827b007a01b4b6981a4807b1b8c952812309be121a013c05b0901003e037800f28661b8c871806f001e014c2f88041004e02348704027807a40ec013806f001e014c2f880410dc6438c2f3842911da2594474883908920aec06e90d52152034436185cb086e28d400a866f21ae12344808f56807b009c048806f001e014c2f880410dc6438c2f3842911d6243c4749277017600f487084490576037432290d521521b0c0898221029a08cc20c84ba807b438c360803c804f000c0298027013e014c0018967140617cc122823b009d027e8728003033201bc00780530be2010437190e30bce10a4475883b11de24bc4bc8f0f0fa607e404f90e1096e4c7c9f085250b6a1b6c3da86210d7e04a204fc0530be201bc00780030332439445890c90dc6438c2f3980121b61bec175812d0102010421488e91072112486a83c309e227e42a140538216000c037800f28664364037800f013e179c21088ed12ca23a441c80830fa61b0c51d92bd00a6435c85c90e1016e112415d82b31395027e037800f0dc6271a03ec44b13ba01f2049c10905550236360804480c30f84169405f811a0052029c7e10b661782026c2ff2e59011617e956480034484371804501ba41fc89280930eca436400082b700a50006000804501ba112a022c0e10016017c022834d21b1011637191270bce4484030842911d220e402291250eca0132022c05f008a1124185910f01220aec1ed90af084a447a030c061224a1124053830a80c31b8c890861d0eca112c03085b3013d029e01b90110106606c37191270bce034415980c3223d0186c0d80372022018489080a7017a112420d91252e1243643b28029020902f602f84490d19029e890912709ea112486c91250eca59a422d955e809b0134893948f0b6603cc21440938dc6449c0a7800b303602f4a57405f80be03740c286e32cd1017e894800b0bd64484053911f024a017c04986e3224e030c22491250eb2108405ec09f11da16cc05e40c3a242443c22582bb018642ba02fc00b014e447c89091290bd6017c03090af221e030e0618424824b029c88f9121001606fc89490d90eba1b7425f40a7824a06fc0dd81b5014e071a092d129001617acbe8812521b21b8c1a39127219643b49d18142824b448400591290eba448c37191270f6a04920c2c00b0dc644a4893830f05224aa447788ed12f22594a1981851e7e448c88b847b10da289c2db931f14910c3e83f957d052303748518041248e17ac95488f3112e0a4489241258b5e25ec47895e8817302e40924305aca203bc193979a8603216415841cf839e005418e8e2c85ff1fbc13b42fd8b6616ea178c31d00d10bae03785f10c96003a076c069194a12cc1154017802e03b205cc0170171046600b811880db005c036402f802e00ba07dc01701f5017600b805c802b005c00a4069802e01a20b1c01702c50b9e00b83f685cb005c32f42e3802e1c0a16fc01707cd0b6e00b856e8243005c0904077802e01da093c017024d0b4e00b83a2824b005c09242c7802e188a162c01705b5083e00b820e8563005c1cd40d3802e034a0a2c01702890abe00b833c855b005c1944085802e0212155c01706410a6600b841c852f005c49340a5802e029214ac0170a41067e00b819e8313005c0c44293802e0b1a144c01708150a1600b969084ff005c14c427d802e0a2213dc0171d2909b600b827e84d3005c13e4257802e09ea12ac01704d1091600b974e847f005c12b423b802e4dc211bc017106908ce00b823e8463005c6cf422f802e30ea114c0171b49086600b8c88840b005c6d84201802e31f20ffc017188d07de00b8c1683eb005c6de414d802e05320a5c017029504ee00b813a839b005c6c841c5802e36da0bcc017197905a600b8c84821f005c6c340f5802e2a5a067c017152502be00b8c908143005c6df4067802e36d2029c00b286642bc89296690cf9013e1898006809305e400bc6850e620714398801b002e013ca0b854d019e07b403380af010207040dc83570166091200bc017282e2bdc003401780925c7c00b8731003603d40278053282e043a024c0e1002e1cc400d80f50c7e013ca0b83b901420124b56890d1109028600b94170e6218fc1dc801b06ae0dbc0b480a1000d005ea0b8007002e1cc2076c1cd01da1b8c19084e5073e02d42458083015a0dca0e6c0ed08a6024405241b18c8a00a2076c3210be61b8c27280b5014a18d43898200807b438c01e85930b66559201ec03d1091003e0c381b1001e) (ReplayFast.packedGroup 6 0x236c4b680550a3a0084033405580ca066c1c4800700aa1f4c1c9820c812f36e4046c0a501b5019e0d980f7042901960038645012e0972016c31d001100862aa88fd029e02aa004c009014a0282004c00902f200ac12e4009804208bc09d81eb005a043c1c18065038a0024066808d25bd01960328021045e00b408783832d6e23740bf83e30276098c1f58007075a07d412e8067040a147402a4067827603dc2fa80670452074c1b44065804208bc016810f07060f8c4db402d80ca00841178007013a00b4037987903ea0e2450840658726001a016c02d038a00841178065000d027601681c5004208bc09d8007022e01961c98007013e0e240f781f4805b07ac3d5813b000e00b41058008805b01c415880db00e20a240a38007103e1c2c016813b019e03d4118819f02f221040e8855701ca1914a3a8113040a14cc04e851b0dfe1714117402d80e21c2c0a38793000e0194259831d14fe2a0c65883e1005a155ca248c331282250c1db88cf10f625b418286ff26510196038870b028e1b8c00382110ff603f401c864500ca48fa07ec861000d036e07e813680e3051c0388929022230fc06d8153029230e206dc007045e00e491b9511278a30e412980db18150446c56964f187213240a9407180e2054408881491b7505460a8815381e6029409b407180e20524003816d02b2054c65d415982920664003815104ba056418a972d0d0a1fbc06880df081d05660608149028e05646dc83e103a2203c3c980070dc61a1417680df0596013c1e68d850982234a0a8c82d02a1056600381c502a73e04060408d84ba023428d820482a35cb4003414781f6051c6c980a501fa363c0a4d741000d051e7b980fa811b0234072413781823702099d781000d03f607980c1056103ce060811101e624a461f40f3800e0e9400380f30182044405084b30dc65e2c6c480fd000d0446c1a800681e703040528208818303040cd80f30406008401c83890a3e4b7c40f82108043008400340f381e624a401c40f39022207c108800701e61b8c116851f128a5cb434284c1018a1fbc06f8277041903ce12d8267017a084423882028183207c004407192d6001a004c009197e01c40bc84b304ca001c079894102221b0435d80c1026632bca9d8c0b003210bc656413390221e4c2eb86cc818305e408886bb0c3a01c4079825d1282240c4a488110dc6001c2a78551197205546598a3708aa12249f981e101a232bc51a879307320304656411180e203cc12e8945130a044440886e3000e1bfc4948683181605d428f96db009e32b2088c007022254ec6054111928a261440886e3000e423c65680fd8d0a037c02740f382f212cc0039683108a302c1398cb680e31d0c0bc4021af02097200cc4b300e100262ab858f000e002412a801907020eac093826901fa4b7c09940198012095403a855704ca001c00c84b301ca045c07a8231013e00841c28389021e09a4c10811104da03cc3384019800e09542ab86e3003203ec17a81a104fe056c134827d02de0b32004c007074a01d4371972d0d0a1fb406f82ed080e08d411c813701ca2284254843f001104de00383a5080e08d4b9686e30fda24a42ab826510221eac16d8019128a04dc0a38c30826f001c1d28407046a5cb43f786e3018a1a1406f82770fda24a41328137029213040a38d7e8293001c1d28407046a5cb437187ed1b26051e12483d718e60cdc0c8814387a60b2209bc58f062a103c4d741338dc6001c6c580d705ea068413f40e589660392032c13b0266146c03281b2826712b425981e281cb12bc11440db896603ba05ec26504c200e2055c55501790296206825c80cb023412e4011826e1a1443e881f036202ac00883c102de042c12780e513ee081c0828193014a53c4524401190fa1b8c40f80ab0362000c03481432fe60d44c25806501b600441218569011e04ca06dc3cf01b5050e2f982c68023000c0638011089904de380800682630bdcacf4129894a15cc251412587820722091c1230f6a1eec1d887c282472a143db913d286648c2079c179019e1a6c0e640c38312147c14940bd8f22537c99484bd0dfe13aa05bc0b71a8a219403480bd00ca34fa05ec8b3016e3514c568d4b031201a42a79889184202f464d85551a8634fc03280f71a82147452440b7816e02f60158d3e816f1b8c17680b7059601a411384b30822103469f40b785aa001a016c1d1101e12cc2ab802c810f08f438782368073090405b80390e3e0a4c1d685c0807302dc0618167026e207c0b880bd010e05741f18039110e5adc134829303060e0414e8149031a19ca05bc0f3016e0902079c0bd010e207c0ae85530aaa0654c5681de816f03cc05b81df024648dc0ca4123903e0d9c119881b0b1e03cca3581ab0d320fc405e808702ba1e4409180d31ee6059c21781830e5e108c30282f9126e130c48a4123817a021c3c8881f0466206c0ae93af2df6250425e84f302463dcc0b341238e5e1cb40c192a5031503ce40f815d246e051c10e840d03be207c0ae83e10dc602f40438233246e0bb40ca82cb01de06740ea86f729ce12b42b140bd81e6049437180bd01a6055412040bd817a048c0ca8269024b5d040e14123817a048c0ef82690466207c0ae836701de08743d381e707b20f5ca2489490aae203c0d58699120e060c0038f81074a)))) (q (q (ReplayFast.packedGroup 6 0xe541d3834905be55bc27582d08073008400c8013002e0724a9c8997069602dc08a804905e20f7401c835c8043005c00982c906921b8c2fb82c3068e0bb4071833b0a0a0a0200fc019033255bc1a284eb025a34c464f955507ba0b3a009c00700261b8c1a48393074a007c06282ed0c6a18f402d878304f9007e00b8aae803b50cc00b804313ae0b3c8ea80d50c61004e0038017003a0b2415f860f0de217cc10b86e300420ad41708013003e09241454021802e00741a582bf0de2008200ec359027e005c16482bf0c1e015415a801d0dc60bb431e805b8166026c23b405586b2005c15f82a300a71b8c0064021854a0cc400b80950a0a0084068946505e500fe0d88084807b17cc0d8823a80430dd413b40178042042c00c802101061b8ca19802f002e0af48538014802f01bc04f8021008e006437194930106005c017972702ee48dc2c79433001600cc01e860b089206340b194ed04f900f6a19800b0e2a112c853828f052a22541bb891304a100ce0d8803d0e720b0200bc0190dc650cc0108017057a0d3432c80ff03220a3c0b28019057a002c853828500a9005e010804700321b8ca498083005e5ab40129433001600ccc4886852e5a0d7c3dc84070fda1fc44a9801704720f54932824680670084023801901060094037809f28661b8c01480b9058a0aec09a871524523b1c913402f8dc60dcc06880531271009637194930362584c0f98f810b8205cc680932b058205dc7d79727010e00cc09e82ed07ae0092010d433005e00fc1d580690dc600848534059823e0d4c18e8014807f50cc00c802f0dc60084153889512260e9415b8659214e002c01f80590b1e12d4246875501a228d402d808f0ad2005202dc20f1bd609f202cc021005e1b8ca198019056e002c01f90a708960e9432c828504f65b4c526843b0882034c11f82170a3e026412b403f807e489a01ec44b0dc6046c0ee81db007a331201fd7c32452456435f821e807b016c942402f807a0084017827508ea0b34044808107ea259c24188a7000e028c03e402f80420a9c447883b112a244c01e806f013e0d6400c8083011619a400c93170b1e1b8ca19802f0896002c8538295096a5c142468271018a1a5a01ed43300421b8c01e809100b100f601082a7286601bc04f83590032022c01f86e30016429c01e8055a44e2444914403f804219a4153888f107600bc1ac403386060a9433f82e8805f1d2ca1986e30896186485382e90b56192473440298dc601bc04f80b9058a014c0c68a34804b038c0eb40218042006415e81b1004a0d5415e806f013e112406e8683005225fc02f40298c7a02e41628335027100960108019004a0aec15e818d0321009606e8021004a00bc37f81b100320af403782c5266e624401480d3028a0ab411f806d02da0a5c06586e328660aac38991d507a609240304029857a62442f98029016a119c2a383d2805f006415e943301d500a615e93370be611241b2813908ca1c4c2bd40258042006437185f303620aec15e806f262e0374224809f0047008c0b18129020211ec17a4023b15a008c2b480328043024406e8449000e042408c4019800e008400c86e300060e4417684090e02063c16b83090fde1a5c0128504803300847b9802f020a0064032881f00cd006602a801900ca05840348d7709661b8c010802f1ac60c6c0048f7300060bb40828a4f05ae056c69583910812063c3f78696803300bc0328259004201a400c81cb005203bc111946b000d00a600c810300d10066017806504b21b8c010805500d200a4003831b020a51ac01f8557096603bc00c8d1b07220bb4204818f05ae1fbc52e82f4807f001ca3581eb0dc634d41f08d5d00e6354c074803f05960bb201fd46b1a6a24ac1f08d5d03d60964a20815711aa01c443f803f29ee02ec3424073800e1b8c0aa93d7250a00fc6b682cb0f0d01c60bf81811a4a52646b24065a46e0086014800700e201540b0802f016e04141c4806504be01a43718003103e0d7411582991326238c46f887f11b625b4010856930165bc4226812f0916023c05687ed2c36037c1ef407185e202da032c81f016e0154034802905e2069c061834106d5015602a8065005e62b4371984d1aba0abc1d481050722056c6904067994a03b40ad8c9680cb624402ac069016e0c7420681d88073132c173402f80aa30a40348293103e302401c802b28d6307c05e84b301de30bc032802f184901967b9829280ab48dc149402d8fb601cc1ab402b9252001c015803906360022015d835001200e407392370dc602bc7c0972d103e1a143f781f701be013c0ff8c110432155c06880df29661b8c2078201146605a40aa856101a622ca004c007005a5d04004825d005a01546cc80f71b3615a4c568da30462080c0158cb10aaa17d445984b11b290156016825d0ad20024c568da30462080c37185010ada62246d08cb1186614744648a490aaa12c46cd81551b2900b6016805500ca030202ac00900aa02946d14055800e3e0401680f3012d00b600380091b3a01c47c080970dc60bb416e953b18720e942178f3b1b0a08d41c3800f18e6050a004c00900aa00b401c405582660fec13e400987f6002402a98ad05610156032808d005a07f2004c065011a0fec12b8009063a0974032819b0712002401582112d6e0f8c47188df10fe) (q (ReplayFast.packedGroup 6 0x57c0b580c5024a093c4fb85cd001a00c415f400d807e02cc16f82e301462792005c9b7139a1f5c3db92b70b6e0df2003c01d0012001c3ad801b037e03740dc86e303820a0c02b82bd089205ec02f894b0125001e00481b10dc6001c004868501c20bb443e834700160ae41c983ab001a027403a806500e601bc03886e302ca103410d83010026035cc058068801b002c1d5800905721b8c00d8007068e1a1407080c510fa029403c83d3086a0034486826e801b059403e87fd0fe21fe4b7886fd00ba5f4401d80a7009629ec00f88c8801705ec0068007068e1b8c062887d00160ee418f83bf0fde1fdc3fe8099089900360048097004a0ee400386e3018a00d41b9829880170d1c004801b0dc606dc0de816f01560f041038093100a2a34005808700f600b43db803706f9001e40f80090036001c37182ed0c7a18d415c83ab07260d5c08684eb002a01c4172807700f20034135836d315a3bec00b40078032002400d86e3072a0a6416f8006804b0e54b4040098012009c0129336804f00cc015802700120ea47c083b52c2602a2019c0270056011c00486e3021600cc98b80192e5a60d43428083032203143f787ed056605942fc895307aa232412686b680670e940f64027804a00243719317004e00ac1ac9539069e1bc47b982ed0812260c00187ef009e05043a78953008900ae01282c9020d009e00480250dc6009ca9c804105da00ac001808301160d3c062804d0282026a015c0250592002401295390082009c17d844e804f0094004808d010a015449486e30bfe5b4c0308018804b0074004c02b004e002443e824b00824e5400c803300490026015805300821b8c1768027018a0d641a7811b00321c3cc3c81910106050400483330135014e0d6802680a301bc004404185820062013c02b0dc6009c062804102ca0dcc9ca88f90031011691f8014804f009c3718041a16a0052013c6e3016a00acb69871305da006406280b10116064401380530096014451c923f014e01040224053812a017402984c7078d02d63718685016a13bc025923f014e28ec23d8038816b02d434240b188a20b0c0588008816b13ac015845312fe037c068800301f20172013c6e305da602c2b489010896009caf0402bae36041a002c2f700550006002800081630bdc05840b385ee02fa004c0e3001102be0648008815b0bdc07d40ab88020022052c4a70011028e0c7800881431574004409d85ee048204dc2f703ad02660fd8008812f0bdc109409585ee049a047c2f7041d02364d3800881130a040044087800a0472042c7010011020600281a280fb21640044079a98e002203bd425001101d617b827e80e70bdc03a407185ee09f2037c2f704d101a617b825680cf0bdcad4406585ee0952030c6a10011017ea76800880b7001486a4059800a434a02ac3070011014e16c800880a30014841404b800a440a024c00521b5010e00290c8807700148094039800a446a01ac2a9001100b60029010804300144eb81a921e1007e01b89ab0f6a16dcb3e401d874a0e9c00c4017800a2634808400d800a07c487840078a8a0d5a002c6e3000a005c0068019003a21f401c800701a2100c0b781e8800f005c00e8005001a006443e800705de0b5c201976505310076002800d0032005c0e4400d87020014006801900d20bd417680e105960e9c05b881d003e0d3416f8049003a00b4173401f800a006417a8395074e0bb416580e10702003400b83570036001c16f8451003a499c42b817c803b02dc03b804903ca0b9a002c6e3002e00140109433205e17a41de889112ca275c98192bf007500163718017003e3c1c1468891115e2254478885d111a04ac00e8021030e00340d888a5001640bc80a90010d8603642c48005029a0c942db8385065900863718043006a00741468895109e50cc05391b50352008403c404380860bdc01a9757112222bca19800b022e0c8a021d4330016007400b82bf006a5d5c44a8913001a1134035958706ee123408b86c30971008608b807a803f007400b82c8803b50cc00e800b00361b8c00b801f205e0ae48ae805108fa278200ec01f0dc6005c8178035003a0a3200fd7dd003e005c01089d7077a224c4bc834d001a4054ab090308043010c01a8020808700d4bab889112ca007c1a685e90016012c01c82b9008611ec02986c309ae4aec9084053802e045c2494043803e0d3437187db022e1b0c091814a8073005c229401f802e010cbab889511e2229400f804b002e010cbab889112ca002c01c801b205a275c35f92c10077409423d845f205500e6006801f002e405402580432eae224c4bc90310dbe34a4815847b09ae4092010c8b92ead007e00f801700865d5c44a88f10bd2263a00fc00d003e006c1ab401f802e010cbab801d912222bc3718017089e002c85380b1022e1c5a009c2f701e10036010801d00320034371834706920ebc1ca83a708fa207c04280b705be007a006c01d00320084009801703920d2c37181b1001a5094042818f13c9007601c83490dc6004c01082b9298e0e941c983ab075a0d1ca1284a72ade13ac1e9801d28661bd402998ad039e09ac400803b00b1014e1a3834909d60aac00540398042004c00b82bf054200e437885f30dc6129c10b403986b2004c00b82bf053e014a010c021003201a401c86e3068e) (ReplayFast.packedGroup 3 0xd62005c6e305da0034004800703621a14062800b00220064009887d29260054032806f013a00841c3807503420e840568067011e0f84324803b014e59f4025401590fa0afc04480af02ca01fa009c007001a002400885f300320afc371801505d9004600480070dc60bb41ac8013057e0042009c0070dc60314063806b0899002e00480070dc60bb400681b1013e27344db805900161f4c2f385f300320afc00a887d0696524c009898f00860f6c47480490256245cacd955100c6016c28e83bb00d600bc7034015869e02043788050801701641b0800a8027027c4e680590bce256c508400d800e00240d886e30392))) (q (ReplayFast.packedGroup 2 0x4d7c002808109ca1202009c009002217cc0d882c6801b24a4005c00b0026002c00480dd001a17cc003800f089206c4371801501220aec0118028802b002c004800d0be6001c0d8803d000609140bd80a0801b002c0068013808e001c007800903621b8c085860b0006020ca49802f02ee06340d7400d800e) (q (ReplayFast.packedGroup 1 0x1a14027819105da02143f680010686065c098806d0072029c4ec804a800b002400986350016001c00898910be61b8c342840705da01fc11c871300c2) (ReplayFast.packedGroup 0 0x24002800d000618f431a808b0c16001c0059237001e11240d886e32e5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39162 : (runProg 6 (evenMask 217) (s39162,get4 s39162 0) p39162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h86 h88 h90 h94 h98 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3259 127),(R Z6721 u98 98),(R u1 Z3 1)⟩,⟨Z694,Z4098,(R (R Z7734 u98 98) u104 104),Z694⟩,⟨(R u24 Z1624 24),Z4899,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2598 49),Z5686,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3458,(R Z7047 u82 82),(R u100 Z176 100)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4326,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5046,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨Z2790,(R Z5848 u42 42),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z346 79),Z3668,(R (R Z7251 u82 82) u98 98),(R u79 Z346 79)⟩,⟨Z1141,Z4636,Z1141,Z1141⟩,⟨Z2204,Z5190,Z2204,Z2204⟩,⟨(R Z2986 u42 42),Z6168,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z519 15),Z3858,(R Z7451 u98 98),(R u15 Z519 15)⟩,⟨Z1394,Z4760,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5432,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3119,(R Z6454 u98 98),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3291 127),(R (R Z6832 u94 94) u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z726 15),Z4138,(R Z7756 u98 98),(R u15 Z726 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z4926 u20 20),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2668 u36 36),Z5731,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z211 1),Z3506,(R Z7135 u98 98),(R u1 Z211 1)⟩,⟨Z950,Z4422,Z950,Z950⟩,⟨Z2016,(R Z5067 u20 20),Z2016,Z2016⟩,⟨(R u127 Z2837 127),Z5871,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3716,(R (R (R Z7273 u82 82) u104 104) u108 108),(R Z400 u88 88)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),(R Z4670 u42 42),(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z5240 u20 20) u42 42),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u90 Z3009 90),(R Z6200 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z578,Z3882,(R Z7640 u94 94),Z578⟩,⟨Z1429,(R Z4783 u20 20),Z1429,Z1429⟩,⟨(R (R Z2501 u104 104) u108 108),Z5462,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3163 127),(R Z6502 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R Z6908 u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z748 79),Z4182,(R Z7827 u104 104),(R u79 Z748 79)⟩,⟨(R u100 Z1799 100),(R Z4984 u42 42),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2691,Z5749,Z2691,Z2691⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3572,(R (R Z7197 u82 82) u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4484,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2108 u42 42),Z5101,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u24 Z2872 24),(R Z5992 u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,(R Z7291 u82 82),(R u65 Z441 65)⟩,⟨Z1277,Z4708,Z1277,Z1277⟩,⟨Z2328,(R Z5262 u20 20),Z2328,Z2328⟩,⟨(R u127 Z3057 127),(R Z6224 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z608,Z3998,(R Z7671 u104 104),Z608⟩,⟨Z1454,Z4835,Z1454,Z1454⟩,⟨(R u113 Z2527 113),Z5508,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3200,(R (R Z6549 u98 98) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R (R Z6994 u98 98) u104 104),(R u65 Z118 65)⟩,⟨(R u15 Z765 15),(R Z4234 u20 20),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1896 u38 38),Z5009,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z5830,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3616,(R Z7235 u82 82),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1063,Z4532,Z1063,Z1063⟩,⟨Z2169,Z5166,Z2169,Z2169⟩,⟨(R u49 Z2926 49),Z6068,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z489,Z3810,Z7373,Z489⟩,⟨Z1349,Z4736,Z1349,Z1349⟩,⟨(R u102 Z2379 102),(R (R Z5296 u20 20) u42 42),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3089,Z6284,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z657 79),Z4044,(R Z7699 u94 94),(R u79 Z657 79)⟩,⟨Z1510,Z4878,Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R Z5635 u42 42),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3235 63),(R Z6568 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3263 127),(R Z6738 u98 98),(R u1 Z7 1)⟩,⟨Z702,Z4106,(R (R Z7741 u98 98) u104 104),Z702⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z4904 u20 20),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2621 113),(R Z5692 u42 42),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3465,(R Z7075 u104 104),(R u100 Z182 100)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4342 u42 42),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5051,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u86 Z2794 86),(R Z5852 u42 42),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z357,Z3686,(R (R Z7255 u82 82) u98 98),Z357⟩,⟨Z1168,Z4646,Z1168,Z1168⟩,⟨Z2215,(R Z5210 u20 20),Z2215,Z2215⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6176 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z544 79),Z3863,(R (R Z7578 u94 94) u98 98),(R u79 Z544 79)⟩,⟨Z1413,Z4767,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5442,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3123 u108 108),Z6464,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3295 127),(R (R Z6843 u98 98) u108 108),(R u65 Z31 65)⟩,⟨(R u15 Z731 15),Z4148,(R (R Z7761 u98 98) u108 108),(R u15 Z731 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z4933 u20 20),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5735 u42 42),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3540,(R Z7176 u82 82),(R u65 Z225 65)⟩,⟨Z960,Z4440,Z960,Z960⟩,⟨(R Z2028 u104 104),(R Z5071 u20 20),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2847 127),(R Z5915 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3724,(R (R Z7277 u82 82) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),Z4678,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2300,(R Z5245 u20 20),Z2300,Z2300⟩,⟨Z3018,(R (R Z6207 u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z585,Z3886,(R Z7644 u98 98),Z585⟩,⟨(R u90 Z1433 90),Z4805,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5491 u42 42),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3175,(R Z6534 u98 98),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,(R Z6914 u82 82),(R u65 Z66 65)⟩,⟨(R u79 Z752 79),(R Z4194 u20 20),(R Z7832 u104 104),(R u79 Z752 79)⟩,⟨(R u100 Z1854 100),Z4989,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2700,(R Z5817 u42 42),Z2700,Z2700⟩⟩,⟨⟨Z275,Z3582,(R Z7215 u82 82),Z275⟩,⟨(R (R Z1022 u82 82) u88 88),Z4494,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2115,(R Z5131 u42 42),Z2115,Z2115⟩,⟨Z2880,Z6008,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z450 65),Z3762,Z7328,(R u65 Z450 65)⟩,⟨(R u90 Z1318 90),Z4715,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2344,(R Z5266 u20 20),Z2344,Z2344⟩,⟨Z3068,(R Z6230 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R Z615 u108 108),Z4006,Z7684,(R Z615 u108 108)⟩,⟨Z1465,Z4845,Z1465,Z1465⟩,⟨(R u113 Z2531 113),Z5596,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3208,(R Z6554 u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,(R Z6999 u98 98),(R u65 Z129 65)⟩,⟨(R u79 Z785 79),(R Z4241 u20 20),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1901 102),Z5030,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2750,Z5835,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z309 15),Z3632,(R (R Z7239 u82 82) u94 94),(R u15 Z309 15)⟩,⟨(R u86 Z1112 86),Z4540,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5173 u42 42),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u49 Z2932 49),Z6120,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z497 90),Z3816,(R Z7413 u98 98),(R u90 Z497 90)⟩,⟨Z1364,Z4743,Z1364,Z1364⟩,⟨(R u102 Z2385 102),(R Z5301 u20 20),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3093,(R Z6306 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z669,Z4052,(R (R (R Z7713 u94 94) u104 104) u108 108),Z669⟩,⟨Z1553,(R Z4883 u42 42),Z1553,Z1553⟩,⟨(R u49 Z2548 49),Z5648,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3243 63),(R Z6584 u108 108),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3267 63),(R (R Z6757 u82 82) u104 104),(R u1 Z18 1)⟩,⟨Z710,Z4112,(R Z7747 u98 98),Z710⟩,⟨Z1659,(R Z4914 u42 42),Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z5706,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3491,(R (R Z7118 u94 94) u98 98),(R u100 Z187 100)⟩,⟨(R (R Z887 u20 20) u22 22),Z4356,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1980,Z5055,Z1980,Z1980⟩,⟨(R u102 (R u86 Z2798 86) 102),Z5857,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z366,Z3691,(R Z7259 u82 82),Z366⟩,⟨(R Z1179 u88 88),(R Z4656 u42 42),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2237 u108 108),(R Z5216 u20 20),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u90 Z2998 90),(R Z6186 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z555 79),Z3873,(R Z7594 u98 98),(R u79 Z555 79)⟩,⟨(R u90 Z1421 90),(R Z4773 u20 20),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2465,Z5451,Z2465,Z2465⟩,⟨(R u63 Z3127 63),(R Z6473 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3299 127),(R Z6847 u98 98),(R u1 Z36 1)⟩,⟨(R u15 Z737 15),Z4166,(R Z7765 u98 98),(R u15 Z737 15)⟩,⟨Z1784,Z4954,Z1784,Z1784⟩,⟨(R u100 Z2681 100),Z5739,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3550,(R (R Z7183 u82 82) u108 108),(R u65 Z233 65)⟩,⟨Z966,Z4460,Z966,Z966⟩,⟨Z2040,Z5091,Z2040,Z2040⟩,⟨Z2855,(R Z5962 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3730,(R (R Z7283 u82 82) u108 108),(R u1 Z414 1)⟩,⟨(R u90 Z1262 90),Z4688,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2312,(R (R Z5251 u20 20) u42 42),Z2312,Z2312⟩,⟨(R u63 Z3036 63),(R (R Z6213 u82 82) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z590,Z3976,(R Z7648 u98 98),Z590⟩,⟨Z1437,Z4809,Z1437,Z1437⟩,⟨(R u49 Z2512 49),Z5496,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3184,(R Z6540 u98 98),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,(R Z6975 u104 104),(R u1 Z91 1)⟩,⟨(R u79 Z757 79),(R Z4208 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z4998,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u49 Z2707 49),(R Z5821 u42 42),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3591,(R (R Z7227 u82 82) u94 94),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1046 u22 22),Z4502,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2122,Z5140,Z2122,Z2122⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6036 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z460,Z3773,(R (R Z7343 u94 94) u98 98),Z460⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z4722,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2351,(R Z5287 u20 20),Z2351,Z2351⟩,⟨Z3075,Z6248,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z621 15),(R Z4024 u42 42),(R (R (R Z7690 u94 94) u98 98) u104 104),(R u15 Z621 15)⟩,⟨Z1493,(R Z4852 u42 42),Z1493,Z1493⟩,⟨(R u113 Z2535 113),Z5605,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3220,(R Z6558 u98 98),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z152,Z3420,(R Z7021 u104 104),Z152⟩,⟨(R u79 Z789 79),(R Z4245 u20 20),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1912,(R Z5036 u42 42),Z1912,Z1912⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5839 u42 42),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3639,(R (R (R Z7243 u82 82) u94 94) u108 108),(R u79 Z328 79)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z4548,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2189,(R Z5177 u42 42),Z2189,Z2189⟩,⟨(R u113 Z2947 113),(R Z6130 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3830,(R Z7429 u108 108),(R u90 Z502 90)⟩,⟨Z1375,Z4747,Z1375,Z1375⟩,⟨(R u102 Z2389 102),(R Z5306 u20 20),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3097,Z6404,Z3097,Z3097⟩⟩,⟨⟨Z681,Z4064,(R (R Z7717 u94 94) u104 104),Z681⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4887 u42 42),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),(R Z5656 u42 42),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3250 127),(R (R Z6634 u104 104) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3271 63),(R Z6819 u98 98),(R u65 Z22 65)⟩,⟨(R Z720 u94 94),Z4120,(R (R Z7751 u98 98) u104 104),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4920,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z5727,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3498,(R (R Z7130 u98 98) u104 104),(R u1 Z199 1)⟩,⟨(R Z940 u20 20),Z4360,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1999,(R Z5061 u20 20),Z1999,Z1999⟩,⟨(R u63 Z2815 63),Z5864,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z373 24),Z3701,(R Z7266 u82 82),(R u24 Z373 24)⟩,⟨(R u24 Z1191 24),(R Z4662 u42 42),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2248,(R Z5221 u20 20),Z2248,Z2248⟩,⟨(R u90 Z3004 90),(R (R Z6194 u82 82) u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z565,Z3878,(R (R Z7636 u94 94) u104 104),Z565⟩,⟨Z1425,(R Z4779 u20 20),Z1425,Z1425⟩,⟨Z2477,Z5458,Z2477,Z2477⟩,⟨(R u127 Z3152 127),Z6492,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3318,Z6898,(R u1 Z40 1)⟩,⟨(R u79 Z744 79),Z4174,(R Z7787 u108 108),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),Z4962,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2687 100),Z5744,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z244,Z3557,(R Z7190 u82 82),Z244⟩,⟨Z1005,Z4469,Z1005,Z1005⟩,⟨(R (R Z2053 u36 36) u38 38),Z5097,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u24 Z2863 24),Z5980,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z429,Z3737,(R Z7287 u82 82),Z429⟩,⟨(R u90 Z1268 90),Z4698,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2319,(R Z5256 u20 20),Z2319,Z2319⟩,⟨(R u127 Z3049 127),(R Z6218 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z599,(R Z3983 u20 20),(R Z7655 u108 108),Z599⟩,⟨Z1445,Z4826,Z1445,Z1445⟩,⟨(R u49 Z2520 49),Z5504,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3196,(R (R Z6544 u98 98) u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,(R (R Z6985 u94 94) u104 104),(R u1 Z104 1)⟩,⟨(R u15 Z761 15),(R (R Z4225 u20 20) u42 42),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1886,Z5004,Z1886,Z1886⟩,⟨(R u113 Z2727 113),Z5826,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3602,(R (R Z7231 u82 82) u104 104),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u86 Z1053 86),Z4512,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2133,Z5145,Z2133,Z2133⟩,⟨Z2912,(R Z6059 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3795,(R (R Z7357 u98 98) u108 108),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z4730,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2375,(R Z5291 u20 20),Z2375,Z2375⟩,⟨Z3085,Z6264,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),Z4036,(R (R Z7694 u94 94) u98 98),(R u79 Z646 79)⟩,⟨(R Z1497 u94 94),Z4857,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2540 113),Z5630,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3227 u94 94),(R Z6563 u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3451,(R (R Z7042 u82 82) u94 94),(R (R Z166 u20 20) u36 36)⟩,⟨(R u79 Z793 79),(R Z4250 u20 20),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1958 102),(R Z5041 u42 42),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2782 102),(R Z5844 u42 42),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3649,(R (R Z7247 u82 82) u94 94),(R u79 Z340 79)⟩,⟨(R u24 Z1130 24),(R Z4624 u42 42),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2197,Z5185,Z2197,Z2197⟩,⟨(R u113 Z2956 113),(R Z6142 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,Z3847,(R (R Z7437 u94 94) u104 104),Z512⟩,⟨Z1389,(R Z4751 u20 20),Z1389,Z1389⟩,⟨(R u102 Z2394 102),(R Z5310 u20 20),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3110,Z6428,Z3110,Z3110⟩⟩,⟨⟨Z690,Z4078,(R Z7728 u94 94),Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4891,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z5660,Z2594,Z2594⟩,⟨(R u127 Z3254 127),Z6672,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3260 127),(R Z6726 u108 108),(R u1 Z4 1)⟩,⟨Z695,Z4100,(R Z7735 u98 98),Z695⟩,⟨Z1629,Z4900,Z1629,Z1629⟩,⟨(R u49 Z2606 49),(R Z5689 u42 42),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3460,(R (R Z7048 u82 82) u108 108),(R u100 Z177 100)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4327,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5047,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u102 Z2791 102),(R Z5849 u42 42),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z349,Z3680,(R (R (R Z7252 u82 82) u98 98) u108 108),Z349⟩,⟨Z1142,Z4638,Z1142,Z1142⟩,⟨Z2205,Z5191,Z2205,Z2205⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6170 u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z531 15),Z3859,Z7483,(R u15 Z531 15)⟩,⟨Z1400,(R Z4761 u42 42),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5436 u42 42),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3120 u108 108),(R Z6455 u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3292 127),(R Z6837 u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z727 15),Z4140,(R Z7758 u98 98),(R u15 Z727 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z4929 u20 20),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2669 u20 20),(R Z5732 u42 42),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3517,(R Z7155 u104 104),(R u1 Z213 1)⟩,⟨Z951,Z4424,Z951,Z951⟩,⟨(R Z2024 u104 104),(R Z5068 u20 20),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2840 127),Z5872,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3718,(R (R Z7274 u82 82) u104 104),(R Z401 u104 104)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R Z4672 u42 42),(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5242 u20 20),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u90 Z3010 90),(R Z6202 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z579,Z3883,(R Z7641 u94 94),Z579⟩,⟨Z1430,Z4800,Z1430,Z1430⟩,⟨(R (R Z2502 u104 104) u108 108),Z5463,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z6507 u94 94) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,(R (R Z6910 u82 82) u104 104),(R u1 Z45 1)⟩,⟨(R u79 Z749 79),Z4184,(R Z7828 u104 104),(R u79 Z749 79)⟩,⟨(R u100 Z1800 100),Z4985,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2692 100),Z5750,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3575,(R Z7198 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4486 u42 42),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2110,(R Z5120 u42 42),Z2110,Z2110⟩,⟨(R u24 Z2875 24),Z5994,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R Z7292 u82 82),(R u65 Z446 65)⟩,⟨Z1280,Z4710,Z1280,Z1280⟩,⟨Z2339,(R Z5263 u20 20),Z2339,Z2339⟩,⟨(R u127 Z3061 127),(R Z6226 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z612,Z4000,(R Z7679 u108 108),Z612⟩,⟨Z1455,Z4836,Z1455,Z1455⟩,⟨(R u113 Z2528 113),Z5587,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3201,(R (R Z6550 u98 98) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,(R Z6995 u98 98),(R u65 Z126 65)⟩,⟨(R u15 Z766 15),(R Z4236 u20 20),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,Z5010,Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z5832,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3618,(R Z7236 u82 82),Z300⟩,⟨Z1064,Z4534,Z1064,Z1064⟩,⟨Z2172,Z5168,Z2172,Z2172⟩,⟨(R u49 Z2927 49),(R Z6102 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3811,(R (R Z7378 u104 104) u108 108),(R u90 Z491 90)⟩,⟨Z1350,Z4738,Z1350,Z1350⟩,⟨Z2380,(R (R Z5297 u20 20) u42 42),Z2380,Z2380⟩,⟨Z3090,Z6288,Z3090,Z3090⟩⟩,⟨⟨(R u79 Z658 79),Z4046,(R Z7704 u94 94),(R u79 Z658 79)⟩,⟨Z1516,Z4879,Z1516,Z1516⟩,⟨(R u49 Z2545 49),(R Z5636 u42 42),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3237 63),Z6572,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3264,(R Z6752 u82 82),(R u1 Z8 1)⟩,⟨Z704,Z4107,(R Z7742 u98 98),Z704⟩,⟨(R Z1655 u94 94),Z4906,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2622 113),Z5700,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3467,Z7079,(R u100 Z183 100)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4344 u42 42),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5052,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z5853,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u24 Z359 24),Z3688,(R (R Z7256 u82 82) u98 98),(R u24 Z359 24)⟩,⟨Z1171,Z4648,Z1171,Z1171⟩,⟨Z2229,(R Z5211 u20 20),Z2229,Z2229⟩,⟨Z2992,(R Z6182 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z545 79),Z3864,(R (R Z7581 u94 94) u104 104),(R u79 Z545 79)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4769 u20 20),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5443,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3124,(R Z6466 u104 104),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3296 127),(R Z6844 u98 98),(R u65 Z32 65)⟩,⟨(R u15 Z732 15),Z4158,(R (R Z7762 u98 98) u108 108),(R u15 Z732 15)⟩,⟨Z1765,(R Z4934 u20 20),Z1765,Z1765⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z5736 u42 42),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3545,(R (R Z7177 u82 82) u94 94),(R u65 Z226 65)⟩,⟨Z961,(R Z4444 u42 42),Z961,Z961⟩,⟨Z2029,(R Z5072 u20 20),Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z5918,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3726,(R (R Z7278 u82 82) u108 108),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1257 u26 26),Z4680,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2301,(R Z5246 u20 20),Z2301,Z2301⟩,⟨(R u63 Z3023 63),(R (R Z6208 u82 82) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z586,Z3930,(R (R Z7645 u98 98) u104 104),Z586⟩,⟨(R u90 Z1434 90),(R Z4806 u42 42),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2509 49),(R Z5492 u42 42),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3177,(R Z6536 u98 98),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3352,(R Z6915 u82 82),(R (R Z87 u82 82) u98 98)⟩,⟨(R u79 Z753 79),(R Z4196 u20 20),(R Z7846 u108 108),(R u79 Z753 79)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),Z4991,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨(R u49 Z2701 49),(R Z5818 u42 42),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3585,(R (R Z7220 u82 82) u104 104),(R u86 Z276 86)⟩,⟨Z1023,Z4496,Z1023,Z1023⟩,⟨Z2116,Z5134,Z2116,Z2116⟩,⟨Z2886,(R Z6010 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z452 65),Z3763,(R Z7332 u94 94),(R u65 Z452 65)⟩,⟨(R u90 Z1324 90),Z4716,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2345,(R Z5267 u20 20),Z2345,Z2345⟩,⟨Z3071,(R Z6231 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z616 u108 108),Z4008,Z7685,(R Z616 u108 108)⟩,⟨Z1470,Z4846,Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z5600,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3209,(R Z6555 u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3413,(R (R Z7017 u104 104) u108 108),(R u65 Z130 65)⟩,⟨(R u79 Z786 79),(R Z4242 u20 20),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1905 102),Z5032,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2753,Z5836,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z315 15),Z3633,(R (R Z7240 u82 82) u94 94),(R u15 Z315 15)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z4542,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5174 u42 42),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u113 Z2940 113),Z6122,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3817,Z7419,(R u90 Z499 90)⟩,⟨Z1366,(R Z4744 u42 42),Z1366,Z1366⟩,⟨Z2386,(R Z5302 u20 20),Z2386,Z2386⟩,⟨Z3094,(R Z6310 u98 98),Z3094,Z3094⟩⟩,⟨⟨Z671,(R Z4054 u20 20),(R (R Z7714 u94 94) u104 104),Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4884 u42 42),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z5650,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3247 63),Z6596,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3268 63),(R (R Z6759 u82 82) u108 108),(R u65 Z19 65)⟩,⟨Z712,Z4113,(R (R Z7748 u98 98) u104 104),Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4915,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z5707,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z188,Z3493,(R Z7119 u94 94),Z188⟩,⟨(R (R Z889 u22 22) u26 26),Z4357,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1981,Z5056,Z1981,Z1981⟩,⟨(R u102 (R u86 Z2799 86) 102),Z5858,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u24 Z369 24),Z3694,(R (R Z7260 u82 82) u108 108),(R u24 Z369 24)⟩,⟨(R Z1180 u88 88),(R Z4658 u42 42),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2238 u108 108),(R Z5218 u20 20),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z3001 90),(R Z6188 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z556 79),Z3874,(R Z7614 u104 104),(R u79 Z556 79)⟩,⟨(R u90 Z1422 90),(R Z4776 u20 20),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2471,Z5452,Z2471,Z2471⟩,⟨(R u63 Z3128 63),(R Z6474 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3300 127),(R (R Z6864 u104 104) u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z741 15),Z4168,(R Z7766 u98 98),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),Z4955,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2682,Z5740,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z237 65),Z3551,(R Z7184 u82 82),(R u65 Z237 65)⟩,⟨Z967,Z4464,Z967,Z967⟩,⟨Z2050,Z5094,Z2050,Z2050⟩,⟨Z2859,(R Z5964 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3732,(R (R Z7284 u82 82) u108 108),(R u1 Z415 1)⟩,⟨(R u90 Z1264 90),Z4692,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2313,(R Z5253 u20 20),Z2313,Z2313⟩,⟨(R u63 Z3037 63),(R (R Z6214 u82 82) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z591,Z3978,(R Z7649 u98 98),Z591⟩,⟨Z1438,Z4810,Z1438,Z1438⟩,⟨(R u49 Z2514 49),Z5497,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3186,(R (R Z6541 u98 98) u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3370,(R Z6977 u108 108),(R u1 Z92 1)⟩,⟨Z758,(R Z4210 u20 20),Z758,Z758⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),Z4999,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨(R u49 Z2712 49),Z5823,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3593,(R (R Z7228 u82 82) u98 98),(R u86 Z285 86)⟩,⟨(R Z1048 u22 22),Z4506,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2125,(R Z5141 u42 42),Z2125,Z2125⟩,⟨(R (R Z2909 u88 88) u104 104),Z6040,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z470,Z3774,(R (R Z7346 u94 94) u104 104),Z470⟩,⟨(R (R u90 Z1337 90) u94 94),Z4724,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2352,(R Z5288 u20 20),Z2352,Z2352⟩,⟨Z3079,(R Z6254 u98 98),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z622 15),Z4028,(R (R Z7691 u94 94) u98 98),(R u15 Z622 15)⟩,⟨(R Z1494 u94 94),Z4853,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2536 113),Z5607,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3224,(R Z6559 u98 98),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3432,(R Z7028 u108 108),(R Z163 u36 36)⟩,⟨(R u79 Z790 79),(R Z4246 u20 20),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1913,(R Z5038 u42 42),Z1913,Z1913⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5840 u42 42),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3641,(R (R Z7244 u82 82) u94 94),(R u79 Z331 79)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4550,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2191,Z5179,Z2191,Z2191⟩,⟨(R u113 Z2952 113),(R Z6132 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3842,Z7430,(R u90 Z504 90)⟩,⟨Z1376,Z4748,Z1376,Z1376⟩,⟨Z2390,(R Z5307 u20 20),Z2390,Z2390⟩,⟨Z3099,(R Z6410 u98 98),Z3099,Z3099⟩⟩,⟨⟨Z683,Z4072,(R (R Z7724 u94 94) u108 108),Z683⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4888 u42 42),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z5657,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3251 127),(R Z6652 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3272 63),(R Z6824 u108 108),(R u65 Z23 65)⟩,⟨(R Z721 u94 94),(R Z4122 u20 20),(R (R Z7752 u98 98) u104 104),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4922 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z5728,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3500,(R Z7131 u98 98),(R u1 Z200 1)⟩,⟨(R Z941 u20 20),Z4362,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2001,(R Z5062 u20 20),Z2001,Z2001⟩,⟨(R u63 Z2824 63),Z5868,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z375,Z3703,(R (R Z7267 u82 82) u108 108),Z375⟩,⟨(R u24 Z1192 24),(R Z4663 u42 42),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2249,(R Z5235 u20 20),Z2249,Z2249⟩,⟨Z3005,(R (R Z6195 u82 82) u98 98),Z3005,Z3005⟩⟩,⟨⟨Z567,Z3879,(R Z7637 u94 94),Z567⟩,⟨Z1426,(R Z4780 u20 20),Z1426,Z1426⟩,⟨Z2478,Z5459,Z2478,Z2478⟩,⟨(R u127 Z3153 127),(R (R Z6494 u94 94) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,(R Z6905 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z745 79),Z4176,(R (R Z7823 u104 104) u108 108),(R u79 Z745 79)⟩,⟨(R u100 Z1796 100),Z4963,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2688,Z5746,Z2688,Z2688⟩⟩,⟨⟨Z247,Z3559,(R (R Z7191 u82 82) u94 94),Z247⟩,⟨Z1006,Z4470,Z1006,Z1006⟩,⟨(R (R Z2056 u36 36) u38 38),Z5098,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u24 Z2866 24),Z5982,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R Z7288 u82 82),(R u65 Z434 65)⟩,⟨(R u90 Z1271 90),Z4700,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2321,(R Z5257 u20 20),Z2321,Z2321⟩,⟨(R u127 Z3050 127),(R Z6220 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z602,(R Z3984 u20 20),(R (R Z7668 u104 104) u108 108),Z602⟩,⟨Z1447,Z4827,Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z5505,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3197,(R Z6545 u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3376,(R Z6986 u94 94),(R u65 Z115 65)⟩,⟨(R u15 Z762 15),(R (R Z4227 u20 20) u42 42),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1892 u38 38),(R Z5005 u42 42),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),Z5827,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3613,(R Z7232 u82 82),(R u86 Z290 86)⟩,⟨(R u86 Z1057 86),Z4524,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2134,Z5146,Z2134,Z2134⟩,⟨(R u49 Z2914 49),(R Z6062 u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3797,(R Z7359 u98 98),(R (R Z485 u26 26) u42 42)⟩,⟨Z1341,Z4732,Z1341,Z1341⟩,⟨(R u102 Z2376 102),(R (R Z5292 u20 20) u42 42),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3086,(R Z6268 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),Z4038,(R (R Z7695 u94 94) u98 98),(R u79 Z647 79)⟩,⟨Z1499,Z4858,Z1499,Z1499⟩,⟨Z2541,(R Z5632 u42 42),Z2541,Z2541⟩,⟨(R Z3228 u94 94),(R Z6564 u98 98),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3452,(R (R Z7043 u82 82) u98 98),(R (R Z167 u20 20) u36 36)⟩,⟨(R u79 Z794 79),Z4318,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1959 102),Z5043,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u86 Z2783 86),(R Z5845 u42 42),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3651,(R (R Z7248 u82 82) u98 98),(R u79 Z341 79)⟩,⟨(R u24 Z1132 24),Z4626,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2198,Z5187,Z2198,Z2198⟩,⟨(R u113 Z2958 113),(R Z6144 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3848,(R (R Z7446 u98 98) u104 104),(R u15 Z513 15)⟩,⟨Z1390,Z4753,Z1390,Z1390⟩,⟨Z2397,(R Z5311 u20 20),Z2397,Z2397⟩,⟨Z3112,(R Z6432 u108 108),Z3112,Z3112⟩⟩,⟨⟨Z691,Z4080,(R Z7730 u94 94),Z691⟩,⟨Z1606,Z4892,Z1606,Z1606⟩,⟨(R u49 Z2595 49),Z5661,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3255 127),(R Z6688 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3261 127),Z6727,(R u1 Z5 1)⟩,⟨Z696,Z4104,(R (R Z7736 u98 98) u108 108),Z696⟩,⟨Z1651,Z4901,Z1651,Z1651⟩,⟨(R u49 Z2608 49),(R Z5690 u42 42),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3462,(R Z7050 u82 82),(R u100 Z180 100)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4328,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5048,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u86 Z2792 86),(R Z5850 u42 42),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z353,Z3682,(R (R Z7253 u82 82) u98 98),Z353⟩,⟨Z1155,Z4640,Z1155,Z1155⟩,⟨Z2212,Z5192,Z2212,Z2212⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6172 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z539 79),Z3860,(R Z7567 u94 94),(R u79 Z539 79)⟩,⟨Z1401,Z4764,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5439,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3121 u108 108),(R Z6456 u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3293 127),(R Z6840 u98 98),(R u65 Z28 65)⟩,⟨(R u15 Z728 15),Z4142,(R (R Z7759 u98 98) u108 108),(R u15 Z728 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z4930 u20 20) u42 42),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z5733 u42 42),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨Z218,Z3521,(R Z7156 u104 104),Z218⟩,⟨Z952,Z4426,Z952,Z952⟩,⟨(R Z2025 u104 104),(R Z5069 u20 20),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2841 127),Z5907,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3719,(R (R Z7275 u82 82) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),Z4674,(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5243 u20 20),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u90 Z3011 90),(R Z6204 u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z580,Z3884,(R Z7642 u94 94),Z580⟩,⟨(R u90 Z1431 90),Z4801,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2503 u108 108),Z5485,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6512 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R Z6911 u82 82),(R u65 Z62 65)⟩,⟨(R u79 Z750 79),Z4186,(R Z7829 u104 104),(R u79 Z750 79)⟩,⟨Z1808,Z4987,Z1808,Z1808⟩,⟨(R u100 Z2693 100),Z5751,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3578,(R Z7199 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1020 u82 82),(R Z4488 u42 42),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2112,Z5124,Z2112,Z2112⟩,⟨(R u24 Z2878 24),Z5996,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3760,Z7303,(R u65 Z447 65)⟩,⟨Z1287,Z4712,Z1287,Z1287⟩,⟨Z2342,(R Z5264 u20 20),Z2342,Z2342⟩,⟨(R u127 Z3062 127),(R Z6227 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4002,(R Z7680 u108 108),(R Z613 u108 108)⟩,⟨Z1456,Z4838,Z1456,Z1456⟩,⟨(R u113 Z2529 113),(R Z5591 u42 42),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3202,(R (R Z6551 u98 98) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,(R (R Z6996 u98 98) u108 108),(R u65 Z127 65)⟩,⟨(R u15 Z767 15),(R Z4238 u20 20),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),Z5011,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2744 113),Z5833,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3619,(R Z7237 u82 82),(R u15 Z305 15)⟩,⟨Z1065,Z4536,Z1065,Z1065⟩,⟨Z2181,Z5169,Z2181,Z2181⟩,⟨(R u49 Z2929 49),(R Z6104 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3813,(R Z7390 u108 108),(R u90 Z495 90)⟩,⟨Z1355,Z4739,Z1355,Z1355⟩,⟨(R u102 Z2382 102),(R Z5299 u20 20),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3091,Z6292,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z659 79),Z4048,(R Z7706 u94 94),(R u79 Z659 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z4881,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2546 49),(R Z5637 u42 42),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3239 63),(R Z6576 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3265 63),(R (R Z6753 u82 82) u94 94),(R u1 Z9 1)⟩,⟨Z706,Z4108,(R (R Z7743 u98 98) u108 108),Z706⟩,⟨(R (R Z1656 u88 88) u94 94),Z4909,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2623 113),Z5704,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3488,(R Z7108 u98 98),(R u100 Z185 100)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4348,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1977,Z5053,Z1977,Z1977⟩,⟨(R u102 Z2796 102),Z5854,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u24 Z363 24),Z3689,(R Z7257 u82 82),(R u24 Z363 24)⟩,⟨(R Z1176 u88 88),(R Z4652 u42 42),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2230,(R Z5214 u20 20),Z2230,Z2230⟩,⟨Z2994,(R Z6184 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z550 79),Z3866,(R (R Z7590 u98 98) u104 104),(R u79 Z550 79)⟩,⟨(R Z1419 u20 20),(R Z4771 u20 20),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5447 u42 42),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3125 63),(R Z6468 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3297 127),(R Z6845 u98 98),(R u65 Z34 65)⟩,⟨(R u15 Z734 15),Z4160,(R Z7763 u98 98),(R u15 Z734 15)⟩,⟨Z1782,(R Z4935 u20 20),Z1782,Z1782⟩,⟨Z2678,(R Z5737 u42 42),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3546,(R (R Z7178 u82 82) u98 98),(R u65 Z227 65)⟩,⟨Z964,Z4456,Z964,Z964⟩,⟨Z2038,Z5089,Z2038,Z2038⟩,⟨(R u127 Z2850 127),Z5958,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3727,(R Z7280 u82 82),Z406⟩,⟨(R Z1259 u26 26),Z4682,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2303,(R Z5247 u20 20),Z2303,Z2303⟩,⟨(R u63 Z3024 63),(R Z6210 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z588,Z3958,(R Z7646 u98 98),Z588⟩,⟨(R u90 Z1435 90),Z4807,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2510 49),(R Z5493 u42 42),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3182,(R Z6538 u98 98),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z88,Z3355,(R Z6964 u104 104),Z88⟩,⟨(R u79 Z754 79),(R Z4204 u20 20),Z7852,(R u79 Z754 79)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R Z4995 u42 42),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨(R u49 Z2705 49),(R Z5819 u42 42),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3587,(R (R Z7222 u82 82) u108 108),(R u102 Z277 102)⟩,⟨(R Z1044 u22 22),Z4498,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2119,Z5135,Z2119,Z2119⟩,⟨(R Z2906 u104 104),Z6028,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z455,Z3764,(R Z7333 u98 98),Z455⟩,⟨(R u90 Z1330 90),Z4718,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2347,(R (R Z5285 u20 20) u42 42),Z2347,Z2347⟩,⟨Z3073,(R Z6232 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R Z617 u108 108),Z4018,(R (R Z7688 u94 94) u98 98),(R Z617 u108 108)⟩,⟨Z1471,Z4848,Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R Z5601 u42 42),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3214,(R Z6556 u98 98),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z139,Z3417,(R Z7018 u104 104),Z139⟩,⟨(R u79 Z787 79),(R Z4243 u20 20),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1906 102),Z5033,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2775 u22 22),Z5837,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z318 15),Z3635,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u15 Z318 15)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z4544,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2187 u98 98),(R Z5175 u42 42),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2943 113),Z6124,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z500,Z3823,(R Z7423 u94 94),Z500⟩,⟨Z1369,Z4745,Z1369,Z1369⟩,⟨Z2387,(R Z5303 u20 20),Z2387,Z2387⟩,⟨Z3095,(R Z6312 u98 98),Z3095,Z3095⟩⟩,⟨⟨Z677,(R Z4056 u20 20),(R (R Z7715 u94 94) u104 104),Z677⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4885 u42 42),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z5651,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3248 127),Z6600,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3269 63),(R Z6808 u98 98),(R u65 Z20 65)⟩,⟨Z715,Z4116,(R (R (R Z7749 u98 98) u104 104) u108 108),Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4917,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z5725 u42 42),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3495,(R Z7122 u94 94),Z194⟩,⟨Z917,Z4358,Z917,Z917⟩,⟨Z1989,(R Z5058 u20 20),Z1989,Z1989⟩,⟨Z2806,Z5860,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z370 24),Z3696,(R Z7264 u82 82),(R u24 Z370 24)⟩,⟨Z1181,(R Z4660 u42 42),Z1181,Z1181⟩,⟨(R Z2240 u108 108),(R Z5219 u20 20),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3002,(R (R Z6190 u82 82) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z557 79),Z3875,(R (R Z7633 u94 94) u98 98),(R u79 Z557 79)⟩,⟨(R u90 Z1423 90),(R (R Z4777 u20 20) u42 42),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2475,Z5456,Z2475,Z2475⟩,⟨(R u63 Z3140 63),(R Z6476 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3316,(R Z6865 u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z742 79),Z4170,(R Z7767 u98 98),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R Z4959 u42 42),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2683 100),Z5741,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3553,(R Z7185 u82 82),(R u65 Z238 65)⟩,⟨Z969,Z4466,Z969,Z969⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5095 u42 42),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2860,Z5968,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z424 1),Z3733,(R (R Z7285 u82 82) u108 108),(R u1 Z424 1)⟩,⟨(R u90 Z1265 90),Z4694,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2317,(R Z5254 u20 20),Z2317,Z2317⟩,⟨Z3042,(R (R Z6215 u82 82) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z593,Z3980,(R Z7650 u98 98),Z593⟩,⟨Z1439,Z4811,Z1439,Z1439⟩,⟨(R u49 Z2515 49),Z5500,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3194,(R (R Z6542 u98 98) u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,Z6978,(R u1 Z100 1)⟩,⟨(R u15 Z759 15),(R Z4212 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,Z5000,Z1871,Z1871⟩,⟨(R u49 Z2717 49),Z5824,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3595,(R Z7229 u82 82),(R u86 Z287 86)⟩,⟨(R u86 Z1051 86),Z4508,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2130,Z5143,Z2130,Z2130⟩,⟨(R (R Z2910 u88 88) u104 104),Z6056,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3793,(R Z7351 u94 94),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4726,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2358,(R Z5289 u20 20),Z2358,Z2358⟩,⟨Z3080,(R Z6256 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z634 15),Z4032,(R (R (R Z7692 u94 94) u98 98) u108 108),(R u15 Z634 15)⟩,⟨(R Z1495 u94 94),Z4855,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2537 113),Z5628,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3225 u94 94),(R Z6560 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3434,Z7031,(R (R Z164 u20 20) u36 36)⟩,⟨(R u79 Z791 79),(R Z4247 u20 20),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1917,(R Z5039 u42 42),Z1917,Z1917⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z5841 u42 42),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3642,(R (R Z7245 u82 82) u94 94),(R u79 Z334 79)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z4552,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2192,Z5180,Z2192,Z2192⟩,⟨(R u113 Z2953 113),Z6134,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3843,(R (R Z7434 u94 94) u98 98),(R u90 Z505 90)⟩,⟨Z1382,Z4749,Z1382,Z1382⟩,⟨(R u102 Z2391 102),(R Z5308 u20 20),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3106,(R Z6412 u98 98),Z3106,Z3106⟩⟩,⟨⟨Z688,Z4074,(R (R Z7726 u94 94) u108 108),Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4889,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),Z5658,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3252 127),Z6669,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3273 63),Z6827,(R u65 Z24 65)⟩,⟨(R Z722 u94 94),(R Z4124 u20 20),(R (R Z7753 u98 98) u104 104),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4924 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z5729,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3503,(R (R Z7132 u98 98) u108 108),(R u1 Z201 1)⟩,⟨Z948,Z4364,Z948,Z948⟩,⟨Z2002,(R Z5065 u20 20),Z2002,Z2002⟩,⟨(R u63 Z2826 63),Z5869,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z380,Z3704,(R Z7269 u82 82),Z380⟩,⟨(R u24 Z1202 24),(R Z4664 u42 42),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2252,(R Z5236 u20 20),Z2252,Z2252⟩,⟨(R u90 Z3006 90),(R (R Z6196 u82 82) u98 98),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z568,Z3880,(R (R Z7638 u94 94) u108 108),Z568⟩,⟨Z1427,(R Z4781 u20 20),Z1427,Z1427⟩,⟨Z2479,Z5460,Z2479,Z2479⟩,⟨(R u127 Z3154 127),(R (R Z6496 u94 94) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R (R Z6906 u82 82) u94 94),(R u1 Z42 1)⟩,⟨(R u79 Z746 79),Z4178,(R (R Z7824 u104 104) u108 108),(R u79 Z746 79)⟩,⟨(R u100 Z1797 100),Z4964,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2689 100),Z5747,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z249,Z3560,(R (R Z7192 u82 82) u98 98),Z249⟩,⟨Z1016,Z4471,Z1016,Z1016⟩,⟨Z2083,Z5099,Z2083,Z2083⟩,⟨Z2870,Z5984,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z437 65),Z3741,(R Z7289 u82 82),(R u65 Z437 65)⟩,⟨Z1273,Z4704,Z1273,Z1273⟩,⟨Z2326,(R Z5260 u20 20),Z2326,Z2326⟩,⟨(R u127 Z3051 127),(R Z6222 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z603,Z3990,(R Z7669 u104 104),Z603⟩,⟨Z1452,(R Z4831 u42 42),Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z5506,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3198,(R Z6546 u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3378,(R (R Z6987 u94 94) u108 108),(R u65 Z116 65)⟩,⟨(R u15 Z763 15),(R (R Z4228 u20 20) u42 42),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1893 u38 38),Z5006,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2732 113),Z5828,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3614,(R (R Z7233 u82 82) u108 108),(R u102 Z291 102)⟩,⟨(R u86 Z1058 86),(R Z4526 u42 42),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2135,Z5147,Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R Z6063 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z486,Z3799,(R Z7360 u98 98),Z486⟩,⟨Z1343,Z4733,Z1343,Z1343⟩,⟨Z2377,(R (R Z5294 u20 20) u42 42),Z2377,Z2377⟩,⟨Z3087,Z6272,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),Z4040,(R (R Z7696 u94 94) u98 98),(R u79 Z648 79)⟩,⟨Z1503,(R Z4876 u42 42),Z1503,Z1503⟩,⟨(R u49 Z2542 49),(R Z5633 u42 42),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3229 u94 94),(R Z6566 u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3454,(R Z7044 u82 82),(R u100 Z174 100)⟩,⟨Z810,Z4322,Z810,Z810⟩,⟨(R u102 Z1960 102),Z5044,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u86 Z2788 86),(R Z5846 u42 42),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3661,(R (R Z7249 u82 82) u98 98),(R u79 Z343 79)⟩,⟨(R u24 Z1135 24),Z4628,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2199,Z5188,Z2199,Z2199⟩,⟨Z2961,Z6148,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z517 15),Z3854,(R (R Z7448 u98 98) u108 108),(R u15 Z517 15)⟩,⟨Z1392,Z4756,Z1392,Z1392⟩,⟨Z2401,(R Z5312 u20 20),Z2401,Z2401⟩,⟨Z3115,Z6448,Z3115,Z3115⟩⟩,⟨⟨Z692,Z4092,(R Z7731 u94 94),Z692⟩,⟨(R u24 Z1617 24),Z4895,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2596 49),Z5662,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3257 127),Z6703,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3262 127),(R Z6731 u82 82),(R u1 Z6 1)⟩,⟨Z697,Z4105,(R Z7740 u98 98),Z697⟩,⟨(R (R Z1653 u88 88) u94 94),Z4902,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2610 49),(R Z5691 u42 42),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z181,Z3463,(R Z7058 u98 98),Z181⟩,⟨(R u113 (R u65 Z853 65) 113),Z4340,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5049,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2793 102),(R Z5851 u42 42),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u24 Z356 24),Z3684,(R (R Z7254 u82 82) u98 98),(R u24 Z356 24)⟩,⟨Z1167,Z4644,Z1167,Z1167⟩,⟨Z2214,(R Z5209 u20 20),Z2214,Z2214⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6174 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z543 79),Z3861,(R Z7568 u98 98),(R u79 Z543 79)⟩,⟨Z1404,Z4765,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5440,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3122 u108 108),Z6460,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3294 127),(R (R Z6841 u98 98) u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z730 15),Z4146,(R (R Z7760 u98 98) u108 108),(R u15 Z730 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z4931 u20 20),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z5734 u42 42),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3524,Z7170,(R u65 Z221 65)⟩,⟨Z953,Z4428,Z953,Z953⟩,⟨(R Z2027 u104 104),(R Z5070 u20 20),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),(R Z5914 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3722,(R (R Z7276 u82 82) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1235,Z4676,Z1235,Z1235⟩,⟨Z2295,(R Z5244 u20 20),Z2295,Z2295⟩,⟨Z3012,(R (R Z6206 u82 82) u104 104),Z3012,Z3012⟩⟩,⟨⟨Z581,Z3885,(R Z7643 u98 98),Z581⟩,⟨(R u90 Z1432 90),Z4802,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2504 u104 104),(R Z5490 u42 42),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3166 127),(R Z6526 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R (R Z6912 u82 82) u108 108),(R u65 Z63 65)⟩,⟨(R u79 Z751 79),Z4188,(R Z7831 u104 104),(R u79 Z751 79)⟩,⟨Z1817,Z4988,Z1817,Z1817⟩,⟨Z2695,Z5752,Z2695,Z2695⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3579,(R Z7200 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1021 u88 88),Z4492,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2113,Z5127,Z2113,Z2113⟩,⟨(R u24 Z2879 24),(R Z6002 u104 104),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3761,(R Z7321 u94 94),(R u65 Z449 65)⟩,⟨(R u90 Z1317 90),Z4714,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2343,(R Z5265 u20 20),Z2343,Z2343⟩,⟨(R u127 Z3063 127),(R Z6228 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4004,Z7682,(R Z614 u108 108)⟩,⟨Z1464,(R Z4842 u42 42),Z1464,Z1464⟩,⟨(R u113 Z2530 113),Z5595,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3203,(R (R Z6552 u98 98) u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3403,(R Z6998 u98 98),(R u65 Z128 65)⟩,⟨(R u15 Z768 15),(R Z4240 u20 20),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1900 102),(R Z5029 u42 42),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2745 113),Z5834,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3620,(R (R (R Z7238 u82 82) u94 94) u98 98),(R u15 Z308 15)⟩,⟨Z1075,Z4538,Z1075,Z1075⟩,⟨(R (R Z2183 u98 98) u108 108),Z5170,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u49 Z2930 49),Z6108,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z496,Z3814,(R Z7412 u94 94),Z496⟩,⟨Z1356,Z4740,Z1356,Z1356⟩,⟨(R u102 Z2383 102),(R Z5300 u20 20),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3092,Z6304,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z660 79),Z4050,(R (R Z7712 u94 94) u104 104),(R u79 Z660 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z4882,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2547 49),Z5647,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3240 63),Z6580,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3266 63),(R (R Z6754 u82 82) u98 98),(R u1 Z12 1)⟩,⟨Z708,Z4110,(R Z7745 u98 98),Z708⟩,⟨(R Z1657 u88 88),Z4910,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2624 113),Z5705,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3489,Z7116,(R u100 Z186 100)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4354,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1978,Z5054,Z1978,Z1978⟩,⟨(R u86 Z2797 86),Z5855,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u24 Z365 24),Z3690,(R (R Z7258 u82 82) u104 104),(R u24 Z365 24)⟩,⟨(R Z1177 u88 88),(R Z4654 u42 42),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2236 u108 108),(R (R Z5215 u20 20) u42 42),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z2995 90),(R Z6185 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z551 79),Z3868,(R (R Z7592 u98 98) u108 108),(R u79 Z551 79)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4772 u20 20),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2454,Z5450,Z2454,Z2454⟩,⟨(R u63 Z3126 63),Z6472,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3298 127),(R Z6846 u98 98),Z35⟩,⟨(R u15 Z735 15),(R Z4164 u42 42),(R Z7764 u98 98),(R u15 Z735 15)⟩,⟨Z1783,(R Z4936 u20 20),Z1783,Z1783⟩,⟨(R u100 Z2679 100),Z5738,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,(R (R Z7181 u82 82) u104 104),(R u65 Z232 65)⟩,⟨Z965,Z4458,Z965,Z965⟩,⟨Z2039,Z5090,Z2039,Z2039⟩,⟨(R u127 Z2852 127),Z5960,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3729,(R Z7282 u82 82),(R u1 Z408 1)⟩,⟨(R Z1260 u26 26),Z4684,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2304,(R Z5250 u20 20),Z2304,Z2304⟩,⟨(R u63 Z3025 63),(R Z6212 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z589,Z3974,(R (R Z7647 u98 98) u108 108),Z589⟩,⟨(R u90 Z1436 90),Z4808,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2511 49),Z5495,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3183,(R Z6539 u98 98),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3357,(R Z6972 u98 98),(R u1 Z90 1)⟩,⟨(R u79 Z755 79),(R Z4206 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z4996,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u49 Z2706 49),(R Z5820 u42 42),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3589,(R Z7224 u82 82),(R u86 Z281 86)⟩,⟨(R Z1045 u22 22),Z4500,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2121,Z5136,Z2121,Z2121⟩,⟨(R Z2907 u88 88),(R Z6034 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z459,Z3765,(R Z7338 u108 108),Z459⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z4720,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2348,(R Z5286 u20 20),Z2348,Z2348⟩,⟨Z3074,Z6244,Z3074,Z3074⟩⟩,⟨⟨Z618,Z4020,(R (R Z7689 u94 94) u98 98),Z618⟩,⟨Z1490,Z4851,Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z5604,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3215,(R Z6557 u98 98),Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z141,Z3418,(R Z7019 u104 104),Z141⟩,⟨(R u79 Z788 79),(R Z4244 u20 20),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,Z5034,Z1911,Z1911⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5838 u42 42),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3637,(R (R Z7242 u82 82) u94 94),(R u15 Z320 15)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4546,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5176 u42 42),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u113 Z2946 113),(R Z6128 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3829,(R Z7424 u98 98),(R u90 Z501 90)⟩,⟨Z1371,Z4746,Z1371,Z1371⟩,⟨(R u102 Z2388 102),(R Z5304 u20 20),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3096,Z6316,Z3096,Z3096⟩⟩,⟨⟨Z679,Z4062,(R (R Z7716 u94 94) u104 104),Z679⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4886 u42 42),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z5655,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3249 127),Z6628,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3270 63),(R Z6818 u94 94),(R u65 Z21 65)⟩,⟨(R Z718 u94 94),Z4118,(R (R Z7750 u98 98) u104 104),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4918,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z5726,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3496,(R Z7128 u98 98),(R u1 Z195 1)⟩,⟨Z934,Z4359,Z934,Z934⟩,⟨Z1990,(R Z5060 u20 20),Z1990,Z1990⟩,⟨(R u63 Z2814 63),Z5861,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z372 24),Z3697,(R (R Z7265 u82 82) u104 104),(R u24 Z372 24)⟩,⟨(R u24 Z1190 24),(R Z4661 u42 42),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2241,(R Z5220 u20 20),Z2241,Z2241⟩,⟨Z3003,(R (R Z6192 u82 82) u94 94),Z3003,Z3003⟩⟩,⟨⟨Z562,Z3876,(R Z7635 u94 94),Z562⟩,⟨(R u90 Z1424 90),(R Z4778 u20 20),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2476,(R Z5457 u42 42),Z2476,Z2476⟩,⟨(R u127 Z3151 127),Z6488,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3317,(R Z6894 u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z743 79),Z4172,(R Z7768 u98 98),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),Z4960,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2685 100),Z5743,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3555,(R Z7186 u82 82),(R u65 Z239 65)⟩,⟨Z1004,Z4468,Z1004,Z1004⟩,⟨(R (R Z2052 u36 36) u38 38),Z5096,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2862,Z5978,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z426 1),Z3735,(R (R Z7286 u82 82) u108 108),(R u1 Z426 1)⟩,⟨(R u90 Z1267 90),Z4696,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2318,(R Z5255 u20 20),Z2318,Z2318⟩,⟨(R u127 Z3045 127),(R (R Z6216 u82 82) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z594,(R Z3982 u20 20),(R Z7651 u98 98),Z594⟩,⟨Z1440,Z4812,Z1440,Z1440⟩,⟨(R u49 Z2518 49),Z5503,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3195,(R (R Z6543 u98 98) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3373,(R Z6983 u94 94),(R u1 Z103 1)⟩,⟨(R u15 Z760 15),(R Z4224 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,Z5001,Z1885,Z1885⟩,⟨(R u49 Z2719 49),Z5825,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3596,(R Z7230 u82 82),(R u102 Z288 102)⟩,⟨(R u86 Z1052 86),Z4510,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2131,Z5144,Z2131,Z2131⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6058 u94 94),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3794,(R (R Z7355 u98 98) u104 104),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z4728,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2364,(R Z5290 u20 20),Z2364,Z2364⟩,⟨Z3083,Z6260,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z645 79),Z4034,(R (R Z7693 u94 94) u98 98),(R u79 Z645 79)⟩,⟨(R Z1496 u94 94),Z4856,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2538 113),Z5629,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3226 u94 94),(R Z6562 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3437,(R Z7041 u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨(R u79 Z792 79),(R Z4248 u20 20),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,(R Z5040 u42 42),Z1923,Z1923⟩,⟨Z2781,(R Z5843 u42 42),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z335 79),Z3647,(R (R Z7246 u82 82) u94 94),(R u79 Z335 79)⟩,⟨Z1129,(R Z4622 u42 42),Z1129,Z1129⟩,⟨Z2193,Z5181,Z2193,Z2193⟩,⟨(R u113 Z2955 113),Z6136,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z507,Z3845,(R Z7435 u94 94),Z507⟩,⟨Z1388,Z4750,Z1388,Z1388⟩,⟨(R u102 Z2392 102),(R Z5309 u20 20),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3108,Z6416,Z3108,Z3108⟩⟩,⟨⟨Z689,Z4076,(R Z7727 u94 94),Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4890,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2593 u82 82) u98 98),Z5659,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u127 Z3253 127),Z6670,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3274 63),(R (R Z6829 u94 94) u98 98),(R u65 Z25 65)⟩,⟨(R Z723 u94 94),Z4130,(R (R Z7754 u98 98) u108 108),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4925 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,Z5730,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z206 1),Z3505,(R Z7134 u98 98),(R u1 Z206 1)⟩,⟨Z949,Z4366,Z949,Z949⟩,⟨Z2003,(R (R Z5066 u20 20) u42 42),Z2003,Z2003⟩,⟨(R u127 Z2834 127),Z5870,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z390,Z3706,(R (R Z7272 u82 82) u104 104),Z390⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),(R Z4668 u42 42),(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨Z2261,(R Z5239 u20 20),Z2261,Z2261⟩,⟨(R u90 Z3007 90),(R Z6198 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z569,Z3881,(R Z7639 u94 94),Z569⟩,⟨Z1428,(R Z4782 u20 20),Z1428,Z1428⟩,⟨Z2496,Z5461,Z2496,Z2496⟩,⟨(R u127 Z3162 127),(R Z6497 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R (R Z6907 u82 82) u98 98),(R u1 Z43 1)⟩,⟨(R u79 Z747 79),Z4180,(R (R Z7825 u104 104) u108 108),(R u79 Z747 79)⟩,⟨(R u100 Z1798 100),Z4965,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2690 100),Z5748,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R Z268 u22 22),Z3561,(R (R Z7195 u82 82) u104 104),(R Z268 u22 22)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4472,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2107 u42 42),Z5100,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2871,(R Z5990 u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R Z7290 u82 82),(R u65 Z440 65)⟩,⟨Z1274,Z4706,Z1274,Z1274⟩,⟨Z2327,(R (R Z5261 u20 20) u42 42),Z2327,Z2327⟩,⟨(R u127 Z3056 127),(R Z6223 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z605,Z3992,(R Z7670 u104 104),Z605⟩,⟨Z1453,Z4834,Z1453,Z1453⟩,⟨(R u113 Z2526 113),Z5507,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3199,(R Z6548 u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3380,(R Z6992 u98 98),(R u65 Z117 65)⟩,⟨(R u15 Z764 15),(R Z4232 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),Z5008,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),Z5829,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3615,(R Z7234 u82 82),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u86 Z1059 86),(R Z4528 u42 42),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2168,(R Z5165 u42 42),Z2168,Z2168⟩,⟨(R u49 Z2921 49),(R Z6064 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3800,(R Z7361 u98 98),(R u90 Z488 90)⟩,⟨Z1344,(R Z4734 u20 20),Z1344,Z1344⟩,⟨Z2378,(R (R Z5295 u20 20) u42 42),Z2378,Z2378⟩,⟨Z3088,(R Z6276 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z656 79),Z4042,(R Z7697 u94 94),(R u79 Z656 79)⟩,⟨Z1504,Z4877,Z1504,Z1504⟩,⟨(R u49 Z2543 49),(R Z5634 u42 42),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3233 63),(R Z6567 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z175,Z3456,(R (R Z7046 u82 82) u104 104),Z175⟩,⟨(R u49 (R u1 Z821 1) 49),Z4325,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1970 102),Z5045,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z5847 u42 42),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3665,(R (R (R Z7250 u82 82) u98 98) u104 104),(R u79 Z344 79)⟩,⟨(R u24 Z1136 24),Z4634,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2203,Z5189,Z2203,Z2203⟩,⟨Z2965,(R Z6150 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z518 15),Z3855,(R Z7450 u98 98),(R u15 Z518 15)⟩,⟨Z1393,Z4757,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5431,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3118 u108 108),(R Z6453 u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z693,(R Z4096 u42 42),(R Z7733 u98 98),Z693⟩,⟨(R u24 Z1621 24),Z4898,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u49 Z2597 49),Z5683,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3258 127),(R Z6720 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39162 ok39162)
