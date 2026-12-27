import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s34736 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260781) (lf 9003056034351061729318) (lf 90117)) (node (lf 3825524745) (lf 8855256889685120040976) (lf 3825524745) (lf 3825524745)) (node (lf 47834460741651) (lf 1080959575597350958) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104664461493) (lf 122605478772748) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5033517067) (lf 113262784528408) (lf 9003056044246666379320) (lf 5033517067)) (node (lf 16443154611) (lf 927837185984806936) (lf 16443154611) (lf 16443154611)) (node (lf 8191345281055680184474) (lf 98962489638964) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 134155384815676) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496389) (lf 981891933365026870) (lf 15944596496389) (lf 15944596496389)) (node (lf 1126004372998078618) (lf 1117005965339246616) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 1080966172667183162) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 882803392626704392) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 119859854442586) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489772093634) (lf 900805693018800156) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960495) (lf 9298276015816687157320) (lf 7449960495) (lf 7449960495)) (node (lf 3506491) (lf 127550597431308) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3375481) (lf 134153572876330) (lf 1089541)) (node (lf 11142328850567594819598) (lf 8855301925681393827856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995624981) (lf 1080959575597514798) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 1004403881905946644) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 864776894657355804) (lf 134154915053628) (lf 1171471)) (node (lf 135802102669479) (lf 98962489376792) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 8855274924974350483510) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754468946164) (lf 127558315704424) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 98966516703364) (lf 105558217089088) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564735) (lf 6641611578635998052380) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 9298059838636526469184) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 990899679288590344) (lf 3326221) (lf 3326221))) (node (node (lf 1319067) (lf 900799095143333904) (lf 1319067) (lf 1319067)) (node (lf 15638012101) (lf 981870486714220572) (lf 15638012101) (lf 15638012101)) (node (lf 1657386792662171752) (lf 1135026961187029068) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260743) (lf 9002839851673342902292) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 909834888814346290) (lf 11208302727)) (node (lf 32439284441139) (lf 8855364976076177129488) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441649815) (lf 837768492375031860) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554777) (lf 860288695038050342) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1187857) (lf 900827139535339566) (lf 118761350266962) (lf 1187857)) (node (lf 66524816023607) (lf 102260219002904) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 1080963973643862070) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105591) (lf 134154915668084) (lf 2105591) (lf 2105591))) (node (node (lf 31337759285257) (lf 1135017070347386952) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705568800) (lf 8043591149838238384156) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136904835915977) (lf 1080969471202066496) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522841) (lf 107762071797772) (lf 3522841) (lf 3522841))) (node (node (lf 2214830105) (lf 702640711807500304) (lf 2214830105) (lf 2214830105)) (node (lf 129207314768011) (lf 810743595539005486) (lf 129207314768011) (lf 129207314768011)) (node (lf 7718199347) (lf 1080981565829988436) (lf 7718199347) (lf 7718199347)) (node (lf 3227987) (lf 8560280123490093989908) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4899086345) (lf 1080943082922598416) (lf 1044936275599523896) (lf 4899086345)) (node (lf 1482805) (lf 864776894657298456) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 900818887963639860) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812229816) (lf 122608701292594) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3422773267) (lf 864790088998453300) (lf 1044956074325377116) (lf 3422773267)) (node (lf 136902151184567) (lf 109956263641112) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 864793388137316410) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 8117233999950018412552) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 1117005970372755534) (lf 14698127515) (lf 14698127515)) (node (lf 125357547602052) (lf 837755298235498524) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250187) (lf 981894675969966152) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 1044936275599491084) (lf 3309867) (lf 3309867))) (node (node (lf 417827) (lf 6715425569931664982032) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 837765194645454894) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867093) (lf 1117012562409160794) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342685) (lf 990883183661121574) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 107764488011818) (lf 77978150488493595035746308)) (node (lf 162734700691494) (lf 837748700628860944) (lf 162734700691494) (lf 162734700691494)) (node (lf 63227757748243) (lf 927837187193028654) (lf 63227757748243) (lf 63227757748243)) (node (lf 1117027414004498612) (lf 14965768204) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 15944059559947) (lf 13087014936) (lf 115461874925628) (lf 15944059559947)) (node (lf 16443154581) (lf 95663954444312) (lf 16443154581) (lf 16443154581)) (node (lf 1810525) (lf 981883681256456244) (lf 1810525) (lf 1810525)) (node (lf 70926889558077) (lf 111063829307466) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 46732801155093) (lf 878307492936286266) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311931) (lf 131948912214040) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 9298140900131284402234) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 828737102253850632) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489084564) (lf 131954482479200) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 927827290380402716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 1080977167783411788) (lf 16175194343) (lf 16175194343)) (node (lf 3309885) (lf 882796796362145812) (lf 3309885) (lf 3309885)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 134148204101674) (lf 10000343173)) (node (lf 131403384938639) (lf 900799095949033488) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531274456545771540) (lf 9298239972726016966702) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16577781975) (lf 122608701046804) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301739535) (lf 927848736091652124) (lf 1099005860212703292) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 837769590141796376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 7600923349557583544374) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468896988) (lf 134153573490804) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 3691192343) (lf 107215269298240) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 783712102170083356) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 981890277923455040) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 8560181037701221892104) (lf 3457297) (lf 3457297))) (node (node (lf 1826977) (lf 963849490866044944) (lf 1826977) (lf 1826977)) (node (lf 15638143177) (lf 1134992876326518812) (lf 15638143177) (lf 15638143177)) (node (lf 16175194345) (lf 1117024657037197388) (lf 16175194345) (lf 16175194345)) (node (lf 3457353) (lf 891820488291565588) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208417415) (lf 878300893047848976) (lf 1044942877635706930) (lf 11208417415)) (node (lf 92487031319405306755432466) (lf 1134986279256752144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571270) (lf 7379562419573154644020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283625) (lf 122608701194278) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1224996691971784716) (lf 963877534318641198) (lf 1098993770953605202) (lf 1224996691971784716)) (node (lf 4362543157) (lf 1116994970222805016) (lf 4362543157) (lf 4362543157)) (node (lf 778327) (lf 100062001266742) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 828737101985054728) (lf 2056439) (lf 2056439))) (node (node (lf 10330428896601853558792) (lf 119859854393420) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231119008) (lf 9297969746852769595420) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9150666052579048063176) (lf 981890278326222912) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359007) (lf 91263491948556) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 8855139796094808195088) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173196812426) (lf 8855247898978539700270) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 131948912312404) (lf 16443662515) (lf 16443662515)) (node (lf 3424597) (lf 1044926379994726438) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110510650499205) (lf 107212852920344) (lf 945863686236028984) (lf 110510650499205)) (node (lf 33538661834773) (lf 85767544340504) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 98961684267060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 107764488331320) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 963877534721294388) (lf 9003056064037875679324) (lf 12013707411)) (node (lf 136351858475188) (lf 1117002666804314136) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925349) (lf 9150449853951027707962) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 6789149491433807593480) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 13087014996) (lf 14698111115) (lf 14698111115)) (node (lf 56630687883271) (lf 9297996768450533867548) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129722662989) (lf 7896134315027861192776) (lf 62129722662989) (lf 62129722662989)) (node (lf 3506479) (lf 108864805060620) (lf 3506479) (lf 3506479))) (node (node (lf 15302295684) (lf 810727102864588816) (lf 15302295684) (lf 15302295684)) (node (lf 8781650092016033906830) (lf 864786791604420654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 1135039055815114848) (lf 68727329169461) (lf 68727329169461)) (node (lf 3440993) (lf 891820489499525158) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 14496006186) (lf 1597573)) (node (lf 10994736874783047434250) (lf 9297996761853464100880) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020455122562727954) (lf 981880382318870574) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147507) (lf 122609103093772) (lf 8121147507) (lf 8121147507))) (node (node (lf 42332338626565) (lf 136352529055768) (lf 13154222140) (lf 42332338626565)) (node (lf 93696104730989123407855654) (lf 819754091852234776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555816989) (lf 1135006070466150452) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 115461875032146) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 83418980840616371454885892) (lf 963877535123947578) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738221977629) (lf 1080983764853276696) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274567) (lf 9150666026733141884986) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 107761266819080) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 1135039060579942512) (lf 270359) (lf 270359)) (node (lf 180326886875144) (lf 85768350040092) (lf 180326886875144) (lf 180326886875144)) (node (lf 16040943791) (lf 119852807913548) (lf 16040943791) (lf 16040943791)) (node (lf 3408193) (lf 801722101559345172) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 8560118010396182773810) (lf 13221666949)) (node (lf 1974447) (lf 9298059812248247402512) (lf 1974447) (lf 1974447)) (node (lf 12618104422856248672326) (lf 819754093865517108) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528306077753) (lf 1004418175557320724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956871) (lf 107212853477404) (lf 108864805371974) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 100061195714584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718491165) (lf 9150449851752004452406) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056863) (lf 122609103372362) (lf 1056863) (lf 1056863))) (node (node (lf 5838921751) (lf 1080971125838446656) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 9150368772665060474908) (lf 1564847) (lf 1564847)) (node (lf 7584161893) (lf 1135012667535753280) (lf 7584161893) (lf 7584161893)) (node (lf 3227925) (lf 1044953869933412360) (lf 3227925) (lf 3227925))) (node (node (lf 1826971) (lf 1116971880478343184) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 9298140883638609985564) (lf 1663051) (lf 1663051)) (node (lf 17248952553) (lf 1080977167783460942) (lf 17248952553) (lf 17248952553)) (node (lf 3342667) (lf 990899680093896724) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 864770297789153296) (lf 8560235103986494619698) (lf 1122313)) (node (lf 102816485367955) (lf 1116971880478933008) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798001593970114710) (lf 7896071253637961613364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 13154902058) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187983) (lf 1116988373152940067) (lf 134154915709044) (lf 1187983)) (node (lf 8120639541) (lf 927847081589604376) (lf 8120639541) (lf 8120639541)) (node (lf 1827023) (lf 8855401025763917086774) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 990866690986311688) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 138551552344140) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 819740899725983772) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465800) (lf 1080969471202164800) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490079) (lf 13153681420) (lf 3490079) (lf 3490079))) (node (node (lf 6509830161) (lf 7379481334988652527632) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710733) (lf 7084369475098456277038) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 1135039055815114836) (lf 16846315699) (lf 16846315699)) (node (lf 3490135) (lf 801732000385220646) (lf 3490135) (lf 3490135)))) (node (node (node (lf 109960357789828) (lf 107214463729688) (lf 107764488437816) (lf 109960357789828)) (node (lf 64325524332597) (lf 1116978477548142616) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139083) (lf 1080962874132234292) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 122610043519032) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 1135014320561684532) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 117653516156952) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 927843783054819386) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 8117315064743311228936) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537051025421) (lf 136352529055828) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821735768159698950) (lf 864776895999770652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408012) (lf 1135017065582329928) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3309875) (lf 120959433146380) (lf 3309875) (lf 3309875))) (node (node (lf 127005875364007) (lf 8855247882485865283600) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174882961) (lf 8855301942174068244526) (lf 16174882961) (lf 16174882961)) (node (lf 112434676543674628493180980) (lf 1004403881100640264) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3539297) (lf 1044942876830400550) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 14497120298) (lf 1204363)) (node (lf 61026049810471) (lf 864770298930003984) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 1135002771931168814) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986798647) (lf 122610311200780) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887797105876965343236) (lf 810733699330375708) (lf 1044950569250865212) (lf 9887797105876965343236)) (node (lf 101717107957927) (lf 98961147199512) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 7084387493895012302902) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 120959433171036) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85771907383428) (lf 1116999922454822970) (lf 85771907383428) (lf 85771907383428)) (node (lf 11658630518499585720348) (lf 138546787385368) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16577798375) (lf 900825484228100160) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 74774038937608) (lf 3178765) (lf 3178765))) (node (node (lf 221199) (lf 810727101253746704) (lf 221199) (lf 221199)) (node (lf 13490512009) (lf 927827290783072284) (lf 13490512009) (lf 13490512009)) (node (lf 8855513644349823500462) (lf 138546787287116) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3522881) (lf 828743699323617300) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 118759201669170) (lf 4764803079)) (node (lf 1974417) (lf 1080943082922934288) (lf 1974417) (lf 1974417)) (node (lf 119311441748167) (lf 9297978767246163886132) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164280) (lf 1004423673115541524) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745222791) (lf 878300895061114926) (lf 990902981850005578) (lf 11745222791)) (node (lf 31339772813337) (lf 1135007169977434136) (lf 31339772813337) (lf 31339772813337)) (node (lf 16913244378) (lf 8855337975369133785142) (lf 16913244378) (lf 16913244378)) (node (lf 974959) (lf 127558315868264) (lf 974959) (lf 974959))) (node (node (lf 14429642887) (lf 1135014321366990912) (lf 14429642887) (lf 14429642887)) (node (lf 11806208975238779568160) (lf 7084360458003596869660) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584161865) (lf 9298086860234290741312) (lf 7584161865) (lf 7584161865)) (node (lf 3408153) (lf 990866692060708872) (lf 3408153) (lf 3408153))) (node (node (lf 1564815) (lf 6715317483540607893520) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 9150666010240467468316) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679251) (lf 1080977167783559246) (lf 7852679251) (lf 7852679251)) (node (lf 3457359) (lf 990910675210174484) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1140924421) (lf 107212048072720) (lf 107764488044600) (lf 1140924421)) (node (lf 1089973376620331187) (lf 783712100156669976) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16644776150) (lf 9150449850652492824628) (lf 16644776150) (lf 16644776150)) (node (lf 141303956054201) (lf 1004403883919212594) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1204243) (lf 878301994975412276) (lf 127556503044200) (lf 1204243)) (node (lf 66524816023577) (lf 105559559241752) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 9150666024534118629430) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 6789068426640514777096) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 113256140750883) (lf 6107389979) (lf 6107389979)) (node (lf 125357748953282) (lf 9297978754052024352796) (lf 125357748953282) (lf 125357748953282)) (node (lf 7315742763) (lf 9298239982621621616704) (lf 7315742763) (lf 7315742763)) (node (lf 3522857) (lf 101159096745996) (lf 3522857) (lf 3522857))) (node (node (lf 12953329809) (lf 783705506442493968) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 9297978763947629002798) (lf 1695823) (lf 1695823)) (node (lf 68727597867123) (lf 1135024762163822678) (lf 68727597867123) (lf 68727597867123)) (node (lf 3490139) (lf 828753598149492774) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1006739467) (lf 105557613084696) (lf 1098997068683182136) (lf 1006739467)) (node (lf 12416622771) (lf 837765192095219736) (lf 12416622771) (lf 12416622771)) (node (lf 120410684874907) (lf 927840485727911988) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 13154115644) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 107214598144054) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 136347495530520) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990851) (lf 1080966172667117626) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 118756382949384) (lf 17249018097) (lf 17249018097))) (node (node (lf 51131384569869) (lf 1080981571400237142) (lf 51131384569869) (lf 51131384569869)) (node (lf 118210990497927) (lf 8855301932278463594524) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211051) (lf 1117002666804510792) (lf 7584211051) (lf 7584211051)) (node (lf 3424567) (lf 1044946171204288524) (lf 3424567) (lf 3424567))) (node (node (lf 126456052433063) (lf 7084369458605781860368) (lf 126456052433063) (lf 126456052433063)) (node (lf 16107815056) (lf 900815589428756526) (lf 16107815056) (lf 16107815056)) (node (lf 139104664576181) (lf 122608700948488) (lf 139104664576181) (lf 139104664576181)) (node (lf 3309923) (lf 1044953871946678310) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155659) (lf 3309933) (lf 107764085309482) (lf 155659)) (node (lf 7046897703) (lf 9150404794865009737744) (lf 7046897703) (lf 7046897703)) (node (lf 63228026200147) (lf 1116988373153185838) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135043461982863588) (lf 105014500835340) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624270987) (lf 13086916632) (lf 1098979471933669432) (lf 13624270987)) (node (lf 134702322573461) (lf 95663149137944) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675162) (lf 1080962874132299828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 108864806051910) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004497941) (lf 107214598307894) (lf 29139004497941) (lf 29139004497941)) (node (lf 137451705688218) (lf 117653516222488) (lf 137451705688218) (lf 137451705688218)) (node (lf 16443580645) (lf 1116994970223018042) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 972875385174114312) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682645) (lf 1080983770423492698) (lf 121506840682645) (lf 121506840682645)) (node (lf 7896134315035445444742) (lf 900805693824106524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 113255335444556) (lf 7449927727) (lf 7449927727)) (node (lf 3178813) (lf 134148204101644) (lf 3178813) (lf 3178813)))) (node (node (node (lf 872488965) (lf 3424633) (lf 1044950569250865194) (lf 872488965)) (node (lf 11745419407) (lf 9150449830861283524624) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158293) (lf 1116988373153349678) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 122605479100436) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973579) (lf 878307490923020316) (lf 1044956066809086012) (lf 1140973579)) (node (lf 100617327796375) (lf 1080962874132037656) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 9297996782744185028662) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 13154902124) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237015) (lf 107215269232704) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 6715398554930970476572) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 927847081589702720) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 1044942874817134600) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 79169937670160) (lf 1319063) (lf 1319063)) (node (lf 13490495625) (lf 85768350105628) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200723052) (lf 131948912312396) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293511) (lf 107762072125460) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 107212047581200) (lf 945863685833375794) (lf 13355786375)) (node (lf 92484965266054652776169490) (lf 963849490866536464) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804250415255) (lf 837768493180338228) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775554745) (lf 105014501015590) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9346855575561) (lf 107214061273134) (lf 990907379896516690) (lf 9346855575561)) (node (lf 3825655833) (lf 981886979388424216) (lf 3825655833) (lf 3825655833)) (node (lf 16913244316) (lf 1116992771199696950) (lf 16913244316) (lf 16913244316)) (node (lf 2105583) (lf 134155385634932) (lf 2105583) (lf 2105583))) (node (node (lf 84626873552489231146975240) (lf 113262784528460) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953526433) (lf 810733701276532764) (lf 12953526433) (lf 12953526433)) (node (lf 136905372803301) (lf 1116998268757901376) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 118757188075532) (lf 3391773) (lf 3391773))) (node (node (lf 2214830097) (lf 702640712344371216) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 7600869301964008489006) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 119853210615892) (lf 16577896691) (lf 16577896691)) (node (lf 3277139) (lf 990873289130475540) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4899151881) (lf 1080943082922860560) (lf 101162318004280) (lf 4899151881)) (node (lf 33538930286643) (lf 900805692213133336) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626072694859) (lf 8855337974269622157364) (lf 67626072694859) (lf 67626072694859)) (node (lf 9187586568371679461560) (lf 118760075051058) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5570453523) (lf 878307492533633076) (lf 1098999269853921372) (lf 5570453523)) (node (lf 136902151184565) (lf 109956800512024) (lf 136902151184565) (lf 136902151184565)) (node (lf 942115) (lf 864793388674187322) (lf 942115) (lf 942115)) (node (lf 8658067553) (lf 8559955857719852957704) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 1135020368882270286) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 837755299040804892) (lf 1630279) (lf 1630279)) (node (lf 137454927306954) (lf 109957605851208) (lf 137454927306954) (lf 137454927306954)) (node (lf 3326251) (lf 13153828876) (lf 3326251) (lf 3326251))) (node (node (lf 1482885) (lf 6862999522521609830416) (lf 1482885) (lf 1482885)) (node (lf 13893197967) (lf 7379562416274619760686) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867061) (lf 1135026961187078234) (lf 68727597867061) (lf 68727597867061)) (node (lf 3318163) (lf 1044926379994873894) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 909828284765110314) (lf 1106053)) (node (lf 1333122668064718856) (lf 837748701165731856) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 63228026183699) (lf 8855364992568851546158) (lf 63228026183699) (lf 63228026183699)) (node (lf 1135041812513980596) (lf 13154902028) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 42332338626571) (lf 131948911812632) (lf 14497120316) (lf 42332338626571)) (node (lf 1098979476296319124) (lf 1080959575597105176) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555817045) (lf 9150566944242804670516) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 111063828521034) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46732801187861) (lf 107214866579514) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064504349) (lf 136347495596056) (lf 33539064504349) (lf 33539064504349)) (node (lf 2007269) (lf 1080966172667281466) (lf 2007269) (lf 2007269)) (node (lf 3285391) (lf 882806691161636872) (lf 3285391) (lf 3285391))) (node (node (lf 120957017759898) (lf 136352529055840) (lf 120957017759898) (lf 120957017759898)) (node (lf 1646665) (lf 85767544733724) (lf 1646665) (lf 1646665)) (node (lf 16175194319) (lf 1117005965339246668) (lf 16175194319) (lf 16175194319)) (node (lf 3326269) (lf 972868788909555732) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1122437) (lf 3187075) (lf 828760191998033970) (lf 1122437)) (node (lf 1071961176664227982) (lf 900799096754339856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509879316) (lf 9298276001523035996206) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781943) (lf 1004411578487455764) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239499) (lf 107212853379100) (lf 909835989533933638) (lf 3154239499)) (node (lf 9076653869361651925158) (lf 864791188308672536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556749) (lf 864791189650931766) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056891) (lf 134153572876383) (lf 1056891) (lf 1056891))) (node (node (lf 5838675991) (lf 963877535526600768) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 783712102706954268) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 105559559340096) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 972888579313844232) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 981863889643962384) (lf 1269911) (lf 1269911)) (node (lf 14564270217) (lf 8043744272225569259548) (lf 14564270217) (lf 14564270217)) (node (lf 16175194345) (lf 1135039055815114828) (lf 16175194345) (lf 16175194345)) (node (lf 3162443) (lf 909834886801080340) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 878301992559493136) (lf 107764085784626) (lf 13355901063)) (node (lf 102816619602099) (lf 963849491537641488) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191327264458147414166) (lf 864790089602433076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283609) (lf 122610043371558) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1224996691971784712) (lf 981891932828155950) (lf 120960776175708) (lf 1224996691971784712)) (node (lf 35737953542169) (lf 1135009369000722456) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 1080963973643927606) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 74770817318920) (lf 2056431) (lf 2056431))) (node (node (lf 10330428900450345598984) (lf 13087014988) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 581699) (lf 6863008536317934354460) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 8855419045659984740416) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408159) (lf 107763279904780) (lf 3408159) (lf 3408159))) (node (node (lf 4362346521) (lf 9297861653864642740240) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 9150395804158429397038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 136347495694420) (lf 16577880275) (lf 16577880275)) (node (lf 3359063) (lf 6789203551122010554406) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79174032212100) (lf 95660598911000) (lf 118760410644536) (lf 79174032212100)) (node (lf 64325524299827) (lf 963856087935844376) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439179) (lf 963869282075770932) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 122608701341752) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 981891933230809140) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 1135017065582231576) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990885) (lf 9298023806540972556346) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 747672308961034248) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 131948912214051) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 7379562406379015110684) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930637) (lf 109957605916744) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162419) (lf 111063828348940) (lf 3162419) (lf 3162419))) (node (node (lf 1368103) (lf 7600869285471334072336) (lf 1368103) (lf 1368103)) (node (lf 16174932169) (lf 7896071250339426730030) (lf 16174932169) (lf 16174932169)) (node (lf 112434676557187077582389300) (lf 1135043453861691488) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3473761) (lf 909834888009039910) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 108864805060650) (lf 1138823)) (node (lf 10994736881380117200906) (lf 7379562399781945344016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361377491) (lf 95663954755630) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147495) (lf 14497079308) (lf 8121147495) (lf 8121147495))) (node (node (lf 42333143965709) (lf 138551552344088) (lf 134153572876348) (lf 42333143965709)) (node (lf 93696104730989123407855638) (lf 837768490630152216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294605) (lf 9150666023434607001652) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419804) (lf 122609640964178) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99516339626131) (lf 981891933633462330) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311925) (lf 1135026961187029016) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 9298239979323086733370) (lf 7047274535) (lf 7047274535)) (node (lf 3482023) (lf 118756383096840) (lf 3482023) (lf 3482023))) (node (node (lf 270351) (lf 1135043458626453624) (lf 270351) (lf 270351)) (node (lf 13490512069) (lf 1080949679992700956) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 6443139148) (lf 16040911055) (lf 16040911055)) (node (lf 3440961) (lf 882803393432010772) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1613957) (lf 3506557) (lf 828760195219259442) (lf 1613957)) (node (lf 16174669969) (lf 79170474967056) (lf 16174669969) (lf 16174669969)) (node (lf 12617996332616565440534) (lf 819754094670823476) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259515496) (lf 118760074805268) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892722831) (lf 1080971123422527516) (lf 1098987173883838534) (lf 13892722831)) (node (lf 1515577) (lf 100062001020952) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726983244) (lf 9298023804341949300790) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056831) (lf 122610043732050) (lf 1056831) (lf 1056831))) (node (node (lf 12282159251) (lf 1116998268757737507) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 9297942725255005323292) (lf 1581121) (lf 1581121)) (node (lf 8121032805) (lf 927847082797678656) (lf 8121032805) (lf 8121032805)) (node (lf 3293461) (lf 118756383490056) (lf 3293461) (lf 3293461))) (node (node (lf 1237135) (lf 1134986279256260624) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 1080949679992864796) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974505) (lf 1135020364117213262) (lf 1974505) (lf 1974505)) (node (lf 3391821) (lf 1044942875622440980) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13745036271623) (lf 878307490117713936) (lf 118759202062386) (lf 13745036271623)) (node (lf 133603213615283) (lf 1134986279256850448) (lf 133603213615283) (lf 133603213615283)) (node (lf 136903762043081) (lf 8043645206227906461748) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641107641) (lf 13154115626) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805715081) (lf 1116988373153112110) (lf 1044956072983199836) (lf 10805715081)) (node (lf 66524279119897) (lf 105558753935384) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585337444088922204) (lf 1080963973644025910) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2023647) (lf 1044909887320064008) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 113262784577614) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 819740900531290140) (lf 1630403) (lf 1630403)) (node (lf 1117024664621449416) (lf 1116998268757999680) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522847) (lf 107764085309452) (lf 3522847) (lf 3522847))) (node (node (lf 6510092321) (lf 783705505100316688) (lf 6510092321) (lf 6510092321)) (node (lf 59929625468941) (lf 819750794793762862) (lf 59929625468941) (lf 59929625468941)) (node (lf 16309182643) (lf 1135043453861691476) (lf 16309182643) (lf 16309182643)) (node (lf 3359067) (lf 828753594928267302) (lf 3359067) (lf 3359067)))) (node (node (node (lf 109960827576454) (lf 107214597963800) (lf 1098986073566904376) (lf 109960827576454)) (node (lf 64325255864341) (lf 1134992876326060056) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733373595) (lf 1116991671688069172) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 1004423675531460664) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 878304194132918326) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232299) (lf 119852807847960) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892547) (lf 102260219150394) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 747672312182259720) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 138551552344148) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393167559) (lf 7896071240443822080028) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788191944845590604) (lf 8043744296414825070664) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3326259) (lf 127556503011340) (lf 3326259) (lf 3326259))) (node (node (lf 127005338427527) (lf 9150395787665754980368) (lf 127005338427527) (lf 127005338427527)) (node (lf 16107815112) (lf 9150449847353957941294) (lf 16107815112) (lf 16107815112)) (node (lf 112434676557187076642734132) (lf 122604673794056) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3162467) (lf 107763280478246) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597579) (lf 3309941) (lf 120959433146410) (lf 1597579)) (node (lf 11142112669538808283150) (lf 7896071233846752313360) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970752647314) (lf 8855401021365870575662) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 14966161420) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797112474236461066) (lf 878300893853155356) (lf 120960775323708) (lf 9887797112474236461066)) (node (lf 101717107957911) (lf 98961684070424) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398229021) (lf 837769591349788726) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245789) (lf 122610312052828) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 98966516703378) (lf 1135014320964337722) (lf 98966516703378) (lf 98966516703378)) (node (lf 11658900736126696767540) (lf 1117024657037197336) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15638257863) (lf 900825485033406528) (lf 15638257863) (lf 15638257863)) (node (lf 3195149) (lf 909834885995773960) (lf 3195149) (lf 3195149))) (node (node (lf 188431) (lf 819734300642705424) (lf 188431) (lf 188431)) (node (lf 128107668906183) (lf 927827291588378652) (lf 128107668906183) (lf 128107668906183)) (node (lf 1974385) (lf 981902372551442508) (lf 1974385) (lf 1974385)) (node (lf 3547567) (lf 882806691966943252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 1044932977064640562) (lf 4765048839)) (node (lf 16174817425) (lf 1116971880478769168) (lf 16174817425) (lf 16174817425)) (node (lf 135804250415315) (lf 7084387492795500675124) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259417144) (lf 1099000914557960212) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892706439) (lf 878301994572759086) (lf 1044946177378549834) (lf 13892706439)) (node (lf 66524279136309) (lf 864793387331960856) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832844956) (lf 100061195894838) (lf 14832844956) (lf 14832844956)) (node (lf 909407) (lf 14497079404) (lf 909407) (lf 909407))) (node (node (lf 14429905047) (lf 109964249792584) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 7379508363183486566428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121032777) (lf 963875879145603136) (lf 8121032777) (lf 8121032777)) (node (lf 3424537) (lf 1044909887589253128) (lf 3424537) (lf 3424537))) (node (node (lf 1826959) (lf 6862891436130552741904) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 9298239962830412316700) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 1117005965339394126) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 1044953870738718740) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1677795333) (lf 963877532305375248) (lf 909828284765143096) (lf 1677795333)) (node (lf 1089971177462849682) (lf 810733698323546136) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 136354006221000) (lf 9298023803242437673012) (lf 136354006221000) (lf 136354006221000)) (node (lf 136904835801273) (lf 122607492366386) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3422724115) (lf 837768491234181172) (lf 1099005865581510760) (lf 3422724115)) (node (lf 8120639513) (lf 1080969471201902616) (lf 8120639513) (lf 8120639513)) (node (lf 1585337444088922144) (lf 9298239977124063477814) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445859000902036996286) (lf 666607515668217864) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 113256140750915) (lf 10537361555) (lf 10537361555)) (node (lf 109964384813188) (lf 7084387479601361141788) (lf 109964384813188) (lf 109964384813188)) (node (lf 7449960491) (lf 9298276011418640646208) (lf 7449960491) (lf 7449960491)) (node (lf 3162411) (lf 107764488011788) (lf 3162411) (lf 3162411))) (node (node (lf 105563922071696) (lf 8855220860888101011472) (lf 105563922071696) (lf 105563922071696)) (node (lf 12322920488879339945998) (lf 7084387489496965791790) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528306159701) (lf 9150666042126304673878) (lf 66528306159701) (lf 66528306159701)) (node (lf 3178845) (lf 9002839861568947552294) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1812045835) (lf 107215269134360) (lf 990893080339775544) (lf 1812045835)) (node (lf 101716973740181) (lf 864786790262095896) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855771) (lf 8855364995867386429492) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 14966882364) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944596496403) (lf 927848737836482614) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109979) (lf 138546787221528) (lf 138001260109979) (lf 138001260109979)) (node (lf 1089999768121016514) (lf 1116994970222952506) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249018049) (lf 1044909887320309768) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127537679366701088780) (lf 1117010368419266646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023109831) (lf 9150449837458353291292) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 1135017065582428232) (lf 7584211047) (lf 7584211047)) (node (lf 3506487) (lf 120960775323660) (lf 3506487) (lf 3506487))) (node (node (lf 126455515504774) (lf 819734302119346192) (lf 126455515504774) (lf 126455515504774)) (node (lf 16107765904) (lf 9150485876150976970798) (lf 16107765904) (lf 16107765904)) (node (lf 139104933028069) (lf 118756383383560) (lf 139104933028069) (lf 139104933028069)) (node (lf 3342691) (lf 118758396756006) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 548875) (lf 3342701) (lf 1044932977064558634) (lf 548875)) (node (lf 7046750217) (lf 9297978747454954586128) (lf 7046750217) (lf 7046750217)) (node (lf 50033483997203) (lf 1135002771931103278) (lf 50033483997203) (lf 50033483997203)) (node (lf 9298276040563618513076) (lf 14965620748) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624369291) (lf 117660831105048) (lf 108864805060668) (lf 13624369291)) (node (lf 12416622741) (lf 963865983540641816) (lf 12416622741) (lf 12416622741)) (node (lf 9224371956933029609626) (lf 1116991671688134708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 108864805265478) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46731190542357) (lf 1080971125167358006) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738222026805) (lf 119852807913496) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638241477) (lf 1135009369000935482) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 801715507710803976) (lf 3195139) (lf 3195139))) (node (node (lf 87971467575444) (lf 1117012567442522202) (lf 87971467575444) (lf 87971467575444)) (node (lf 8486430125394151096454) (lf 8855337961075482624028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 981897974504865868) (lf 7449731119) (lf 7449731119)) (node (lf 3244349) (lf 6567788569145960087572) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 14496399402) (lf 1409359877)) (node (lf 16040452263) (lf 9298023783451228373008) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045589) (lf 1135002771931267118) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 107764958527508) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973575) (lf 900827138327379996) (lf 1098999263142838332) (lf 1140973575)) (node (lf 135801968418983) (lf 1116991671687872536) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057741) (lf 7379562420672666271798) (lf 68725987057741) (lf 68725987057741)) (node (lf 140754468946140) (lf 13154222175) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1677910035) (lf 927848738507571264) (lf 1677910035) (lf 1677910035)) (node (lf 516155) (lf 6862972507520915324956) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 105558754033728) (lf 16577781927) (lf 16577781927)) (node (lf 3408145) (lf 107761267212296) (lf 3408145) (lf 3408145))) (node (node (lf 1319055) (lf 927820693310210064) (lf 1319055) (lf 1319055)) (node (lf 128107668906181) (lf 1080949679992766492) (lf 128107668906181) (lf 128107668906181)) (node (lf 1657395039200723048) (lf 136347495694412) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342663) (lf 118757188403220) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 878287698908119056) (lf 118760410595378) (lf 11208351879)) (node (lf 92487031319406406334308386) (lf 79171280338960) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 118211661586583) (lf 8855274923874838855732) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 107764958674982) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10035172900632860393480) (lf 927848737299611694) (lf 1044950575425060946) (lf 10035172900632860393480)) (node (lf 8120639543) (lf 102261024309272) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 1135007169977614390) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 666607512983797768) (lf 2105567) (lf 2105567))) (node (node (lf 10330320810210796666888) (lf 13086916684) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 17248559289) (lf 8855247889082935050268) (lf 17248559289) (lf 17248559289)) (node (lf 136904835899593) (lf 1135012667535818816) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490077) (lf 801731996492808204) (lf 3490077) (lf 3490077))) (node (node (lf 4362346525) (lf 7895909104260166680592) (lf 4362346525) (lf 4362346525)) (node (lf 981897982089117834) (lf 810743596075876398) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846332147) (lf 1080983764853276756) (lf 16846332147) (lf 16846332147)) (node (lf 3342675) (lf 1044916484659019796) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79791760533807327459983364) (lf 1080971122617221136) (lf 1098979471933276216) (lf 79791760533807327459983364)) (node (lf 31339638579221) (lf 85767007469592) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033349713947) (lf 9150485879449511854132) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302006923448) (lf 122607895019576) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10134659219) (lf 900827139937992756) (lf 127557845221480) (lf 10134659219)) (node (lf 105565532897460) (lf 109957605818392) (lf 105565532897460) (lf 105565532897460)) (node (lf 106994141370981130044981282) (lf 864793389479493690) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 9002677715489687502856) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111123) (lf 117660831105108) (lf 14698111123) (lf 14698111123)) (node (lf 47834058006599) (lf 8855274910680699322396) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930667) (lf 1080973869248512072) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359023) (lf 14496006156) (lf 3359023) (lf 3359023))) (node (node (lf 1876149) (lf 7084360451406527102992) (lf 1876149) (lf 1876149)) (node (lf 16040714439) (lf 864786791067549742) (lf 16040714439) (lf 16040714439)) (node (lf 66528306045013) (lf 9150666044325327929434) (lf 66528306045013) (lf 66528306045013)) (node (lf 3375457) (lf 91266713354278) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1044936275599491114) (lf 1138821)) (node (lf 162734700691464) (lf 837748701971038224) (lf 162734700691464) (lf 162734700691464)) (node (lf 102158438020456222141603906) (lf 9150512897748741242926) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982748852) (lf 13154115596) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 42333143932939) (lf 131948912074776) (lf 120959433146428) (lf 42333143932939)) (node (lf 1499191) (lf 1116988373152940056) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 1080962874132398132) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366077) (lf 122609104093258) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 83417800140907063963435012) (lf 927848738104918074) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860085) (lf 138546787287064) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876165) (lf 1116994970223116346) (lf 1876165) (lf 1876165)) (node (lf 3293443) (lf 972878683709046792) (lf 3293443) (lf 3293443))) (node (node (lf 120956816408724) (lf 138551552344160) (lf 120956816408724) (lf 120956816408724)) (node (lf 57729259986953) (lf 963856087936237596) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 1135020364117164108) (lf 16175194287) (lf 16175194287)) (node (lf 3350935) (lf 107762071978004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 882806693980209202) (lf 13221568645)) (node (lf 1581231) (lf 8855337954478412857360) (lf 1581231) (lf 1581231)) (node (lf 1531287651155091476) (lf 7084369478396991160372) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 16577650871) (lf 1004413777510744084) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 963877533110681628) (lf 118760544960582) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 900819985864507416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995575837) (lf 864791190456238134) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056887) (lf 134155385471092) (lf 1056887) (lf 1056887))) (node (node (lf 3691175955) (lf 981891934036115520) (lf 3691175955) (lf 3691175955)) (node (lf 1564859) (lf 783712103512260636) (lf 1564859) (lf 1564859)) (node (lf 7584161895) (lf 1080969471202000960) (lf 7584161895) (lf 7584161895)) (node (lf 3522833) (lf 972892977360420872) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 79171279847440) (lf 1269903) (lf 1269903)) (node (lf 15638012041) (lf 963856088607408156) (lf 15638012041) (lf 15638012041)) (node (lf 1974511) (lf 1135043453861691468) (lf 1974511) (lf 1974511)) (node (lf 3260747) (lf 945863683820109844) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13356032135) (lf 878304191582781456) (lf 1098986073164251186) (lf 13356032135)) (node (lf 100617462112403) (lf 8855401004873196158992) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061571222) (lf 7600923348458071916596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283577) (lf 105014501408806) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1224996691971768328) (lf 107214061436974) (lf 127557845942376) (lf 1224996691971768328)) (node (lf 66524816023605) (lf 900825483422728216) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 1116992771199762486) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 107761266425864) (lf 2056415) (lf 2056415))) (node (node (lf 10330428900450345582600) (lf 131954482479180) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 614467) (lf 7084369465202851627036) (lf 614467) (lf 614467)) (node (lf 1080992019110461640) (lf 9150566950839874437184) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440927) (lf 118758396182540) (lf 3440927) (lf 3440927))) (node (node (lf 6509830169) (lf 6641611572038928285712) (lf 6509830169) (lf 6509830169)) (node (lf 59929625469003) (lf 9297969756748374245422) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880243) (lf 138546787385428) (lf 16577880243) (lf 16577880243)) (node (lf 3408215) (lf 801731997163995174) (lf 3408215) (lf 3408215)))) (node (node (node (lf 900799099506311300) (lf 95662008287256) (lf 990899682509815864) (lf 900799099506311300)) (node (lf 64324987412501) (lf 85768349646872) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139091) (lf 981883680853688372) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 118760075100216) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 107214464090164) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261812) (lf 113254932774936) (lf 136352328261812) (lf 136352328261812)) (node (lf 1876163) (lf 900822185156345914) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 882796795556839432) (lf 8657969249) (lf 8657969249))) (node (node (lf 8043618171440365453450) (lf 131948912214083) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 864776895462899740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314408036) (lf 1080973869248577608) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227955) (lf 115461874925580) (lf 3227955) (lf 3227955))) (node (node (lf 3691372583) (lf 810727103401459728) (lf 3691372583) (lf 3691372583)) (node (lf 13893181585) (lf 8043645202929371578414) (lf 13893181585) (lf 13893181585)) (node (lf 112434676557187077582258228) (lf 9298276037806919712880) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3490145) (lf 945863685028069414) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 111063828348970) (lf 1204359)) (node (lf 1433647) (lf 864770298393133072) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 1080959575597416494) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 14496292876) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887580933094851559428) (lf 783712101566103580) (lf 945866977925742652) (lf 9887580933094851559428)) (node (lf 93696104730989123407757334) (lf 864790088797028376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 9298239976024551850036) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 14497120351) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99516339626117) (lf 107214866743354) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723839311901) (lf 131948912312344) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 9298276008120105762874) (lf 6912794663) (lf 6912794663)) (node (lf 3383707) (lf 990866690986704904) (lf 3383707) (lf 3383707))) (node (node (lf 778273) (lf 702640708586242064) (lf 778273) (lf 778273)) (node (lf 14564270279) (lf 1116978477548535836) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 131948912214092) (lf 16040911023) (lf 16040911023)) (node (lf 3473729) (lf 972875385979420692) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3539325) (lf 9002839868166017318962) (lf 1105927)) (node (lf 1581201) (lf 963849490866470928) (lf 1581201) (lf 1581201)) (node (lf 12618104422856248672278) (lf 8855256909476329340980) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113643749955258445950943288) (lf 118757188689940) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745222795) (lf 1116999920441557020) (lf 945866985576218698) (lf 11745222795)) (node (lf 35737953558581) (lf 1080963973643681816) (lf 35737953558581) (lf 35737953558581)) (node (lf 105181121531399715726917660) (lf 900819986133090358) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1007735) (lf 122610312216668) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 1116998268757762112) (lf 14429642899) (lf 14429642899)) (node (lf 35738222010401) (lf 6715425576528734748700) (lf 35738222010401) (lf 35738222010401)) (node (lf 66528037642313) (lf 8855365002464456196160) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 1098997065461956616) (lf 3326229) (lf 3326229))) (node (node (lf 1564823) (lf 6420169578360718196752) (lf 1564823) (lf 1564823)) (node (lf 50033081278475) (lf 1116978477548699676) (lf 50033081278475) (lf 50033081278475)) (node (lf 2105585) (lf 963883576398102606) (lf 2105585) (lf 2105585)) (node (lf 3359055) (lf 107762072518676) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1140924423) (lf 900827137522073616) (lf 1098997068280528946) (lf 1140924423)) (node (lf 102816619585683) (lf 9150666003643397701648) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354006221000) (lf 864790090944610356) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956185305) (lf 14966882346) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187977) (lf 1116999921649516590) (lf 120959433277532) (lf 1187977)) (node (lf 4362543129) (lf 963875879145439256) (lf 4362543129) (lf 4362543129)) (node (lf 1585320401457348640) (lf 1116992771199860790) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2023615) (lf 74774038544392) (lf 2023615) (lf 2023615))) (node (node (lf 3959644179) (lf 963883583041880142) (lf 3959644179) (lf 3959644179)) (node (lf 1663171) (lf 8855256896282189807644) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1135012667535917120) (lf 1925227) (lf 1925227)) (node (lf 3375401) (lf 945853783786012684) (lf 3375401) (lf 3375401))) (node (node (lf 10805813393) (lf 7600842263873569800208) (lf 10805813393) (lf 10805813393)) (node (lf 1495254456089550922) (lf 819750795330633774) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 9224480056519836713138) (lf 981902372954128470) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3391835) (lf 882806693174902822) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109960827576452) (lf 107214866432024) (lf 945857084065988664) (lf 109960827576452)) (node (lf 64325524299797) (lf 810743593928343576) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139035) (lf 1135006070465986612) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 1099000916973879352) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 878307492667850806) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 6443073560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 963872580610654266) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 9002758780282980319240) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 981902379597906006) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486189767) (lf 8043645193033766928412) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314358860) (lf 963880277863219272) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3424565) (lf 13154222092) (lf 3424565) (lf 3424565))) (node (node (lf 127005875298439) (lf 9297969740255699828752) (lf 127005875298439) (lf 127005875298439)) (node (lf 13826064528) (lf 9298023799943902789678) (lf 13826064528) (lf 13826064528)) (node (lf 139104933028083) (lf 107764958429192) (lf 139104933028083) (lf 139104933028083)) (node (lf 3195235) (lf 1098986072358944806) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597587) (lf 3342709) (lf 127556503011370) (lf 1597587)) (node (lf 11142328850567594852390) (lf 8043645186436697161744) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 9150548926545760272430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 860278798225293332) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887797112474035109892) (lf 878301993364799516) (lf 127557845188668) (lf 9887797112474035109892)) (node (lf 135802102669491) (lf 963869282075574296) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 7600896327959819272246) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 127556503724136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 98966046916740) (lf 900827140743299136) (lf 98966046916740) (lf 98966046916740)) (node (lf 11658900734477227950108) (lf 1135039055815114776) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15638257831) (lf 8855337980866691924032) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 945863683014803464) (lf 3244301) (lf 3244301))) (node (node (lf 778255) (lf 837748699420622864) (lf 778255) (lf 778255)) (node (lf 128106595147913) (lf 9298086840443081441308) (lf 128106595147913) (lf 128106595147913)) (node (lf 70926084186217) (lf 117654187327564) (lf 70926084186217) (lf 70926084186217)) (node (lf 3162439) (lf 972878684514353172) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 1098976173398392882) (lf 9597689991)) (node (lf 131954281660560) (lf 1134986279256686608) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748119) (lf 7379535397975390371892) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710125199416) (lf 105014500868134) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13892968591) (lf 878304193596047406) (lf 111063828627530) (lf 13892968591)) (node (lf 4362543159) (lf 900822184887795736) (lf 4362543159) (lf 4362543159)) (node (lf 138553297944732) (lf 963870381587398710) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138689183988937637950) (lf 14496399455) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 963870385950048390) (lf 1080973874818842696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96718788228421268288241696) (lf 810733699934355484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205487820872) (lf 981890277923520576) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473689) (lf 9003056017858387312648) (lf 3473689) (lf 3473689))) (node (node (lf 8191210140627507527822) (lf 7084252365015470014480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 9298275991627431346204) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896947) (lf 1135020364117311566) (lf 7986896947) (lf 7986896947)) (node (lf 3162451) (lf 118757188796436) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1677860873) (lf 981891930814890000) (lf 118759604322360) (lf 1677860873)) (node (lf 1089973376486105234) (lf 819740897712504856) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16644776136) (lf 900818886621462580) (lf 16644776136) (lf 16644776136)) (node (lf 9445854497302812360920) (lf 107764958773298) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5570207763) (lf 878304193998700596) (lf 134153572876396) (lf 5570207763)) (node (lf 106115288719541) (lf 1116998268757737496) (lf 106115288719541) (lf 106115288719541)) (node (lf 876645) (lf 9298276005921082507318) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 882786899952041992) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 113262784675918) (lf 10537361547) (lf 10537361547)) (node (lf 1026930679425286276) (lf 7379535384781250838556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181262891) (lf 109956800544840) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 118759604289548) (lf 3244331) (lf 3244331))) (node (node (lf 319523) (lf 9150368766067990708240) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 837765193303277614) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329415253) (lf 9298239994716249522262) (lf 68727329415253) (lf 68727329415253)) (node (lf 3244381) (lf 107763280085030) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2885787659) (lf 109964249595928) (lf 9003002001051137835064) (lf 2885787659)) (node (lf 134702591025331) (lf 900815587817930776) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407790235) (lf 9150512901047276126260) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 14497079356) (lf 16846315707) (lf 16846315707))) (node (node (lf 46730922074131) (lf 107214598209590) (lf 46730922074131) (lf 46730922074131)) (node (lf 104466155454618) (lf 113255335444504) (lf 104466155454618) (lf 104466155454618)) (node (lf 7315726437) (lf 1135009369000869946) (lf 7315726437) (lf 7315726437)) (node (lf 17248952513) (lf 74774038790152) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280084) (lf 1135024766928781398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 9298023790048298139676) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 9150666034429723279432) (lf 7584211023) (lf 7584211023)) (node (lf 3522871) (lf 14496399372) (lf 3522871) (lf 3522871))) (node (node (lf 126456052375686) (lf 819734302656217104) (lf 126456052375686) (lf 126456052375686)) (node (lf 1728595) (lf 95663149383726) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 122610043125768) (lf 139104933028021) (lf 139104933028021)) (node (lf 3178857) (lf 8560280133385698639910) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 286739) (lf 3285391) (lf 101159096746026) (lf 286739)) (node (lf 7046897673) (lf 7084387473004291375120) (lf 7046897673) (lf 7046897673)) (node (lf 50033618214931) (lf 927837186387722286) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863540) (lf 122607492284428) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 111061010333835) (lf 119859854393368) (lf 111063828348988) (lf 111061010333835)) (node (lf 16443187381) (lf 981880382318559256) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956382669815962) (lf 1135006070466052148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 122608835657798) (lf 2072701) (lf 2072701))) (node (node (lf 46730922074117) (lf 1135014320695902262) (lf 46730922074117) (lf 46730922074117)) (node (lf 35738222026781) (lf 6443139096) (lf 35738222026781) (lf 35738222026781)) (node (lf 1908965) (lf 981886979791339578) (lf 1908965) (lf 1908965)) (node (lf 3219847) (lf 9002812823478508863496) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084564) (lf 1135026965952036954) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466154191170060422) (lf 9298059818845317169180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 113256140750924) (lf 16175194347) (lf 16175194347)) (node (lf 3277117) (lf 747678906030800916) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 127550597431338) (lf 1409392645)) (node (lf 16040452239) (lf 900799095412162576) (lf 16040452239) (lf 16040452239)) (node (lf 1531287651155091538) (lf 9150666020136072118318) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16577880247) (lf 107762072412180) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154255887) (lf 107212853313564) (lf 127550597431356) (lf 3154255887)) (node (lf 135801968320663) (lf 1135006070465789976) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555702301) (lf 864791189114060854) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105000128732) (lf 14966882412) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1677910023) (lf 105558753935395) (lf 1677910023) (lf 1677910023)) (node (lf 516151) (lf 7084333436405832597532) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 963875879145537600) (lf 15503777959) (lf 15503777959)) (node (lf 3440913) (lf 1098986070345678856) (lf 3440913) (lf 3440913))) (node (node (lf 1564833) (lf 79170474541072) (lf 1564833) (lf 1564833)) (node (lf 119310502109321) (lf 1116978477548601372) (lf 119310502109321) (lf 119310502109321)) (node (lf 1657395039200706664) (lf 138546787385420) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3424585) (lf 1098959680723976212) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 990899682107162674) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 1080943082922999824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 9297996781644673400884) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775325369) (lf 107763280371750) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1224988445433233416) (lf 107214061338670) (lf 115461875138642) (lf 1224988445433233416)) (node (lf 66524279136281) (lf 1080966172666970136) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 9298086854736732602422) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 747672307484426248) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345598996) (lf 117660831105100) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17248559265) (lf 9150395794262824747036) (lf 17248559265) (lf 17248559265)) (node (lf 136905372803273) (lf 963875879816708160) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522845) (lf 828753594659684364) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 702640713149677584) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 810743596881182766) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662547) (lf 1135026961187029076) (lf 16443662547) (lf 16443662547)) (node (lf 3391829) (lf 828753594659717158) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110510650499207) (lf 1116999919636250640) (lf 909834889216999480) (lf 110510650499207)) (node (lf 64325255864371) (lf 927827290380009496) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 9298059832039456702516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854496202495295672) (lf 107764958822456) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10403094675) (lf 107214463991860) (lf 134154915053676) (lf 10403094675)) (node (lf 1116998273120780468) (lf 1080973869248479256) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892581) (lf 8855301948771138011194) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 747672307753074696) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 119859854393428) (lf 12550627467) (lf 12550627467)) (node (lf 47834057990151) (lf 9150422815860589019164) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930661) (lf 1135017065582264392) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440943) (lf 127550328635404) (lf 3440943) (lf 3440943))) (node (node (lf 1876101) (lf 7379508356586416799760) (lf 1876101) (lf 1876101)) (node (lf 13893165199) (lf 7600923345159537033262) (lf 13893165199) (lf 13893165199)) (node (lf 66528305913909) (lf 1117024657037197408) (lf 66528305913909) (lf 66528305913909)) (node (lf 3408225) (lf 1098969576328626214) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 13153828906) (lf 1204357)) (node (lf 10994736881380318601250) (lf 8855274904083629555728) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438002440724053245970) (lf 963865983540953134) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 14966882316) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559941) (lf 131954482479128) (lf 127556503011388) (lf 15944059559941)) (node (lf 31339772796967) (lf 1135002771930857496) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 1116991671688233012) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 115461875818578) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 83418980840614172431630340) (lf 107214866645050) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570860061) (lf 1080981565829988376) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 1135009369001033786) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 8560117987306438590472) (lf 3318163) (lf 3318163))) (node (node (lf 120957017759892) (lf 1117024662070427760) (lf 120957017759892) (lf 120957017759892)) (node (lf 1477237857281687560) (lf 981870486714155036) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943823) (lf 117653516222540) (lf 16040943823) (lf 16040943823)) (node (lf 3375425) (lf 6789203541226405904404) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1220741) (lf 3391869) (lf 972878686527619122) (lf 1220741)) (node (lf 1433745) (lf 9150485859658302554128) (lf 1433745) (lf 1433745)) (node (lf 1761367) (lf 819754093328646196) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 945837291984273428) (lf 2039929) (lf 2039929))) (node (node (lf 9731956875) (lf 981891931620196380) (lf 990900782826750022) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 100060658843672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 8855301946572114755638) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 122610043666506) (lf 1056879) (lf 1056879))) (node (node (lf 5838659603) (lf 107215269396544) (lf 5838659603) (lf 5838659603)) (node (lf 1564855) (lf 8855220867485170778140) (lf 1564855) (lf 1564855)) (node (lf 8121032807) (lf 1116998268757835840) (lf 8121032807) (lf 8121032807)) (node (lf 3178773) (lf 990910674404868104) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 1080943082922508304) (lf 1564827) (lf 1564827)) (node (lf 8560262138234951729288) (lf 981870487116922908) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17248952553) (lf 113256140800078) (lf 17248952553) (lf 17248952553)) (node (lf 3293515) (lf 118760410349588) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7305658333200028598407) (lf 864770297587589136) (lf 7748542335944778924082) (lf 7305658333200028598407)) (node (lf 133602945179827) (lf 1080943082923098128) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798002144061472918) (lf 864790090139303988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641238745) (lf 1098983323579875366) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9731956873) (lf 1080971124630487086) (lf 14497120364) (lf 9731956873)) (node (lf 3825639449) (lf 105558217064472) (lf 3825639449) (lf 3825639449)) (node (lf 1827031) (lf 1135007169977679926) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 118756382703624) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 136352529055820) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 819740899189112860) (lf 680003) (lf 680003)) (node (lf 1117020816129425608) (lf 9298140903429819285568) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473695) (lf 1044926379994693644) (lf 3473695) (lf 3473695))) (node (node (lf 4362346513) (lf 6715398548333900709904) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688525) (lf 6863008546213539004462) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 1117024657037197396) (lf 16846315731) (lf 16846315731)) (node (lf 3424599) (lf 882803394639970342) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900799099506311300) (lf 107214061027352) (lf 1044942878038360120) (lf 900799099506311300)) (node (lf 33538930286613) (lf 1080949679992307736) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439131) (lf 98962489573428) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 118759604609080) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161207443) (lf 1080971125033140276) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 5637767192) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 8855337977568157040698) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 972868788104249352) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 131954482479188) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 7600923335263932383260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429734148749317144652) (lf 1117002666804412488) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3277107) (lf 14497120268) (lf 3277107) (lf 3277107))) (node (node (lf 100617059360903) (lf 810727104206766096) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174932113) (lf 864786792409727022) (lf 16174932113) (lf 16174932113)) (node (lf 112434528969722038816768052) (lf 13154902111) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3514795) (lf 118760410497062) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 115461874925610) (lf 1597575)) (node (lf 25841409253391) (lf 7600923328666862616592) (lf 25841409253391) (lf 25841409253391)) (node (lf 981902380672499858) (lf 1116988373153251374) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 14967046156) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000833945388945089052676) (lf 878297595318222876) (lf 990907372917112892) (lf 81000833945388945089052676)) (node (lf 93696104730988573316399126) (lf 900818886352863256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398294557) (lf 9298276004821570879540) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 14967046340) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 810733704834072708) (lf 1080971125435793466) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570810909) (lf 136347495694360) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040927463) (lf 900825483691229248) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 1044909887320457224) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 783705503086870544) (lf 221207) (lf 221207)) (node (lf 15638012103) (lf 1134992876326453276) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 136347495596108) (lf 16040714415) (lf 16040714415)) (node (lf 3506497) (lf 8560090972305744085012) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 107764085391410) (lf 2617319431)) (node (lf 1974465) (lf 79171280273424) (lf 1974465) (lf 1974465)) (node (lf 12618104422856248573974) (lf 9150404814656219037748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 122610043224084) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 118760813396042) (lf 13892706443)) (node (lf 3825655861) (lf 1116992771199516696) (lf 3825655861) (lf 3825655861)) (node (lf 139103053766813) (lf 900819987475267638) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 127557845188703) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 1116999922857476160) (lf 12282159239) (lf 12282159239)) (node (lf 70922862567481) (lf 6862999529118679597084) (lf 70922862567481) (lf 70922862567481)) (node (lf 8121098345) (lf 9150512907644345892928) (lf 8121098345) (lf 8121098345)) (node (lf 3375385) (lf 8560280116893024223240) (lf 3375385) (lf 3375385))) (node (node (lf 1826967) (lf 6641530507245635469328) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 1134992876326617116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990771) (lf 981897974907617358) (lf 1990771) (lf 1990771)) (node (lf 3408207) (lf 1098986071150985236) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1677795335) (lf 107212048007184) (lf 1044932977333436466) (lf 1677795335)) (node (lf 837769598330101906) (lf 9298239956233342550032) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14564376776) (lf 8855301945472603127860) (lf 14564376776) (lf 14564376776)) (node (lf 141303956185273) (lf 14967046186) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319057) (lf 1135014320159031342) (lf 1098999268511744092) (lf 1319057)) (node (lf 8120705081) (lf 981890277923356696) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 1135007169977778230) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 6567707497755597504520) (lf 1958111) (lf 1958111))) (node (node (lf 6107127827) (lf 981897981551394894) (lf 6107127827) (lf 6107127827)) (node (lf 1728707) (lf 9150404801462079504412) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 9150666030031676768320) (lf 7315742795) (lf 7315742795)) (node (lf 3424553) (lf 118759201587212) (lf 3424553) (lf 3424553))) (node (node (lf 12953329821) (lf 783705505637187600) (lf 12953329821) (lf 12953329821)) (node (lf 1495254456089550860) (lf 819750796135940142) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 2007157) (lf 1080981565830070358) (lf 2007157) (lf 2007157)) (node (lf 3473755) (lf 972878685722312742) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 105557411520536) (lf 1044953873154637880) (lf 1138699)) (node (lf 11363716799950966136852) (lf 819750793317302296) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 138003407855819) (lf 927840484922605620) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 13154902076) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 900827140072210486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 131948912148504) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 102261024456762) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 107761266671624) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569877) (lf 117660831187030) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023060679) (lf 864776896805077020) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 1080973869248675912) (lf 1957999) (lf 1957999)) (node (lf 3359031) (lf 134153572876300) (lf 3359031) (lf 3359031))) (node (node (lf 100067236438150) (lf 6863008529720864587792) (lf 100067236438150) (lf 100067236438150)) (node (lf 131955221397648) (lf 900815588623450158) (lf 131955221397648) (lf 131955221397648)) (node (lf 136905641320629) (lf 107761267105800) (lf 136905641320629) (lf 136905641320629)) (node (lf 3260771) (lf 990910676418134054) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 873778601320824964) (lf 3252619) (lf 13154222122) (lf 873778601320824964)) (node (lf 11142328850567594852366) (lf 864770299735310352) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045651) (lf 9150566940944269787182) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 1004400583371014164) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797112474236461060) (lf 878304192388087836) (lf 14496399420) (lf 9887797112474236461060)) (node (lf 101717107859607) (lf 981883680853491736) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767885) (lf 837769592691966006) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153060609606975708) (lf 127556503011423) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 810733704834072708) (lf 105558217064483) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11658900736126696718364) (lf 1135043453861691416) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16040911047) (lf 9150485886046581620800) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 118760410251272) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614215221262) (lf 864770297587499024) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14564270277) (lf 963856087936303132) (lf 14564270277) (lf 14564270277)) (node (lf 13577380161132323242088) (lf 119853210615884) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211591) (lf 8117396136133673811988) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 891820490304831538) (lf 10134560903)) (node (lf 1466419) (lf 927820694518611984) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 837768491838160948) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554793) (lf 860285396503117862) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7600842263877932630150) (lf 878307492130979886) (lf 1098989372907094090) (lf 7600842263877932630150)) (node (lf 35737953558553) (lf 102259682131992) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944732) (lf 100062001201206) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 14967046252) (lf 2105595) (lf 2105595))) (node (node (lf 31337759301653) (lf 1117002671837872200) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806492703664705601568) (lf 810733700471226396) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803303) (lf 105559559405632) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490073) (lf 828743699054886924) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 7379400270195359711248) (lf 1318945) (lf 1318945)) (node (lf 129206509461643) (lf 7084360467899201519662) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255332403) (lf 117654187327572) (lf 8255332403) (lf 8255332403)) (node (lf 3195219) (lf 1098997066267262996) (lf 3195219) (lf 3195219)))) (node (node (node (lf 40133852274697) (lf 107212048171024) (lf 990893079265771576) (lf 40133852274697)) (node (lf 1089973376620322962) (lf 837755296490422296) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1794139) (lf 900818887158333492) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 107764085678130) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422740499) (lf 864790088797028387) (lf 1098997070428012626) (lf 3422740499)) (node (lf 136901614297269) (lf 1135012667535654936) (lf 136901614297269) (lf 136901614297269)) (node (lf 942181) (lf 7379562422871689527354) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 972858892499451912) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 1080977173353726030) (lf 12550643867) (lf 12550643867)) (node (lf 1026930679425286276) (lf 837755297698627612) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 963880277192048712) (lf 16040943819) (lf 16040943819)) (node (lf 3260715) (lf 990893079265738764) (lf 3260715) (lf 3260715))) (node (node (lf 352291) (lf 9297942718657935556624) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 837765193840148526) (lf 13893198023) (lf 13893198023)) (node (lf 64329148440629) (lf 1080983764853325914) (lf 64329148440629) (lf 64329148440629)) (node (lf 3277149) (lf 118758396362790) (lf 3277149) (lf 3277149)))) (node (node (node (lf 5033271307) (lf 13086851096) (lf 1044936275868319800) (lf 5033271307)) (node (lf 12148170901) (lf 95662612267032) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675210) (lf 981883680853753908) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 14967046204) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190509587) (lf 963877534855512118) (lf 46731190509587) (lf 46731190509587)) (node (lf 137451705688242) (lf 1080977167783411736) (lf 137451705688242) (lf 137451705688242)) (node (lf 7852597349) (lf 102261024522298) (lf 7852597349) (lf 7852597349)) (node (lf 1157563659344281792) (lf 801715504489578504) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 85837127663781805736280076) (lf 119853210615843) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023044231) (lf 900805692481929244) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584210991) (lf 9298239987019668127816) (lf 7584210991) (lf 7584210991)) (node (lf 3359035) (lf 134154915053580) (lf 3359035) (lf 3359035))) (node (node (lf 1035927981531652230) (lf 819734303461523472) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50033618231379) (lf 95663954690094) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205941) (lf 1004423672310235144) (lf 136905641205941) (lf 136905641205941)) (node (lf 3178861) (lf 1044926380263669798) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p34736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5c8e3518d8a16463289cc4cf227144fe197913ea22300c488841178052473c08b522d828e48ae3f4873b904a1cea914c71503fa14741d7517d8a4e45f23a5c74b033d489e2509202a44b140c2a584f10c091d5e41287568fa31fbc3e84779904a1de2911c15f030948860fb81f90016487e27381e89fdb3fb47fa521da2ee1d5290dc18502c212e290cc7331035485e292851d0cbd4856020804d075d08a636d8229037902e60268527071102d605c80b5003d484e279801703f5484626286f109ad4836183920c994b43042118fae955b329416a8aaca41f19dc25b86a2994b2b341618ca488330d5c20c4fed9fda108c7c4520d8946480a905c15102f9482621190c2a40f108c86247cd8dd2132490083ff0fa61f5441c88310fca1f3426b81910869481625191f3038e1fc40be87478f361d1a901c1d323c948060ac867107fe119a8ffc67905fd136e26284da86bf00b41af51fd899e11528fdc51d0a9d3d367c58fdf02e63d328fccf131d9e05cc76f51f78b12161c27d51f58fd2208e4128822a3e713140e384a309ad3b6e16d82c505ae2aaa768c2db05ae21ea762cedb1da205dc0bc8ec49da33b840b98ed0a3af14742a54edb9db63b2c0ba8f148833174c20c4cb19962475a8f8c15d030947be37a86a0883303d420c48919122017443351ed95d2017451751eb894612b46d251e9875e0f7c1c451e7926e0b5444851e5898a1bc426b9157067d478e49b83071231478658b805d14a1477e279801703f90c061968300a3bb00ac020806aa3b7156403e84e504221fec3b1c78d0ec532c616a82c3196147660198360a3af2adc15e8adca3ab03ac20d51d38022005c03551d1805204648e7c01500d547362678458a397097c00f91c982ce0c0a8e3c4cd099e10528e2c5250a421b6a123c1e1048d340e5d38d03060e350a8e1c35701d610628e0c679060146fe6978b95060e33ea8dec55903be45128a6c6f522990d2637b8348a3770d5c20c4aad955a0af456651b98a3a07e2895c0a7064e15fc376915d0b4a1d968958764a36f029c1104303865a0c0a8dac32d0cf20c0a8d9c15f031530de03e8559012a30dc8d751b18b2a164427d51af83be01f410951ad875e0f941c450ada19a0e348564f5d9eba05047a151ab9ee23dd41e68f6aa3530f841e54c378eb61c6215ac2b5235246ac61682d9186d46ae15f82c718b146a615a8aa515220b0454a51a78d921afc33251a58dc21a5a88cc34d0aba44648cf51a3879e43528d0c32d0b8a172417f519f83be0204109519d8a1a00cc0f4519b8a161812399c7e30e65466616d85ee8e6b1e3439a468589de13c434247158a4e1c528cbc10b02f9465636786cb0d9207c415881b30455464e37b86a4a3231b9419e518f898a1bb426c518d851246028c5c5010d1a15ca8c4c76b0e5d461e8b686f30db5195e32286570db546161158083017a0f1a3b5c82b0ed5460e1429181805e07a28bfc0f508390a4e1938292a2ab0c8c8aa517d809a08940fd517b82c205741e25179899e441c00f815b037945de41c8764a2eb131426c817b22e71f9c8b8c8310e85454e30b9152a2df44ac3da516d8cea19cc27d516b8ac20f0c33d84faa2d30cac1a451678a0619442a55165833203228b1c677096e1a928b0c15308d1457e2bf85a4a2bb15fc0f68220a2b712dc3535159898a074c8aa84d922af1e5c3f6c7ef0fd945560e98340a2a70c9c0f6857f0442066c14a51518ce2056417a514f865a1a048a6c5870db5452e266832d0d061b6a1aec03106b945262e980f504b5063e2e184fb0c3e18220c6c18d0342063a8a2c4e5228a15ca416c2d50586329a38bc82d0e2d199e33c86da8cc7199c36086628d3f1bd434f51478f9620e439b51458ffe20ac3f951438aae15ba8a0c0d500d5206634685f08e171c2c40c85f0a27f18b409d82aca27b0354037513b8846037408851398c5a04ec2265137838e067c26b874910721f923d5c7ab10561c6289ac63f0c921b6a090c12b0c2a052c31d811b8e7e1fbc41340758242003c08d407380ea002c03951338a3a15d614f8571809207f226ec57509ba15c2898c0e7022d44be1a8839f06b944b634082fe81cf039c07281bc8d5313442cb83e88d4f1a9c35f86a88f471f8c3d1435b86a20d6a895c83910111e7641587aa8e071c0c3ce512981d20472893c3510a1a0d823adc82b0eb50d6e1cf835a8f871c2c3e151258a220db2891c0eb02311e7e00c81188edf1c2c3b747078e0e1e7a890c35106b5447e1a8835ea23b0e5c2a6511b86a20d8288cc3b70e1e1d8288bc5730f5620ac3ff51158dc21692889c5070a1a4362888c3510a120d823d7c5b30a991c3e38787aea21f1db43aec81f0eb944360e684c500ba1364885c0cd22131fac394c8110e51441e09a8139003d441609b8133003d440e33b81610905440605380ca8e2b01340fe433f86460cfa389c57f0dda131c05381d109b21f943f587150e261f4c394880f08d203241e885a2a1ff09ec306c0e904b5181e30684eb0c0d0ad615a90ff05a60aec55550ff856a32c415c8adc856b0b3415a82cb156d43f62e4825aa1f7068c0d5818aa1f341b41e79066a1ef05740b083c8a1eb419c1e89070a1e70d541a8908707a24242878c6c70d8a06040c181bca1df06940d6818aa1db1b1c3628045009206f2875c1d30679) (ReplayFast.packedGroup 6 0x1bb44f981d125924afc91852dda59248c264bc0eb0239322e252848d192e322c37a9162a5b7189436d52d987664b5e2c283da8b9b173436d52d58b0a087a969c68106054806900818aa347029c2bf91a2a5a30544183817ea51b0c5494652cf93e62d1c63980930386323c25392d1192608dc62c86f124661fac11892cea5a3024c25386ed221a2a92967cbcb0e524b3a30cc30f0c314b3e05380c8a59b1b4411552cb8dc648ca964c7eb101e1ca43f29177014e15fc8af882b040a032a950c31525410bde33682f6a58f1b94962c33f0d324b0e40387908f531ea43f552c180be032a95fcc8518e54af60e8805f2577136c95cd22b02954ade0a592b58e761c9a959c19925394ac602f80cd255f442426d52ada2ee1c8a955c671076611a2954c33d254f49840a552a5a20a0aba951c0ad07b94a860e284a923c94a7e34184868c3319b40a8832509521b8c0e384c50fca1f9c3bf9171100e0bdc17a817d02fe1a6434b912500fa15642dd80db012615bc3ff875b0ed61d4c10882470c32160c3fa52718afa49c294ec33f24fa032241ad2690b451d2e8b8874a8e8f1d1c41a529b82b219c417b529982b211a294bc58518f94a5616a8aa4a52701040fd52918a3a07ea947c12b02954a36372833ea517058424252898afa0f6a943c153093a4a1633584688b4f04140be45a18b4e1abc2d05283838a4a06377833ea4ff1a6435b85a2a4fb1cac3cb4c85893e321293dc1d30de20cfc93cc79724ef1fb426d5275805607a2939c7ed0ed149c605483daa4df1ca4065526d8a06153a935c80f0b4945ce0bf9173246549a63cc8814a4cf00ac91c526585aa0ce2931d25709b5498639f8796a4bf054c335925d87fe119a92dc53924b315f42d252578fda204a92ac7b50e45494e06a8072a4a308e41178c931796493e29c915ea49b161411047598eb22052925c0cb23221692924c66b08cd491e91992458d32490e40387e6a48348c491fd109019548f63b18750a47700bc91cc50703d148de0958146a403058464551e98e221f928f3c03d007e06f28edc70d0e9d46de0cd80caa2cb45940bf510ba21648c28d4c19f0fed468e06485a323231cb440a5185802601aa8bac373089d45ae05480caa2c31b8c8acc4a92465454e40785a2a29b03d42e9825ca26f002c00a811ea24b1a5c280869884530cc4114511986aa47a2875c1df23b53b461aa91a89963131489b4713891a1c4a3e6c6150f9921060e39174907f0d548c2483d858a454a26bc6e909ad0c8e19191589077131c900483987a2468a41bc675229920c60409118905f3b448f3436186aa0d82415c329236d0bfe19882fe904b3b6c658481f86464642408c4c722c11fbe1a591248fc70d548b5424383c2090a1a0c3230681087e194821e841f077c107421383be084a108c1df04211f660e7910086d70d2c1b5436f86960dba14ac32705290886194822084370ca410d43b7869a0eda14bc327052d0a461938290843b0ca410e424983c20922122c1e104891e6e19190ea867b0c8c19e433b86460cea19cc3230671103e1a7840e86db0d2c1b6437186960dc2206c34f081911a6263846887b7132c1ed47498f361d223ccc79b0f311df63cd877c8eb31e6c3ac47418f361d02396c79b0e59067e3f7819e8e8b1fbc3a247bb8fde1eea3c6c7ef0fb11cae3f7872a8e7f1fbc39f40098f1a00223c5c78d0f151c863c687208ee71e343b9470d8fc61c3238fc7e30e3d203e408880e8f7320443dc47a990221ea23e4c8250f911dd641287748f9f20943e747a7904a1e9a403c831105d1f5641887d48f8f20c43e347b390621eca3fac8390fe91c4641c87108fa720e43e947cb90721f2a3dac8390f691dfe41c877e8eef20e43bb47df900e1f7a3c3c8070f0d1f7640f87dc8f0b207c3c2471d903e1c723a9c82b0ea51c0641587008f7b20ac3de46bd907a1af23fdc8410d791fe641d86bc8fef20fc35e47f5906e1af2272c7f709c91fce3fa84e48ea71fcc27247518ff613923a7c7f909c9067e3a8819e8e9b1d3c0cf47498ea6067a3a1c74d033d1c463a4819e80131c44004470d8e1a0022384c70900111c1638280088e031c0400444d9838e131426c87e710621d0c0a8817d105e19b434b87e510721dfc13682f4a46b00c488d42f9864a0be217ac32505e90bde19282f688cf131c2334431899210c221ac4c9086910ce2648432886f132421b43dd89960f721dcc34d077110461a78410a467131426b44d3898a134a26ac4c509a948460e99210a3ff0cb48ff435f86a20d7a1a4c32b069147661a891d8a3830cb48e051d586ae4752918c1d1231d45563789154a33f15748cf517b86aa45ea8bfc5d322fd4546192915086bb0d441ae512d865a44b2881c4b722050d6e018835a84570cc411543e989a20fa223fc4cd08fd0d661a8835887970d541e543c586aa0f121e1c35507850aae19782aa855f0cbc15742b1865e0ac220ac357082948be19682fe85fb0cb417e441d86ae107220bc357082d0e1e1a9838688a3133c228444f899e113a226c4cf08990aa619782a8855b0cbc156438986a60e221c2c35307090e061a9838087070d4c1c143c786aa0f1a1e4c3550791106e1ab841a8893133c224444b899e112a243c4cd090d120e2668482890313342404485899a121287bc35521ed02e61a980b8a38f)) (q (ReplayFast.packedGroup 6 0x4f161d58072a75f0c3c67153a18e021cba9bec32d065e4df29cfc27927014c46196832f04fe4c429bec5c90502096240cc4230b72206274ec2390a993a2623083b89d074e3c3b0871f272137d61788e5096972d2c9ce93a116964df46fa8331065e07e427781f700264884130850f09ce00d49da93c91d3a4f149cf8e831cce3974728834b071a460c9e381e11c4a3aa473b80db0b760bc49e582491d124ebc3b853cd8f461d3a385c70b0f414f2e2ae923d233d4f2674e937d040e37d29e2d3c51d394f1e1978331050e4882554cabb057a2aa29e2c4fd1d454f0e28781f8a78304ac9a393bf8236051a9dec2bd19994eee0b784c2a7731c6404a53b78016005408e5387865e0cac9c353af8f464ebc1e353b5865a0cbc19881f7002a097c9d9c4f103f14ec612c825709e200540ff53af87b20db29d6c07d01314e865a5832f06624e8427381f8a75715741db53a984c20b9293bd2770ef54e869d08b4aa74f132c056819ea74b1c1c38253a393360b044cf53a1865e0cc488d800b03ed4e7e19783310a4e01340ff539d865e0cc48dc539b8a8e19729ccc30915794e5e2fe845ca33314441b54e4f873e0d62726c07f0139391618383151a09390e1d083589c8311ac25d4e3f874a14141ac4e3d81ea174c12f4e1d9aae0b1c6574e038b76036c70182470ee21dac39988172332043a701c2c3058a328e08792190bdd2d2e6518e1d1c063914367832d0d8e069c0d78e4d1c86061471e8173272e2d2c720828704f2393c3508e3f0d1a0bc45b453979c86393472286cf065a1b1c1958b5b05e238fc1408e4f0d421a345be4b4b857a390c72286cf065a1b1c1978b4b05e20c2471f8b59272b0a043504ca39c8a1b3c19686c7065e0cac144828504fe393c7208e3f1c8639343508e3d0d1a0bc465182bd19d54e4e65982c315bd311e1838c46a72301f404e538f85e24e362ac91ae874f2ce459b830916910dbe1c6851100720dba1afc509074e0d7a055c0ab044139168ce8e44a70f4e1c173538b857a313a9c4c32f06560b929c3c6c7065e1b5419582e50cbd4e1601593838a1607a29c0c32d065e096412b84eb26ff003c0f4537d865e0cc49bdc04103ed4de62bf85a2a6ef0c9433687f4a53b1bbc0e7929c8b9b17442e646998cda1a629bac093038605fa980d301075d4b5e05692d6a62f0744054931709b54dce0e681470e761fa426d537182d61a0c241530d8dc64c32057c0af0162007a93ed27d06814dbe0a8936d8cda0bd29b5c62b05614da6371848f24654d9e3789364979707445e5536583a2136a9b1c61b02620a529b0c12b0c2a10d29afc7e90fd6208c407863b0d72167a9aec0ef003d1df63be87f0a6b7441400f824d05594d6611f82f8a6af15f42d15345858e4d129aac2c702524d4e30b82949e8705dc0bc8f42a6a318549a388270fda1f4426d934f832210d292cc53724b14d3609d8450a69719ac9235349839a052a9a3c6150c6d4d160949334a687056c0c25341a35620e485c40ef81e603bc0de533f8a720e3a99ed33d094a12a4532533d95f6129c539533ba456050a016c3a300594ce61d68550a66f1294253849f175132f6094812b19794cd637492bb839a4aea999c1cb06261b94165833ca6630cb40af81bca65f057c181530582624c128b0c6712531454e0af91c0954b12c42b586e1038e45848a992468aa7070c3708093154915462a884e70aa54cb637081d109424b728b2c1c30e561d148b2532981264ca2995c1c30dda128c96e532983864584993d10901914c960e89323a55e032a8f4c4c5025647a426d47438e861cec0a1532180be052a98fc103038205f298ec1c722c14c6e3358698a6331cfc3bd52ffa5fe05f298bc3db262b1ee43f5424184824542989c24105e91fee09887faa62303a412b530f8276113a986d2332617490c34b47fb89920c9430d824105261df43fd53098152029c60652478dc6491a983c35706aa1202982c61b05254c0e098861b23514c0602880caa4ab495406552ff8e8a1e0297ec1eb10554bee39d8742a2a71fac35b9152a5ef00dc97b52f9840e169297bc51323b54bd63a3869689b312a426c52f38e661d82978c70d0ec14bbe37292a706814bb68f3806aa5d7490c919402d805a4482974c73b0f260d0294ac1c7020a4a548f9525189d213d430452018f9e1fa28d1c5030c1105ee082817a99271f543f34c8fa4fa4552639c1c918cb01740654c59867e05fc3a28796979702a40644aa58ad6468a4f9c7cb0fca136a191c9f304720c8a17bc15105ed0c8e6478aa506452d1e2bf915d0eca168a191cc731926323c37689f325d231646328b4703aa480491983230fca1fac8bb880f179627ca63ec15b02ba007a632d2e918b21bb44f984a724660c8c3f287eb22ee203c5e5c22f179615fc928915f0406319411083ed015a31f2974c23513e54806244848d24012a960e68aa485ef0c3c17b52e78252052a972c16103154b8e0f582aea5c31f543db52cf8a72018492552978296322e95a80ca990b057c8da49f3990a27cc64781d1259e08dc1188c5917961bc40538c73191648cc19187e50fd645dc39480cb00c20804632882b07d64a5a95fc4db252b48ac0a64c85991e324c37692bf045a31646399295190a0c8a389c1590ce21c4a96fc6c10d921a92402c72110094afe5e58c8f1926) (q (ReplayFast.packedGroup 6 0x2e360e3817e9587071496849f385820afc58b46058dd24d1a1b3c5bb048d0d9637481cd13e64d820c4ce87069606a40d884cd09a214ac0c48605283a385c7598365004e03e4a2281871d6a05d45618b8d1d5e0f1472b80771d7e077c1e9809d171e2e241b38718971b11841e78b8e9587133c2668b8d175612345d6460583123a5a1afc5c90c090626a0e8e490d9a06a40d8852b1a1246348bf81891d2603748888df9040e39ac14391cd030a383c73083011cf605cc1348e5505e22cda0c4d18d0a56342436681b70d8a133c0d481b10da60d7c8ce9127050245a4156830108b217f46b081891ce6081c6f98dff158605dc1618b509ce713347328e7302ee5006a0b8ba2a717142ca2451cd84fa1b340d885c90532392e18182589c93392c72451c7a71630c2725ceb91c9545fea27945922fe133c2668e491d26105c8e38e97001e005427884eb239a07a28bfc1b7099e1b4c2668e491d260d5c8bf8417238e0ab400a9400a8b3513c07c81a90362108c06e8e491d5a3a5c285911128b20a1c32993d703d213c42e48e7b001607ec73082691c1e0614118832302e614dc5a253d78a160a1c9eb54599bf2081c73551119c324e1473d8e6104c2170472a8e0f22223a9a6b0c1a9036213346b054558d4212f2727c50d1c9d3a1e743944f8a1a4762a24c28703d13a1e26784d11d0d50f606a91dc8bdf108c2f75425850e4e12a01c29904b600549f751cd83fa0b7c22c5127850e4672885c02b28a93866285828124e9382607c8d089c0b1b1426786d30cbe1162700c6532399342668483651c0250f4a0186c50da6463432f8e049c0f07448854e05a39a385a684c6cd0d8a1a941b28d091c32386c3488e089a13449c1b2802f0d9a06a40d884cd1c320c0c702818b1c1234241788e07283f03a413f825d09d607a2893c3651c013a3607185c127a50d967468365287238a2746cea1224e0d94a1c9425283e13f426684d11caa516474b8e9303be01f42ac834f1d1a1c643ff944d097212ec6fc868702de008c2b6944f01295096a1c8e5528723a84a0f9425231a3ab2a12c55903be13f474994591d360d3c1e9868b0b724512a01c50b230546f62e080e3222144be2f38dd0a24f0d94a1c8ea69d1b15643ad8753271a17042dc82ef1cc2511c7564e3981c60922718c16f097538ae06a8029239e04721b2c3651c56507c7188ea109fa3a34a2c8e93069a0f448c68ead0b7238e2888c2f1281138e673d8e550d1a46f2718c02f224d38ae715919d1d4d38ae14282890d8a1b4c7154e2d836e1b140d486d304fe45a415688249c57197c8e68ebe9b37185c3fa4d8581aa0fd2387c1d30de20d048ab921086cb1c3c1b24d61830a12f2387c1a90362061426684ba86cb1c3c71c8e2d1c5238dc1e784cf099a13448888e3108c20e7c8978e2b1b3636141b28d60a25f133c2689424a223133c26691c7082e13ac007912e8e1f5124888870f28b6507c75c8ec30d9a3acc20f9402a8bb3b0c3188e70a8b73ae4757470fa892444438754578756494a97dc73702950d9e20383670e013a2697d81448f5b02a4992470fa83e3a847468ead1d2613fc2dc841f28b2515c230834d1d121eb438787c30e9e001c2085459899e134428985111d0f392405c8e86a8af155c7535455808201c2a29c0e904b9513e060859b07f1512675a835b1d354446a249111289e3a6aa28c6ed28961352a27ce8d079e507436681a90362133474984612806367c251818b171d513626783ab08ad512e92b85a2a89338a475c8e36a88f1724074828304b951160d481b1099a4444a0d4eb9899e5112750cea1099e3ae4a22c39f08ad510e0e686e9246651068fa863aa87f48b4919412185b60482a1ec6cd0d8a133435084b8a877172412e5439899a13441e283c3001a13a488d5219899e1334959410f821e2c4e90c85f095871334a1c8ad715860c245895439a8722c6424a8b06a873123c2458b0ca86f172430552d5815a4b52a1ac2af04b150ce0e39431a85648caa17c0dd0b72476a935d26b068150b637692312857495c2d254298e3a1c22a13c6ef067549ae9358794a84b0e0c1c094238016139c88f5421808200a48a0541f899e1334a0c541d8b8e471aa0dc185097550660758416a5670d5c8bf4c598962024c0e186e1062a4acc62c54179752123c5d054158d0605ac1815413862a0c3c55d52c58dca19ac9625411898a12842f084d7281f47d431b540d8df21992333c6f50ccd46268c48248a817196c2a74e8980fe0f3c74454098492443c9c654078a360e12a01c3fd0912500a89dc27502e644eaa02c67708fd500e23f8461079e3642a00c4f103f94fce25d84c30cee4fcc35053ff80fe0f4404c53fd8972058426153fb8972130c9fcc161090d4fde2da86db27eb11743108456a7e71bcc22e53e980fe155c9f453f18a220e3401c836c876f155c1db481984ea20640b9881b0e6644ea9f7c29903f94fb633c86a0a7d7035c0de53e987a20eda9f3c29904b54f962b58d6ca7c71804350534d8c5a4d329f0c013078d445e03f855707a2445c1db53df82ce0bf29eec46b23a94f6e0e28c58a7b3000c12453d78ca618229eac799105134266848d0f09222da29e9c2490ee61d429e8c249279f1dac3c153cb8c6e4f26414879906814f1e3758340993713a427a8602969f2d3c65383071935) (ReplayFast.packedGroup 6 0x27d25a8c07d0ab2476a59acb51166955b60d182aeaad7093c2ea4e398b7638e2ab4c113030953de36586d129ed559e53082c114b95596a2d82c110e5558e36f8d54aac30c2c6744cdf8616337a975c4a925d51ea612593de867b1bbc19e438f8f520e3aa50c1cd2941557e1848b5ea9b3147c1c452478ad6491a622cc4518ae339c1858b78a9a71ba43758d509d7f536475f54878dd6521a058c0b1009d3876a698e1caabb15ac697555b83a6071c0e68a60a06b09a481a55599ab22de41878ce6a05741947cc826d20555366a6c810b1615555e5be84911a9d55562fc91ee8c7b542431e4b69860a0c441898b68903f54d440f555395b207045bb51ada35a147c1d75551a342466aaa7c10b1f615536258849d1b3d4d7636c86d70da2013c228835726b93116aa68b45060e3112aa6c311060a2d92a93c4f32a4d552e1888313177555262af83c6aa8f17248cd55458016003405f554394da042c550554183560ab2a83c13b2a0e0ac2a9fc4a52465546608284af0dc65462a9ec6710fa6119aa9dc4a329c92d46081810916a1516e43d82c711e92086a2d877b0eee1fb439f882109ae051c2128636aa6f54dc9b1553983da4d8aa9bd319269150fe371943eaa6b1eec3cb55338a2e1532a53c2cd294d54c627884f50b31545626592ab0ce25452a4ac10503960c54257881f0f261e5c39d874529294efe0948617277d54be1658322a79f4f3c18e552d855a0aac09b81fa8e8f12bc3a3552b872a1142a94c1292459549e27b8598a32f05441859196a87f073408484a1287d54969159232aa470dcc2245521839a5042a8fc15f2a3b092c180551ba3ea18e2a8cc1c124661fa43f3873b22e25256a4a8146aa2f1b2c36186a0aa2b1f543fc55138a2e152a97fc4af26de0c3c0a892fe9d0f164c74355118dbe178431b550f8946041426a922b0289543614386a0aa17541c9a6550986ae0d4c224550786ae174c27d5505849e0ab2916c1cd020a48b48f955038ce20564233414d82120532356c1090a6e1b9c0a6c5e7029918f6883844e8c7318f43568638aa03058420d54ff8dc653f2a07c6e90bce127ca0754fd894a134aa7dc3d31edd533622794cd089153e66d685e718e94b8695592e125b153de24381ab08a151660949458a9eb04240828b20a9e7073409494e48e8f1a5c3a3817ca55304ac95454f18bd20c8a975d2eb0d3153be09586e32575503ea0784d2a9db143428590dca51712dc9455429a85202729dfd3bf0c6d53ae95a8148a9d31ba426d54e78032005405f54e5a45a1352a71c24b227d538609d82b0a9bf04c421a54dda9be53745a254df8206041464154dd82122e92a6dc2e10cbd2cd659a8105186153660818ebea9af1b8c2509232a9ab0ffc21a54d385b20afc66c5147a28e052aa68c4a9062a51d2a67c129058e52ac04d54cd826a106a0c3c01902ba061aa65c1292575532612591c0a98f065c42054c58252516a242c48508fe05948dd54c38dd249daa60d26125a152fe30a8436a4ef073493b54bd8dda136aa5dc129028d52e62498d48a96f1bb42695277a4ee4d52856d0ad1e3d52d6073813ca967185c163863aa9630dcc2cc54af8de24aeaa56c0f1037952ae08d814aa9531bb495d50f5a1ea3d6a83ec6910d1a41f2a53c31128e9529628a8370a94705ac0b1841aa9431ba40a5811b0c6d527e09d82ae818b4424062549d838a0c5440f549b8faa1e42a4cc0ef0835525e32d8550a7c7040c0a141918d961b0c9f1414d8c7a209c39f8149829a06440a45495832e05f226cc6e309b1524e16d8adaa553072c9545491a29a0ac2a47c6e9280d52361ff8364a91701340fd54898ca60bb2a43c33d27aa18ea668c12b02523342897c5e3225d52160848a18a907115c20d8450a90300340098070a8ff1ba4a3ec1cd09b551ee1e883daa883074ca2047a98f52136aa3cc109028d51de1c690b0a8eb48448ab879aa8831bc493c879aa80f510426d409f8ca6117204dc6170c75000604f800101350e761ce8043280d51ce1d68072a8e347d426d505785e2415a9d0d3a1022151be0ea8184a8db04ac95d546b8b76036c12454698222000c04e546781b60d9a746c34f1d19380e1398e02a57f073495f51e9839a47a2958c1c925613b462af8ed09ac3122c6b054118dbe504240cc50110314d2e247934a89b30c3426c483f866220faa0ec0f1283945fe0e3917e9ce707447394df3892237ca333c32d0ccd44ee013913aa74f0ca49d352d9815a4b62955c159255547960e891e4a4bf125c92f44d7898a135a8aec32922b94e1e1429386a6df0c3c9b7528d838a4a323cdc6f10f35440e2669102a8cb01f42ac8210a8c711ac1e4530f8c5a4c3aa30c5170a321b6aa2fc5c904fa1822a2dc6170525516603182c32691512602583828797157c1e54047808e06f20c3c11d030d511616f81f8a70f46348c18507270d50760d881af282f173412e52d18396051a8e6c3530a4e45b28bfc4912465221644284faa22307140e781cb13293afe5388109174d3abe7578ebf189e040c5694ebf8216041454a4eaf94c22ce40848b7094a3308c0538a509d270c141838b429d0f163c27d4e73814e4c9c91843dd815215f41ee4e57810a11cc1e44e558de61972724c48d2461385e0eb91689bff15f4a164df382a62e326b0c83b192613525d5c1c702f9)))) (q (q (ReplayFast.packedGroup 6 0x18eab28c6ef0a85593e30f861d09f559361a0819b0f261cec990564385aa590ab25c6fb05c6385a93ec1cf24f9592630a863aac8f151ca0647aba7fe1eac9f45645839e017493ed27d0195590e02e94aea97f04aca5f5641a4c6457a990c1c9264158e62a09638ac7f19dc33986c908a639542fd94cd06ee45b2b1ec6ed26c94f2637482cd27921812b1dc3bd07d158e62a2916cac6f1b9c9b287e90fd6208c40786332c6b1ae42d2563385b24552b18c49f0e1d58be0f68294ac5b1884227562b8afe029c967511f8a0a447ab14c5230db5588e0569622a59b4b341585627861a0c4c6715625839e0cfab11c57f0b461d94110559b8dce566ab0ac58525ae585411050c5a1a6108486256218b8e1052b0fc57d2ba9570e16b95c2ac3b06940d6946f2ad20454057403180624482b0dc5610785586631c88270fda51faa48c13b261e44e4a459490ac2f17f435352798dd6150e0e992788a7f150c29f916cac2b1eec3b4483583123a8219dc6ef106a0ceaa19c6ed2865584e1d9857d0dc215ac24c866b0b3e204c3c687bb08d258460cc83daac1f037406d9042ac1b4ff4a3784c2ac170b5415e8ab2ac130c245dd56078dda1b8c6ac55a58946122c5ba4819804e20623e6c48b0f99558e3749562aaff0724abf55478502551aa69c6e729a555563399554aa0b189ca8254c5858e5312951c58525454a2e33b928aa93f18b4a4f548b8a4e522a9e9c1e127a52d1e1948b46a35b56948d65605ac0e58146975607857a0b5c6615605858a329ab01c13b08ad56e6adc94bcac030b54affc2d7161557f6aff95fd1a5d57fe16b82db159d1116222841cabfb0b5457c55fb84161d5c3c94cf99a5a33e41838b92abf325e44c183ff12dd57de2af83c2aa0f541c89c55f586e64c3aaf9cd3f16e2124469e55f1a3aa12dc89155ed829649869308338aa4f126c2538dc2832303540c84f6d88463db20c8c5ad0321543616b8b16a89714dc83753958dda512ca5b4e1d860e33da0c8c2350d961b0c70e81910d4254cc2fe93972a1a4e5436586c30d4208bca9353958da24e5415588251e19549eae495ef009257b29aec1cd10f5387636586c30d4217f411a8e1d2a1a4d7441293cba89e41aa9aec1910d961b0c35085fd2a265694af695f1026e513c8d64e1d83221b2c36186a10bfa544c35284890bae08d422c935d07da0e7c1ca822f2a4e5434af888252bde078c14493cb1c3a41bcae0cd532ab714dc6a853cb83aa51bc8f881ad2b813876aa9955b1c3a135487a906f0fca0ec429b87b51a6e4b5c5f9535d8d961b0c35085fd08b21a9424485d7046a15dc1f68395045e5434af888252bde1c3c0f18289279606fcaa9946f23e203440d5935ca7974f2cab286ef0f1e1e548bb880f0b4a14dc6118cd51b7602b48ae55f1827657b2af7c52103f14f2e6f393cb19a557b63688281055957ae65682c315b157a665782c315b5387670e8adaab9f573cab255e788ba42b2af2c24b23fd578e17595e1a69a1162aefc5172017141c2a64efb8aae15648054ee780c62b6a769cefb04063b9a763ced304063b1a7ffc4890d493bce7ff8f3b04063bca7ffc20704023ffaaeec5072a254e5636586c32729543636586c32a1954ee0e381052a75576e7848fd39fa6081483045998a3e0f942cc55d98a6e56c2aebc1cd29c95756ae79280aba7018c0a555d18a7614e46e755cfa4d256ca9d5c081275557360ec8348ab9700ec8ed55c98a4207eaae3d073084641a2ae2cedd1e4e108c78e55c38a6e563aa18c6ed28613f5e68e870f1aed3c367eb9077040a3c32ae0d10726b956fe2dc85eaaae7174cab94e8d83be0bc474655bd9232245447995a385821c3aaa9d5a32aa556ee36586c30d49549e1f69526ab731bb4a155315a62a4b5aab3c4911b21556e6978d2516da2b3c6968ca70dce4efe08281c1058e4efa5abd56716ad554eaad9552ab1f1bacac78340ab6f03bc20b556785b2559aacdc5350b4927ce4f9959b05b22acaadac15309222eaaab2c6ef0681516eab282d928b50a4630b8290ab5f56bc22c55b38dde168aad8d4b724af495c2d055afa9ee12ea93cd27922a938766ab86e91c3a32bc5bc95291a8156b60e0817aab5717f432f55a98bfa19829e5c6eb0c5e185c4f993caab4f185421855a586a60d441d755a3aab6072c0e28a6cab4319ac0a9849d08cd2d5e5ab82bf14e1567e3d987e6ab3b1b2c36186a1032217e48d8559b93e63352accd59906120c545b35599977a0c1c68a54b18a3e52c2acbc6e928e21812acad5811449564e2af83e1078545ce0e89172ab2312c451b51ab8bc212849864839a3564d0441c83d3217945ce04984a722e5563e9ea8638ab1b45349a654ab825652ac9a345a7895e169a8acc6df22b15606ac089bd061e281aac5c56b0d3156261b98450ab0f0c2c1868b7c93770c4418289baaac71bacab155858152029c6045583862e343aa8ac4932a2956061848315137555fe0e581c1137955f62478b74aaf7127c215557983a6136aabbc8070d2503160629232aaeb1b2caaa819123ed501e3748615280d542e2c783732a1555ce07a841aaae355c4ab98a2305a6267aab9c2cb059a26c2ab8c32313ca0b644cc55418496550418054a5807652929d1d57127460b6416389f8aae3288c4d882bf140555beab78313062a26daab7c9cb0622) (ReplayFast.packedGroup 6 0xf44820802300724fc41b783d92c2a0f14801846b03be01f4875904308121c32205c1eb289e5a940fd81f9252600d400a8f012d46400ca2783d120825a7c81f968927e21c1c011838d0a220d2c27e83d3208e077c03e85590e0a1fcc2db8d692d4e106c821934d0812102c6b956a78b6e0d5423583bb208613ec2dc850b209935a61e2846b20864d342048d68ad470f44a2796152d455a96a2782152d4751948015689a89e4124b44958d1f9d5a862b0847107915a7e1ef8384ad13513c82485b3289e41249299688ad3b172c20d56899e0208048169497208959f604183e307895976238961aab1b14749bec5070f5d4a0e2d98550a3b701f48ed4ec18b8e3aee235841a9cfb128c3874e63860e4a0a0bfc151061e05fa721d58d227d38ce0e38491231e324c2334e138de616a4b3e4b5b89d213d43054505857e4b9a1d3c5051c8506e61d38b692b0e2d6a0dac1b5233a03820dace331c26398c0da81b90d8e069c0d7832f0daa0cacb2e4e33a6fa384e5a581b50d9e06e436381a7035e0cbc36a832b1cfa384c14482851d8239b4330828f1d761a843468cdd05ae32ca709ce331cfa069c0d78e13030a05ccb448ec11cfa2d2c36786c7065e0cc475d86a10d1a2d640f68b32ad1338cc73e8e1302e6069c0d78185169606d40dc832f06560a1c736828f14ba0b545a6565d84f239b43308824a6fb4df473156358a0e09840f452db89ea106a3ebc4cf25b51ee62e6825e87b70ecc3388159255611a43eb81930f720f6a651c5b901ba328a223c22303f503362238388818f031c0c980ccab8f1b9c3c987951046203cac5d6350c7554be19381290e9153f60d58300a95b48cc3e3c42d0f8e1f9a9edc6e502a612749ed529d81524a7292ac0a924aa0f72234d233192611a29cfc7290fd6135257ed4ad160e08d44d38afd14d2070c9cf918f0dda08b49648a82a73f2bf49cf8a68a9f30e541f454b58402081431d54ad846e2c22a4cc6792325524e370958aa8131bec92bc1d922d145be27384f10c152c2e37d8e16960b495c9184afd845a2bbc5418afd161a08dc58486e10ad64de440987ed29fa2c1a581c6fb2d112bf657e8235134d2bf611b81d70dee458c5828349161208b454194090afe2ac41708b0316162bf4373853715de16948b792d8a8132c2437b8a8303da029c2bf822115de1da43f6940922c62c12a04cb091c922c1a581cb0703a22c2406081d706920acc37b832b05c22c2c29b9407160618b409d940922ea1544571807328570184798540996162c1c268845d2c6e3aa41b985d715064d349078597017a172ca4c539f894e2bba9c3c2d722a94ab60f680a70afe20ac95680caa6230b74a4f52e98d961b5c361946122cd46a617086230cc93aa62bf8ea38dda50acb1e4e8f88da105273bd5c71f35399e27784f504ba54b272ec2cf05b60c8a728d65d29e253e2712d5732699382e491801e90ff21fc00f4df59bea54bc57c4df5859a0b6454c4def82922f3e0e592e8848f038c1234b25a96a06f23b7c2d7292516fe58d82d51aad16f616a8b1e866f13bc274854a866b13cc276854a86434c3ca45949e848b0cbc09994ad0487188c1564219849a0aa210bcc7d030903867478e5d164a37bc5a5832d06420cbc1958bcf1cce0a3c7058df51cee3a8c7288c9904c64e3c19a83370432085c3af876f0486091407080df0b7e16f48d44bcf9d1e39749c38e2501b64e2413082871d5216ec7478e5d1bea3a8c72894091c152c965e78b25273e3972592cbcf1cee4e1c712832d034e06bc1988df5164a382a5e7cbcf1d1e39746facdf51ced3a3e7058ea31d1e39da5e7ce67065a0cbc198832b179e0af45ed409d804e05cc04e4e8f865a0cbc71e937d26223a3c75488191c495a6e1878ce0964b06140b98b24a4db193c93656998396073c4d656978ab215ca75acb8b1b3212a46c94e9b9d6a3a6ab4ac1df00fa1c02b49c3a908a95a460199120ab970774ae54eb98c9e117275aceb91d6905960b280f6a61b12a40e3930ca2af58f48ab9564ad1f125441d568d8c4211222cac3310b2a1b6ab3fc1d5031505a60b4967e86d71c0c1b5568b82063202b44c2e11c2d5a160b5929f08325a12b43c16b2d0b1a0c18053d58c42114c8ba4635a7aa18d297ac4af25ea169ab41c50906b15a062818602a7cb35c49f28d5cacff059400f567d8a7e1b6ab3dc1b308a159e633b8486a5ff041497f529f82d64a7a33dc67b0cfe13ea3cfc00d0f3d59de2b58ea4aceb10e4235946309ea1052b39c22f291538d62128e34a25309fc8945671802a0462259c4c7098a12ca206c4c7099216e420644b38d1612ca8ccc4cb09924662123c5c1048d0ee62ab83b8acdf15f42519432a40352f49008436acdb1a34280856cac2b02b4b0a566b8056010403756698bea17ec7435667865e188c36d41218392017409056658dde58aa1c2c04d0709598e310865e93cf2a5c02e89e6870b149c1c2566180c601844cc565f8b9a0962473c05d14c5178e2f189731326179c47845e3a9e225c42f188e6a9e31784a7845cb8b9e172c36d565d9b3231a42f18d96acb714740fe56598382070c4d14a2795c2017451345c38b8a170c36d56578a16182a985c113022a02d2926c6e3094217a4336930b09a539c6056924c9cdb39c473681bcacab16140f6882a8a871bc42a156538d72)) (q (ReplayFast.packedGroup 6 0x5fc45196bd125a123cb6888bf0afe514247ac35306ae4d3447a812910f55b2e1aa83570cda5b2ab7bc4a9038e1b8c92f8c93246505feb7c817f2dee0fbc498417f925e071c371892309625b4445f835506ae249491987e50fce1ed48b8880725b24b5c496929f121205fc1e88698adf324bc0e386e3124612c40b7868706a20d541ab8853107248cc25f87e7253e45c4b6c8908adef24bc0e386e3124612c40b7868706a20d541ab856b231e1f9c403869912124a7c25f90d4ada308bcb6856f586a20d5441c8922a4971b9c92556f38e521fac919524b815215f429b924a910f0a840fe474b910e4a7c43a417b8386257448a888912d2132c054832502a25bc43a5817aade30d4c1ab812902565bbe481934d12ed5bb64a3952f269a23e2b75c84b269a216ab74c53728655b9e0d09168adcb13b400881e8adc75b8c4c586ed131d5b8e37386e913115b860eb8348adbf22749a688acadbb1b9c29b8120a80b0d541ab9404adb74c7426c861880db22ac03688a4adb3024c0bf56d788a61884a8456d58f6a1f9426a56d184625b42453c8a712395b4eb5e892c8e8f042c2f487468d330c3c34c56d1ad920fe2b67c0931c0d5b362b585a2ad93165cb6456cb921219ac94f892cad930d4c1aa80bd07d14c1e429805d10f5229eb5c88a7260e5b241c5835108ae432ab64c35306ae5b1431090fb08a15b1e1a983550b160fa2b62d30707160d44b61c45d21955b061a890caad7f4d3422b5307ad7a4c1c4c0849312954c1eb5e849f09162522453d6b911624c1c24f88a6a60f0d4c00e8011023201b41f788a907160d441aa8357219642e49fa845708a2229c0d583b3260e22ba036c8690716005c1a88011108a01b402f96bf1e42108476e56bf86a20d5c78e56bd82c24c1ab5dc4ab0926261a857d0d31e420e3485756b986a20d5441c8944ad6f259444156ad86a60d5405380a92d595ad6246894492cb0d4c1ab812902562592b59c30924051aa605e86a8ad630b5438756af8496090a4b2c8fd269a2592b56c9530d52231a90bc6230556485ca9656ab8b9e1052b54c56b28a15a9e0e691590efa5312623c31503712da60dc8b69188d5a962578b90ad470b6c16b8adead130564234567d85be538ab20c6db08ee5a72b07c3090d310e3e29d838eac1312ec41c55e3891a129c24f8ba0aab31bcc22b8664aa0f04a41639348a9d30ddc3169506a9c3171c30553eba9ba29bc0858aa2a7b31afc2ea4d138de619925b2d55927b22d9418a8d12a7b30c1cb04533f8b8e106a8d4c6d10d8619928a3c5f50bf613ea885c6fb235143ae56f830d157540fe18b8cea9f9f188431682e89d771bdc9f644e189c20922719c02b00d535ce10a948a95a72bf45694d6985e24f6410947a38256451ca5f47a18de61a843648e548e13324c269470582a638ca2b6d4bd0fd21e9c99f44458a721bb4b20441183a253a2205c62d29c10d1e235957280830a1c140913e800f513c20596ab068e0104205944f01c239841e9904707a241040288007208611acb3e80ef080e0ebc1ef83c50786021427a84450379101e077846b2b6e3aec21e84f51ad1001e011944f068e41241fe834f000e4134203903f007210448c68f932c1e400c0ef807d0e1200243ae87a51ae51046a2783472d45102601c834f0e061c04204836e880f513c885840a800f513c20593eb0b72513c1a39049080e001c8018401807214441a7802309fa077c03e85590fe61d3c383870d08020dba203c0390a220d3c01184fd289e400c0ef807d0ab21fcc3a787070e1a101c1b74007a89e0d1c82485110b720d3c27e83d1000e4fc480190eb040a5852003c5b9069e13f43d087a30f861044003874f0ab2400a1a3c40b289e5a22026c507230501061e9944f208e102c0708e6107a2410406b95e300265a84b548fcf00820134780903f0ada0d2c1fc90450752412427e85110e0a1d84b52823d2006075c1a381df0ab247143a796a709755aa6a27840b27d607acaf1944f034a068c20583632d52013ab55d6a91e01578ea2795e31e02102cb54c3ab2089578ea27840b2bc65a24b51c2052091578ea2783d12082035caf183f907be40fc01c83d908160e2c7e796a303ee07f4b52850f0ec21e8c1b656a3a89e035caf183f91f9e5a8c0d181fb047a14941a182acad47513c1e8904107be40fc1ec840b2d4a1d843d193f120925a261d49044abc7102ca27856d27d740fc885c395208915b6a2785b320920814a2783d3208e16cc82484fd07a2410420590030a2215640288363075e166c1c5910b0ffa1ffc29e856d040e18bc343902d09720d0c23595e2a2171d6c3818d73ad464fc2205d44f208a513c1e890412d12442c2058013001a35cc89e8f00a217144c2888fcf2d3e40fa6b9c457289e0f4c823968909fa0f44820840b2006077c2ac8019002610bc885903f06960dbc3d28707040a1d8c3f98fcf0b6e5a9475d8d72a217513c1e890410816020c04280e11cc20f7c22093eb07e9102eb44944f08163f3c92982051e0135ce9a681f68817513c1e890412d3e40fc0f583d3208e5a84b4480e11cc2102c27791c51cae0f1c2da83e307f6035c06a81bd21da3c0438287612d4a07dc103829f2059102eb44944f07a24104b4f903f03d6102c3b0870522163c026b4ce5703791c163d18511069613f41e9944f208e) (q (ReplayFast.packedGroup 6 0x203c39487e50f6a0d549938093116a4a2c4c292d912c25c340bf86f10fb24de44c783eb00c224fab86c94f10ce4c5c4c581d112e2127c11b898f11ea5142993c8672da22354053898b129e25c424f81d1264e135298bc867262e263cb86823111a95c3698b898f1316253c4b8849f03a213543f587290fca1ed41a8835306aa029c06580c907a242ac96b85b312c242ec1f5838d127d11fe1aa8357090e4ff423f531793161bb447a894f12e2127c0e884d50fd61ca4b8588d52d92258498b83d117955c2e37681d125b95c260e892c8ae0f0ca4b6888d4ae0b253c4c7897106a2264c255856b21a9214e1a9835506ae1b243658852ae070d441aa883912954f260e993c8ae030d4c1aa9306a45748ac26b56ff864a0ca445e48a98152029c45496c9112d1fbeb6888968e1713fc38587eeadfb07040e488448d570d4c1ab86150d555bee18982cd0f355be611988ccadeb0b5c11d817e8dfb1bf470b56ef86a60d5c30a86172ddd58463dd878d0766584494256eb83d639c24aac881025625528bfc0a9014e45fa3a5c35506ae1d2a905c30f24155b561a9835711f64d344aa56d386a60d5cb7556cb846a05fa0abc15724915b06374835306ae18dc30286ab8c2e1aaa464c35306ae22ec9a688c8acf30d4c1ab86150c2e5b7aad4c6bf22d155de118886e9e5b08dc796497592ea4d34480554faaee1f9aa84c23b10bd53f615b9538a7b70c549ed541b862a480a983c0b307d1478e372927ca3bf1bbc2d2519f8afa15fc8bfc95d2d92233248ec0a9014e2472887c1c900ba4ab2796c30902fd3a760498e729c17007400b801b002221fa623c6230cc12e360d886da96d30d441ab8b692d8210848604b6986a23eba4a1c623055524e61788249221e467a498c15f05f924be1a890d0925b08dc0bf492b988e2da2492d0cf216e0f447b7454f8a9e1ebe06a83348a9f474c19ac33509da0d4427983530a9e1ebc85648c184960aac15486c929f9153eb72833506a23c7c2a7906b040e2494866454f89da0d44279887d00ba215446082df127e153c8668537125308e449e48c186a223dc8ef8fef03da08bc460492589da13cc74e885500ba21f2491c57f0afa247646196c9128523d62bf857d12c25b2446a48bf8d921afc33046b38de656a219ac35306a20ebc2d986b3131223d443288bf2da205fc467833524261bec447805d1dde07b448282e10c462426ab69168917f0d4c1a883af0b661acc45f898891eb08d40bf88bf8de255e43f8879922aa0b5444746b386a60d441d7852b117e1acc11a822f02fe2334377915f102a1e64444874d83960b54ab246b3917e0d541ab885f11c623d435886b30dc25b444c688cd014e2224639805d2de21ca47968f2b0e9a053c2328937130123d645f885f06a60d441d7852b2da223342bf80a70b4a204c3958c731111238e0e48888917f1bb445f95792c7a136c0bf81cd046a210a45fc6ed06a60d441d7852b0b661fac394880f0b4a16842bb857f0afa22fc1f6822f118922fe1a8835306aa0fe4b6483e91186211c05085690ad607440649117216d229e1a8835711473294868487b8d921a82408c45d2a111aae483934d12f910a61938329117505fe00e801700360044705892f1022228c0e3842902fe24e4b6888bf003a0d44008835306aa129c26a87e50f6a1aac49692d9124a02cc1f4819111c624a425d811f2a9d1aae49786ab1022228c0e384a709aa1f9c8b8838b085205fc49c835306aa0d5c94f8937121224a40d6919711c606441f4823907e520460bf89390852204449280b306a60d541f48191190a2424945892d125e248c24683ef12621bb426987e50fa61b4400e801106ae24a441d892b08a206ac08e946e902305fc49c8811190a2422408d6d1117e0d540bf8939251624b4497801d002e006c0088e0b0f6f123497046ab8852007400b801b002224741f68e0b125e13140bf89392da222fc1948357124a02b4355892d2206501449b88a30912053c0e384d50fca1c4447a892b025621ea355c925125e05fc49c96d1117e12341d992d925c21edc3da89090faa1f943558c8511451aae40886ab22fd214eb3d83e888535b4411e801d002e006c0088e0b02fe24e442996f5114e2494b6381ad034a06cc49b8429125124de1aa83572cf110a60bf8939125e12240e884d50fd21f2449b835306ae24b425d8185171a03e4364842908a20ffc4954b8d82fe47bc49c493789120d541ab85d70d3610b424380f92835229e429892f03a25bd424496d1117e24dc453892c926f05fc49c81d109120d541ab929f220619dc451892901262f2c484815102fe24e4392872922e21fac8cb8b8d09ae238c8f185fd23dd229eb6a92d888bf0744064417f88be24bc0bf88a30912123cb69445f925e1b8c22f885303a248cc3f587292da222fc05393070195117e22f801d002e006c0088239126215ac705445f92465be4498817f11465b4445f845f2d7a24b4b6587e50f6a4b6449283eb114d117e343893708be12e2b65d4ff125d4d760e89327246524de4978923094a5be449886e302fe228cb65835506ae24b49fc81610d921afc494935d24661f9c40386930bae178449b817f1146005c1a883572df651bc71993072b895bee27685b32306197a9aed35d125d5be649796f909125b4445f857f27295be6497935d125e) (ReplayFast.packedGroup 6 0x219c244840309764a7c44f89150e2622f4b64822f07f11c4e408857f2dd1100e1aa8351124a1c4c4338489058205ec1a983572516224441796c91152245448987af117a0fec4268e731d520eac1e890b5202a3c6c8558403080122a66428712914b454c33c86f72dc2517c350482f8e26219c24483f902f608d40bf882f0e1e2292448c71310ce12240bd8891272a2296642891491232044aec919e8e270b0440884f909da0d441aa86030e261784355471390ce05ec1aa835712364a7c25c466f8e2612ac33788b690cf0d441aa883890bb0d4c1ab8911269a23ca2f1c2cd281d0f6e24f849313010b06160897302f6243c642835706aa05ec487929f06a25822160c17b121e1a1c1ab8355253e12e4b5c421f897220e20bdc17b09f213b430182c1043e204436f83db10ba219c2f18969094a0d44448868d21e63d8a448c96911560bbc27c801d06a222440bf96b9097211fc35f8e172122407c16e82f104be412a448d60f24864842433c35121ba0d442b5896f1e5a424a42ec811043e0f6c27c85e109da05ec301835106aa1aae86e90bf07a23dda1edc21f10220d4c1ab894512961aac9a683db003a005c00d801106a60d5c9a688f910fe0b1ca9048538566385a41dc35306ae1fe69a686ab88b2153a337c4892d7a5aea10fc17b131a05ec16088b70cde20443558973064a1314374883b130e122c3f787e50fea15dc3fc89632e02254425c821f2d8a0fac4a047f989161fbc3fc87e49077204437484c502f60b0445b866f0d560c94b5e883b0912258c26987e50fea1614b6888d6907705ec16088b72d7a20444c686e9098a12241aa835727f219bc35583252d92214c46b84d30a9e1f9422a87f507d615fc4c847f98fa64aac4a847ef8dd2134a337c35506ae19a433893f9130d0b06337866d058119be0bd866f130e19c416047138e2612c425689728e27254425789448cdf05ec23f8669058305ec0b784c310220d441aa97032d7220e40e38951061e46aa0bdc81105825014244817b0cde08e411a817f038a0c1c16b92032dde262429b94868cdf05ec160940509120d5c881881111621ba4b3c84d30fd21fac411880f0cde22cc1f888a50a765bd431d466f8a6e457c3f7417b858250142448937029e0d5c8818325102205ec45888450dd2074491987f1115221a4262835306ae47a4a9796de82f7006c1608011126e053c1928811003a005c337817b1296215c37481c723e624743f8887f098a0d4c1ab91e92dd905ee1609405091224dc0d682ef10221c4c37496e32d8e05ea389c3570582440c3379405091224dc0d781ad034219dc26682ef10220d4c1aa871302fe1bdc8b482b323a60cd4ad783e90db605ec30791f30fd2208c31b85d70d4105ee42f809302f51c4e18382c1280a1224408871310be0b5ca3a471386a2024c7b1466f858250142448937035a053c192881112d22164b5686e92d6e32c2179c35106aa42e2160c81105e60b044c086e9047221740e884db0fe21e649c3892c85830b04179892d0e2648443f287d30ff24aac33786bd87d61af23fcc71310220d4c1ab89450f9a251c9a695a311f11c4e24596b48cdf20444a987cd0cdd0b0617989691296124c49682c107de257497096f88583252c4b4849310be1c4c1f5893b22fe2044375835306ae153c22a934d12060b04030927c8e27252c4ae92e10462233235ec45d0a9d19bead196d485e75b8c192881106a60d5c179821f128a252c4a689231292215c3e684c5091619c49188867128d0f6e30b88f8843f20441a9835707b620ecb64821f12de26244c188cf10ca1f342628159014e07444bc8411269a1fc4482952f111d087e1ed883b2d925b8c1928811043e131c338866f2dde25a4466919f10be1af43fc8493014e1ca440787d50b464a641e888e3019119be0ac8671098e5b24b71832510220d4c1aa848d09a61fc43f6866f0fee15dc2bf83e9118e211c05087cd03a22324a97886e8cdf185430b88c90e265b4a10fc32510220d441a9835506ae259c4c088cb116a217424f84c509a6029c754857f03a239cc3f287eb28a245dc3fa872907a2087c33780cb2156100485a43db87b20fe2179c7af10762244b6882f30afa161446742f389965b8c192881107b6259c4c089831196127ca5b87e50fda45dc45a87f7046a05fc90182f325a922d61a983570c2a185c4ba489189965b8c192881106a60d5c4a2894b129a248c4a487cd091619c44a394b710cf4d343f28d9b11f10f6e433848d07b5219e19288112dde54544b4483badc60c94408895312ba257c4ab84c50f9a122c33896d509a6185c3f687f70afe5b4446247af87da1eba408c83b1022246241dc8b506aa0d5c94f883b09725c1241dcc85112120464c5894f116a263c4b8849f296e1f943e988f52dc622444339707098a0d5446a8993251626149558671107625843fa897b07da183c40848d59316253c45a898f12e2127ca5b87eb101e23d4b7196cc916b219c1f888670f5f11743d74891931622d4433897106aa0d5c11a817f112212ec94f920d123122464c58971129e127c1a883552681219e43393171316253c4b8849f03a213543f5880f2da2235449f89930dc64de44c7892d10ce262c4a78971093e074426a87eb2da2235439488910fb124feb6888d510ce4c5c4c5894f12e2127c0e884d50fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x21f4231846580c6017442a446380da0d44785442d82f6151c31186f90cbe08c4214c17b0c4613b427980112a5a0a040f4440380da52ba0ffc17b03fe05fa036c54f0852100c1c5806d06a60d5c15e96bf10e510a6496817f046a10a2160c6ed0581100e201806d10fa01b400e80170036004421488891086220c0e883eb10fe220424f84d50fca1fac8bb872900da02a406582011ce255da214c06d1112210c447963d03a21bb43f592c9101e21bcb648881058215f497c440380da0acc0bd842910e60af42014429885201b443e817b0c4601b415983ed1112118c16482330a8e21c490982f31182220c449842d10e9118e03688891102223c37881d30afa52f43f287eb22ee203c2d282031ce208bc4374429856610a2216c309244d01b603682b305aa10a60bd8403a81205fa1edd66308ae198a036d1d300d90d56b6b817a80db01b419a42f38de656aa036c2b300da0bcc16a817e85e705ec0ffc6fb2da207fa15cc1a322d101b6159817b05aa5b440bf8b0b00da5bfc15c817b08a65bf416188f311fe212c47e88bb113a1324095805d014e05440828e88858302a499142b9ada2484c159817b05aa05fc37d82370586385c8b496fd0346076445d88f712061114482406d85aa01b2147d1090fb107fe8b481a324260762036c2b32da205fc0bd86fb1c2e01b48b481a30586484c47e81d98c460aba036c2b305820d5c1aa929f003a0d44008811903fe10a425e806d020a3ec2036c01d00220464160835706aa4a7c0bf84bd16d205ec37d916903b206fcb6888b7112e22bc458806d108a535c22987e90fca22b43e7917707fe04ac21a86b90c3620ac44e81eb118107fe15982c106ae0d5494f835303fe4d3416788f1113623ac47496f711d907fe27c82b3058213b4305801d00220464b68801706a213cc1ab825b03fe3fb417982b9051e226c0828f9285e713e415982c109da182c1a88907113a23642f4831721250b060bd817f0df619e48b481a1060505ee216835706aa05ec94f846308060f6c0e688110dd200741a8801106a60b0408c88ab2cf210a426b87e90e761de4411863b0c6e329422c934d113a4d54102950685830b044a2817b05e6454c11f840307b62044232847f09f20074276801106a60d5c304811d04b65784453447f82f60bcc33c82c12a3e23e2232c1cd0dd2185c094882082f70b040bd890a88c70b040bd890b003a100c008816f02320f6c160835106aa0d5c94f8945097604142518fb0885b100c16d8810885310a424584a3115d10a645884971301100e1608e0a80db0074008811900d90bce17983db8582252a179c83b10220bcc23184a10fde1fa4411817b08060f6c479440390220bcc23184a10fde1fa441183db06ae0d5494f89012da210b440886e908c60bcc25087ef0cd61f943da87e90f921fb43f8840309960d4c1ab84291176161405692d70fee183c30a88ff08a221cc09181cd0e9211942134463885a2044179835706aa05ec48d929f130e122c3f787e910465b0427c84ed0c060d4c1628907269a25f41ff845921bd10b640882f30bc210b2201c2c11296100c216c2c112a1100e40882f309421fbc37484032d920b042a7845d07d60fb4461894d2e12215a201c2f302f620441aa835712c624344ae929f09421fbc4ab87e90fca1f3c41187d307b65b5430a83ff086a065c92443db8c2e0b14a8842f3928a0b0616083db08fe0b040bd881109f213b41a8835506ae100c30182f309724a7c48d85e1217d100e16084ed09f210b4304840302f620443a5891511ba24b42f385e32792185c42e442d82f6100c23f842d10221d2c48a87130fde24343f287b504624b5c45e442d88fe0bcc2eb82610d0e11fc160817b10220d441aa8357216a42f48438f6b0cde1fbc3f487c9085a03740b98027063a1e0c3c4876b0e66043423182470502001a337c69b02f62044276835106aa0d5c48a929f097622948a9951f28be516c833447f858211fc1edc48907b65014337447f82f60d541ab86bd253e245423f8713121a0d5c1aa929f02f6440c44f88110dd2134c3f58729080608e43d7809310991ebe11c87ae88ff20440bd835706aa1af494f89150dd2134c3f587290fce201c20182c109f213b4301847f123619a42f0892f0d2611741e883eb07e224343d7cbcb10991d2e33c91ee8e27100c1f5835302f60d5c2a78455269a56f449646bd880605ec35e871311020ecc3a547139022100c35e87130582118c3d783b3291a5b523d7c35306ae1fe4480471393020ecc4ae44639022185c37484d3268a49dc3f488232969100e160817b10220d4c1aa83570806245c94f8983098e124cb7189890f5e57e49a68905064e185c26987e50fe21c4c231846507661fd44af85772e020fa443280a1111e0744a97471390220b0420196e313120d5c1aa817b122e4a7c3d795f91306124c26987e90ef20d4c9a689050e260d4441790b88f5f100c1a983570f5e25e49a6890513125b8c38982c106aa05ec48b929f1306124c408835109a61fa43bc90c3105f12e48a9823f298a223a3d7c403131220441b2888e8e27100c4c4840306ae0d540bd8917253e260c45982c1092620441a886e923e612ec3f287b52da2233c96c895f0e2621940498f708e270b04201835706aa05ec48b929f1306124c1a883ed2d85100e0bd835506ae) (ReplayFast.packedGroup 6 0x147cb1448dd8c2a122c1ff934f09ad0e3e37481cd00c60e3a008c011228d2366008959c8cf7004433d4169802205a210bc011042d235e0088c7c91ab0044b0e48cf802258e2466c0112c7d14fe008853e91970044b2748c980224c2a463c01125492316008966891870044aba48bd80223a1a057c011015d22ee008935a917300448d848b7802247da45ac011239522ce0089186916300448bc418f8022063a457c01122d922b6008910491570044883401f8022007a27dc01109f522a61e88fea914f0e6c2a648a58a6e571a44fc0db0b764f4a44ec1cb2bd9226e0d78b8c90eb071c43a47678dca1d9a214c2d70851225e372960e912715fc8ef4891866624aa36cc6d925d111160e68444911f074c8ab4889839e5992442c2df2d5d220e3789578819b148c06648818b9e3a3a43fc1d32d310866099821890fb1bc4b0340b5802202d243ac6e325d521ce0e0950e829b0b4c0a6487186662d5a2d3c1c10b4d21be2c9950a8d5b0b6c35648698dd24d42433c4ad2a4d21960e0915890bf0c14ac3485d82b655a242dd04b10b3001c7a94857838e463a42ac49d263d21360e8884b8dda4b24b1e484983ae4b92423d1012212211637184da841707b48ae921d0415210e11883f8907714dc2d242c183920174160482f88161162410c15122e520460e994508ff314e40e582d500351fde0e795648f5f0b5c29b801a8f1306cc115477d839e587a3b3c3092c491d2e16a96448e27040c35ec05d029119be33b86a28bc7129c901459185560aa436082b88a9f072402e814289f316cc2a544f78b2208aa279c6eb24f910a629b842889db10b4331862305c912060088e1288cb07049b784a90f021fb496544638d921b04b738300851f0a3c9b3409b8dd2026a214c1d30afa006a1f8c6410c961b6a1f7c6d10d8619721abc61f0a510d56630870f18910d46378927c84770c4c5cb42338a2a572a0bfc497095e128c6f1417b861e316a062c1c7038a070c50f4071838e129c04980c480df121c2408677098501b6036831306222ea2036cc87062a2cfa00ec45d261d006e377926a802f3c441c6908e8023004400e893b0036005c008806d1112072cb7895650f261cecae94017ad96004400e846511125bc41f84011803a01b40bd801706a2004411d807102fe01bc11982e308ca3c2a119d6d104760074119801b11ca212445c85391d5107fe2288456803b0d5400e81fe86ab00740bf801b00da2224b78896903960d5442f83ed12ba55943c987970e764b4407c8105116208bc46693a7029e51ba1aac01d02fe22240e596f1003601b4ab287930e7601740a5401d82f608cc036801d00220d5444488ed12d20b8cb258235116204648e9885f020a017476c435586660d545698965046a216402e83ee86ab5b440bd823300360d54438886f2c9608d4434932b10850d560bd86fb00da00741a8801106ae5b94171964b023239dc92b96d1242607341aa801b00da10a4a5e84630fd201742a7877910b654e4423447f8dde37ba231c01b00da05ec37694cb2576048c09588ff05c20762201c6ed26490fc600d806d07de52a442f43ef803601b40e4814b0e7a1cec39487e9019652f48bf43538dda4dca19ac0631dc508ee03896ca84670984b7241ff80e205fa098c1ed1dd1006e19a801b03fe01b420183f106aa08ccb68817f2a1208ec425885b108e210c09881ed2a6d08ce1aa847f07de08cc2318903119a07b41a9446380da074c8aa87930e761de423188ff251e21ca231c06d09f213b427b84f308c62214a9c886e88c701b497343f188060cd400d81ff08c60fc423fc07110bd0fc61f7823307e2178c0f6847e8bc701c4466447f80e223341a9c06d02f60d4c1ab895d1ce21d9c39d877926c625dc31084511112048c0e5814a88c705fcb68801709e607f41a880110476212c037884703da3bb2201c1ff120a006c447812908c605fc201898888c70cd411a8864866b0cd400d846308fe118c19a8355003601b44bc8989111e186c09893492da21cdc46787772c5d11fe1aa806d07d611fc8bf8977111204c40e4929688ff01b40e896d108fe23144aa8881014e322c9a4447fada207448b587230e5245dc3f5965509aa230c24f88c688c70cd41aa801b03fe01b448288ff120621cc09581d126921cf41f5872922d623ea1f8c07112050cd60088017018201bc19a801b02f60d441f886531e4e13b41a8801106ae3c740f482851d9a3c4479288191db90fc600d8011002e0304037846280e301b42a1401b83fe01b40bd807106aa006c1f8888f12de262466881cd129a127ca728109020a23bc459964b0e1e05fa00dc1ff0a9e006c447805d10c9006e1aa801d002e006c00883eb08fe21fc02e88568a9f21cc02e884a88ff01b4b68847f00ba216c42f8859108e073424f81ed09aa1df49b1447f9102210c441888910de074424f965524e61352038c46508fe08e4038447f88ca24a4028833502f6196c00b81ff09e607f41a8835308fe08cc2a7806310de07b4439454f9fe20e347f4447f80c6223a232c4650a9e21f2216c6f9273507fe0bd81ff09da004416f81e883ff0d4c1ab934d00da07fc216888f12f204ac4b789890de21c3c9168489091622ccb5e898280e3223c036801706a2004449e807100c63c2a216c23923a610b423f846300c6153e030884288ff)) (q (ReplayFast.packedGroup 6 0x1bc25d4e118bfa383e37986a09c171b2435f865e916b199c8a584b881eb174c07a88b49c13107c8444e0587d20fe2700c5c309f537f60078cb0886703a400f44318fd21f943e787d3086210cc35a819708cd37e628494e09beb37d46fc8999021626526fcc105021226da6fac9a713da040c4e140f7835a06cc07b4df1a876096409985489b4322ac2284733804e1ccc38f94689b3703b409e454983b20abc28c85489b23098412d4d859156112a3f9c5550fe534269d696950e3132c62e6825a994716aca99447b88f6226a645c16718fb058c00f4b8fa62a4c725c6c62f29e212848714b69a82a55ca5abc05d03920b5495387f68573092c15c4b2591722a7e05a822a953b081c8314a5f809201140de4993846a0baa4c8c22f03ed263e130919c931b527c20c498b84da519a4c4c0190239261e7d88fad083e3eda08dc6e92966046ca8349858c46536a4c1c53705b618e24c0c66d061e4c324bec1c505964f8a4bdc0a90afa4b3a4bcc1d7244525de1e383c50ac2120a4bac62108a619920c4c3990756113a023c189008d25ce0c492ec8a3f062428f4481831212021f8c18907e125c60c4965e92df0624b20496983125a724a9c18916491ee60c487b8880f0624203459583121652122c189048925460c495b692930624a0b45cb8312172a2e1c1890b8523fe0c4966691c70624a3046678312199a459c18927ed17360c485cc906f062499840ef831203ba41ac18923cd08a60c482288db7062441b46d38312471232bc1890cad1b360c488b28d8b062489a44d18312453a267c1892261039e0c480e6899b062436d41bd831206f21e6c1ed2c2906261e6818909a20e8c6c243cd9d2e51340c442e789e213ac2a64249815218920ddcad3161a06de1848ac08363170412441a989d6152a0c4c1a9031248ec7044189899e06dc47f82e70352062447186cd0d8a133c0d886d3099a1984191895115362a7c5508a9d079a1f347598a9324320c020dbc1a903120b9c47186c50da63a8432f8e0528ba0c8a0d4c18905ce133c0d481b7037611644a884cf08b23b0c71b84cd05164acc75984232bfe2b4a0ddc1b703520b9c71641b783121b4c17386c50cbe198426788fe8353062417386c5099e1b4c0d4845708b2197c1d28e6a83530b9c0dd81b7035206c473643cd91c6133c2668a9b153e0ffc54e418983123a844a4944f1d2d06261738189040a080c6f842e792a60f341738ea1224e20d41028df892cf0ea42a843cd835206c40c283cc85cf0b9c0d489530362061414383cd879a3a6c36686c5099a5152173c50712a60f3474d86cd0d8a06a40d884cd03d2002c007818506060b9c328945485cf0b9c4b2d2910462475a173c1a9036206141e68e9b0d9a1b142669455036e1b4ca1d82b105ce08dc2a5895f89e21822471c8e312ca09848ce8e6091c71b340d8830312be09848ce8ead04c2142c471495f84c246744af82751cf5257e130895f12a64674714495f92be09844b38e751cca09d4710923b1a11258e4b181e892cf257c4b28e590b92098436981b712d220d40f582af12ce09624b4c95f037606dc0d481b1129239b24b3c6cd03620c0a4b2c95f04c22594135826912ce25a48c68e2092cf38ec4b38e0892d334242818651047e06dc36982e905da0ac411b91d692cb257c4b2826d1cca3a047008e7e92cf013473a496592be3994711804d1a1125863288503234613c427c495f92c246344af826504c6388a4afc26112be141c0f4800f12c21b340d883032876463472d826f1c3d2586130895f12c209cc138923b1c45258e00581fa92c3257c130923b1c7609bc740495f9a1209cc137895f106a3a024afcd0904de09cc7408d0904ca09bc13081eb0566396c36981b7055e1b340d885c91c95257606a947292af0b3c1648acc92a306ec0db81a9036225424aac51d0a99254e0268e0892a339b46fe81411c6d253e16b93bc929b002cb38494b8afa1bb42d149498c9e0ea48fe43cd89121b3436286a507990b4e6fa8d2f159e0b4c62549479a52123c69843cd879a13344a2c93f1b3e369c24a8d92927f24fc250848b1b4125060959372927f36642478d908daf12442548da0879f0f3c2519566879f2e3c2458b8a879b134426683cf07860f321e7c6d70d9a24fc2b143cd879a386c1e78eb0879b0f4c1e68e10927f50e475383d31c1d1a8e20d85c70ce61a8a34bc5e9095e1a5a49ec6e3257924eea098a5f06122982231c61b29bd0ae616e84632a820ab435f82b8926f1bec15c8242925f0b8cae6492d801a4612495c5ff0bee13ea494c0e905060472491c5bb0a021a342ac85f1102e1d6c3b58d68923b09cc0a08ca28893112409a844a9237140c328835e9233129490149178dc215ac9bc485582a6215248ac6ed0b49244e05386249223070c25896d8921f129c74e490d8bc20414772490b8afe006a483c5030c15011e0258046920b15142a084fa9207024c8b2468382d61a0ca8e4901894a463a47fc3a908ad23f616c927889db151c27640bb8176007a47dc1d1235523e62e394a3238118960e8924088931124987862504b523de9e6836c91eb147428d804f003d23ce33b86a091e312642be961091df1b842b5931a8feb19ac24787f50fca4b2a476c6d10d86197a475c109059604aca60833891d31294b5448e58502238e9bf943a8a3f) (q (ReplayFast.packedGroup 6 0x53968dd88a2a9c312dc0c64ccd85b60b0c66654df88de106aa6dc459298b44fc1a3934c8b7f1dbc2df54c1962e0b0c66a54b389de13a42a645bd8b7a356aa57c4a309422e1aa54c6c90d7e1972a50c61702525282399c1730e6506a627881a897532d845d4830916e152460d38184a91b436c21290d2a90f12a458e54799b2e14dc6ca52a98dd64aa2a3bc62b118d51ce5c98dab062a34b28e7c00f239d51a629b8a3aa8cf46fc29b8cf8a83f068c0c2491d88462472954c2d92551248e13589228d2f0c5c34b5331839a51e2477c4a726611b5e25386d689331264477525b8dde496a466c8cf119919f6017941e84a719f412950b98dce42e249bc6e923e5246e170893684bf09f448d40cd8ba2097a025c04b01991b4e0f586d2a6bf1494266530389924c0a97ac1c125e91d1e373935e89c70c5c3a3440989c61022408c57d102149663739258a8c353a4987524d861a4932a2ec62d2921466e5f281ed194d461e175892d005647748c3919aa8b74cc4a2ac4ab176d51369759331174550e616d8a22a84702fc0de536782c60c0a7d7d0cb21a210947d75341a116406486890cf124641124a7c94f19560b146a1482d905a4d029add35b26ce0c4c18a8b42a82f504c56c82cf18a9504e16482d51541504616a8a96a80b355469584ab1a7d4ffe69884a916d94fdeab186e31ab54f4e45682aca79b0f54acf92329ccb2b3c6258d171cca2db2864c42121914ef61e183c509de4eb600981faa7370b5c16a8a8c96030b5c16a8b00a2cb459416a82db1aa54d9e62a831716ed4d6e5db8d550622324271dcd45062e2dc22e9c5d3294645323dbcbbf1876314c62a87b7189927ce4f98e3aa6ab0afc6645351996e2b9415f8d1aa69f03c40de52ed85aa24ec976425384a648ba8a1d3ff100a450a9a0cacf057a2aba99bc5c92cad37f66fe81e8a6671be432f52ed85aa4bb45654e93a6663a4c62a830b19c93a4e749831118854cce5bb8e9316c54cc625684b11b994c9e12882fca63f369c5c894951b254c6e6e68cff061234fa98bc6a711e612ea81fd561064505ee0bd8c3a90bf217c81f50e3916e438a98ac4a11a614c360e68acea48b1294922530b91e605b2904c53f23dd435e86b9209130d4bae99b92eaa5f32cec624831518cd39960818e64a5df03bc4b452eba5d63ad2976c3071bc14bae25084a3172d4ba625284a716f94916371924529fd4b9e371954f24654b96b06818ca5b3129424f8d4481a708fc9b740cf81a6033c0de52d58b9254b23ebc7d7099921d61878874a5871bd435252bd810a0f12959ca5f03f54aae23684b8a54b04a49775299838a0d0294bc5c323454a2e16482d7064549de33b84cc9fc70b542a14f178226045400f4eeb9dd63c5c1008fe29dd7081c1018eeaa4e7108c8444f1d9e3a091c780492b8b0e162449588eca4d707ac0fc86d396961b4a92bc40b29164d32921c471097123ae0e588ea8d2b1b9434a92c3266545e68bc8acd05ae2ba2920d08f243b3c441028fdca4333f541028f0aa4275694af952118356021c456520d8832228a12fc2fb01e2097a8fec30302c632c491751f788364d328f4c4a9170132ce1618cb2a3cf45dc8e551df951207b455951d381ce04628e5c1ed1ce147161e78d9f1b26125c5c843cfabc60f3a8e0ce5d23820b241688adca38346c41914e819d02350a314c6290a513a5e3148e96a3630b6c16b8a94a3570cb40de519f80221a825d8c48b1761466e15782b104f20bb28c3c8ad05d5461627384f10c052476012891ca2ff0b6c16a8b7aa2f30b6c16a8d1ea2db31bc3878c4a84670d2c11951678c5a11628b2d50d15b145668a58f62a29f18b409d914ea2af45eca37514f855e09e4205514b87a2421a7f2cfe51e3208148535147897623cc2614c79978e322463c83b32c2944d60fc942303ed44c66b18d6716fe12a4893cd632406345a6f0c93b14e536ee02788d69a1b37846dd8d0d25c2308a884cdbd25ae3092883cd930e1e3492882cd170a86358a880c1c9138d394641c8e50a1e718ac15850e38ac613ea86fc6810cfa2412861c8e322cd42fe373863aa1731ba436f8de8a16b53d452c810b14e9419e4518afc9d431b44361866089a30cb426684d11d413fae3648fea9fe312a4abe4feb8ac618aa09ec01302793fa62e591ba9f5b53749f58b089ebb170c8cd49858df62612796cd0b1bbe4b846dc4387808e0e1a774c019017d3b9652f81f692ef25dc41c4ee38d7e0c0276cc62305be0bca761c6f311fd3ace36981fc9d633da47b9838d1d993ab615084cc889345242244ea79a7a34942468d3e9d4319f427d47d78fae18a427d4e9d833201c274dc45d2cc6115a74bc3770a5123ee0e888fb0d6a504271dccad1c76354a747c3eb01713a2624584a11a9d3a1e0e6899e9d032e9c6e594d11ba539fe00888ec9c3f387c7994e7b9eba3b3a73ac5cb1ce703bc8dd4e6da0da10948394e6b9b96374c2548ba6976b2ef42508bb49ccb3ecc76e838d1f5118ae315862709f539862b084cc9cb7190c32684cc9cb3109486a413d803204f2725c6470cb2133271dc2c715b138de4578e109c5b417484e8631214138a61ef917a96272c4c0884e23a1b251dc7924017802e4212221c0cd08860eba710ce110d920bca443c525110d2a7678c8a9d214d387e0a08fbc9c373c4c0a08fa49c27) (ReplayFast.packedGroup 6 0x1ba431942739dd609cc1338f909dd73e9c132903c9da70eec25d4e7f915e1a8247ad3df05fa06b447a4cc581d225225a6c2c31699247631884ff123932a60078fe8993317244a14c7d9c463ac41e990ae87070cb49b8954e87030e041c18aa989de4f82495c43b12dd1f8e00a80bf01d9087eb1785b31256188c4a186f90cbe087c3f1492ba422087c11b8c2c8fc70764099943b266e1c2e26886668b0f0f8c0de44d18b0e162473f421f8b6658bc37c821f1286188c140865e843f038410f43cd8b721c2a1bac37506f6115a10fd62f0b66087c70586f90cc608dc908882d1d3616ccb1782391c424e4c11883eb072a0f34b05939324f60c243f18356879b0f34af5892b0dc60b0c02e84d092570b0c4fc43cd95a229ec5558ec71de60f441e647e383c647222ffc05f03a248fca3e42bf9a62331415f8afa86ff41f4841868f20f5087eb1785ff046e16cc710892b1e1a0fc432082812422078c78685b32c5e3b1c7698ef31dd620b400382f1043e115c1bf835795520b541618c98843f0fac1ca83570cf61f8c10f44d18f5a32a21bfc6f909a20bf49ef835706fe31f277acf3d04063bd297cc3df107110b621692f89cdb39b47cd487190e22d3453082c716f5593e25292e68107020c1e4562f846e3c34b1792118b663e027e4c1b324213b4e769820704023f22b0dd1ef11e6586ab22d1b5282a4af2b20cf6321220f4c846563f8dd21eb2b17c825293e1162894c02f22513e3e13582751f1d58a60e189aca95307440e38994a1f352a487c51c9a39248bc1288303003e06ac0d6804e9e1b41ac2d98f0d046258bca4582372c5242b48bc563980265a82b17c6f92352469c47f926aac533c342d983af2c4b08c4a454f0d8b663c32b0fd07120da0f4c7ad561d915e47bab0ac94318592e2e5c58d25060e33cab00d60115a60b6c6a155bd8b961052a1cd5bd05aa50e2adec99f05ae26c2acccb0115a1378671d82db127724ec6f08adf060e2b2a71dd5991c7553a600a95bca72753a49c95611858a2abab07c6d325653d3e1c28f4eac0f15f447455ff86f2013aafcc397009d186630c931c88f711ec0de544991c613ea7fcc62b055d3d3ea4f83812892148c157404b8556012c1544f0d9e1a3fe47a78eee9d93165c7644ff9840608047984f4f840e08047fc4ec9817a08aa763cec91d8e081c1008f4e999b333457e4cc38586330a747ce8f075d57ce4518825199a419aaf0c05d146d3e0690c906e9dab3b541038f80ab7b004c0b68a5eab3b18ac1554f61aa5a46e27a3c98d1c7915c6ac385709d933d8476482051e8d1ace35986f30bfa21ea925d415265e12ea2f9c05d0392492a2f6c2c51565137e2f984df0bd9064e0c988e8aa4b15dcadc4c2daa4a30b454a82bd152130b616a82c3185955a652f9290aa4f4a4400a8e668ae31c542b8962c920f192431f890695d3397457482d1152d241e36685c3120d53be076825ca953397416895269a2b0c2c18b8d14a437486c0c643efa80e349a198d425066203541f7534196ca56f429b8e3aa30f2e8c69f830719fd438eab2834129a6379a5d8c17f09422ec2621cc430612324271dd56919d20c3c6ad4d3b8f5231f417e44ed80da38ec627442dabc2348418b8b6a87df509403991dd07de0bac1769187229e098413c82850d821b449e283a3239e3fa4451934087df01cc1d1802b00d600f401f804323ba473c0399425056601449e2962d12ba0fbca54822b06ae08f42da91ef085a13b41f588ff0c3a0a140f290e31fd20ec4451959d0a8634ec6a294ef15a50cc619782eb01aa1b541988073047a0eac21655378c4654daaf6c5fd29523842af1c3131b9954de45c95369acf359c68b831516fd4ebe68f85371a39391667e8d31060e2e5a5d4ce4517524ebc6a255e186260c445c355d99ab2123c6a555cb9ad61c3c68c55c799ca0c346aa55bd96ca14dcacc50898842422298fd31f15e939167228ba8ab6f294c1848a0cab5f34acad5ccf70612369aad2c0b509ed568e0148183030225caacfc867174556766648c13079a36baac3c453261d4b8669b8bf31a9a4b84674557d88a658b2abcc65d0b962412a9bd5370d9955de085810914c908ee11d8c4b167a0c5463a533b839a4cec8c7423b847634c418b8b6c84770c4411d55758dda1b846e65569ab322deaa0fc1ab283d559e33d84829fd71b447f550f9a1f20c8a9a7ce2508b1435e12e9531129103b6076934e99bb0b0c66e4e979d2e22ba864c0e70239261e86b8987084a4322ab0c6230cb943e616d90f89f573d047da83d11f5554de0f88356aa2b5454a9b554f9cc20f0a2e9c5d3269911ee23d92eeaa6f2a6416a8c4a8eb31d6492c51aba1fa1724078c0f101da46ac12c55339cc20f22a93c2b7156d549616782c9056e2aaaa90c6f30cbd5236a468fb298bf313c16a8a9a97032b8c62f810317015476015923924ea142c3315515859e0b2456752778dee49daa88d5310b8539862af8e60aa1f32043878c4e8ac3157c2b08e4a882f11ac20b541183aa488a2cac149039a54922bac95728223122114c5950aea08a2761cec305c9543634d94a8aa1723fc759550985920b3c56950f9858a2a427e8d0f91eb53d167a280071fa1541e4548f4aa9eb14ec29c8d56a58f1adc96354e985aa0af455c4fb9aa920f1c1e2867f1cb53dee7bd81731f71)))) (q (q (ReplayFast.packedGroup 6 0x5b1e36786a0acb314e46bc4e8790fe3a1aa02c87f280a072450f4d3b85fa06b40d5912d03ca34ecb63804eac530704b145583a12640dc1368fa2aaaf22b4a1182b0a8b709b442d540590fe3a1c56c448f943a287c2478a249fe33fc4aab4f67acb252a45c84ecb9d963d9a7fdcf331ff60814872521da03e01f47ba5049a43a423c86d9049203a248c86c53159e4a3c6c1e88ecc88934c3c2244e89891e3a2469e4fcda80a4b647e68d24928f251c252945a9f9b4c54a024e8783a23a1a658d58319613e1e7c3826d1f993e1613582751f093d264f2870f13dd3b2e76582051e9131de64185f318ed45ce1a590aaa22344445304421884241a26dac4c50992132c6da4e9d9d3a45cab77c4a9094e28f2b76c9c7138212944e556d18c465b8ab56c5f712090a5e0948296ac171b7c34955eb83ea22eaa2dc947091a353a36bd6d118a9125636b8494a6bf07e4af7868526bd4c7e75a92eb280a516c98f54b983a24f32a28c4cd0a5219ea63acc75190232442558c6e98eb514463484a118e9514624f84a5190d500649d805d14212a7eb0595ea81ef08ac07b8a9ea70343ac0434dc7891a12946e346d78dae5142927c6ed249d164e2c996aca4ef16cc9f0432b865649da981c4891071467e37692c89be317246f847f5898e1fd247bc34b11ed37f69c08dfc888704e4221489f84da227a7f6c32726053a9e379919e8d2b0c4c34a4bb1a9723a9a24ad401176212527d3c5790af61d4a3c4c24f0c560abc45c87889cef39dc7d382031fd9165637485948d7b0b6c35e567f835606ccb3f4f3f9f3205e40bb8f3eadd357141038fa6adcf235c0c556e58e1e2a827cccf9920be05d47ac566781ca114212bc0e904ad183689f845884af1834b338256adc73f241564dcb9a86150c6e5559f872a1aa2a54c1cd2951492e925898699133224acf8c809b7743bc87d8dbb03155b7e27886272a595b6600981fcadaf379c2a18d56adab075c90d56d38a8634ba903c6c1240d5b460e889e49a070e5c1f445e39a062e9c6a18dcb0bc6365a9cdd39b17e55b3e25396cea05f165c1fc502ba0ba41e4135902e84e709cc815559584b64d9c12c5581816a08f22cfc6e70b3d133e01784ce9f3b41e482e82751f39553602e92baa8a35534a284a11ab2a5604508830713955b3658e8a6f062a2b6ab65c57d0afe2a02043c15d010d5b2600683c89c0b38141fd56c784a634ec0fa84fa87270e4c1cf930e9c0b0e4c70253ef801e4f9e9f384f127dd5b165fa92d71a715b0e2128fa288f710f421d847aab070cb412b4d6f9ada14dc6b754e9a9d207eaa28cda70936378a850c00b2471415608a88ab2d4939ae46490ea9a2b1adca284cfda26e42847df826920a92ef60eb821696cf34545de830d16cd2d8e5b1830b2b052ed67358bb5094612bc6f54b9799fa2e5a89bd13704ea09b481c51379f2a09ac7d24ee9801a07a231bc6e90c6d047e89b84cf1dd2047a9ffc12b2bad4ec6b52894ca38b14942284c3d85324ec23dbc7b71895124e61e8c49060e2cea1e7c3cf09264712974d2e927fd5b066278ce306162dc2a11ca5f053e508ab5ec05d15115996276817b0b9e261aa7cd4f907f143ae0d681a503092b2e1f383ae9123262408e88ad01d20ac242fc29b053a599444d81bc837343ac1828313159505ee0bd81b91122217a0bdc89102f606e25cbcb97061a2d7a47ac2fd035623d2538cb1f095229c267ec317061633f2b5dd0b90dc61bb46f640bb816e02eab5ccc4b16da0c2c6704b5d860a2d72b5bc23505d903b607687b8ad6b345c1888b7ea6d74dac17556af865608b4a8856ad86f618a22c3ce570b0d5aae23781bcad530cbc111829f2d4b060c0c081bcad3b0b8422e5699881648fc89c4989801a262267dccfb172a0c3c6d6567f810e22aab3ccadd163e0c545385671ab8a3fb41028fa6a8e351c411e56699536313c47e8c80accf174499754b9a972127c2458d28accb06f417d94ee8efb2e945b889c30efa2e62b2fc8ad056156f621c95bcacab19dcb554e978d963a5ab17cec90479589e54f823cab8f017457e51c38b96470a66accd5219509ee13d8074ab3f31fc2468c689a0b589c6a283051a09335666a90d099133224636848b18dd310e6218d0fab8e0c4c1828d0ea4d349a4ab251c5879e567c8e24ae395c6017451455e3abc634faa51ca93154e0c2454a4c43988631522e7d4152ae648bc17e85cf2945588e67b8d9d060a23aaa5cd4b91a55566629b85a097df2fbcb118d32895b14dc8af4493a38a124c2568baea62b127c98a53b582c259fa23fc05d08fd12565db8495175d2c962a18d408e8f14dc3a340cda76a0332128c25304a22c92a26c12916ad44c689883f89d6b513475a49718cf225c2a38cec907f1322624f849319114f861d49496819b07e477280cd0da54f7e04980c6a6e331d459e830f187d49a693485a0a47f55cca0a914ca42350542604b63976e0c345b152078d921b4436a87d681e303c412d51c9846a01ca898cec90e2a1aa266ac41f21812da65b48e3c94a333546118a5122b9359e6b39130a1070b5c538507d827618b423d934c9c3b34ac70e8b9096032c0469b82db2b3141ee79283d31d9940f6184927a9f4f436c9038fb29de3080c1038ef09f2319ec2434f6d9e823db47bb4f3da5d65a946d34f0d8782007a775c6e928e2) (ReplayFast.packedGroup 6 0x2ec24480f91876564c1449627119e07ac09188251c6e41bcae095d71d1b2b7429b8ada9c6f21fc2a190e30f261cec3bc92d115664d4c58b4e29959e314e2a18af498775b84421823c986f060c0c084b70226045401d8e21289e23541f683c3008e116408a82892cfe233a023c3af036a011c043801e977b1174034c3f307f6035403491792bfa42b41ef892480d3596483b406783aa01a40338216919f1a9cb5290f12d8d210e354884290f7032422f940483ff21fc1a041a78d8221ea01dc5070075013e62a8c3b0dae314c6b08c50807716cc01d80d524ce4ce4b878072807716cc01d88cf009d00ee01d85b32472002c006800f03fe069c467c51b223907fe0ff81af835e52420ffc5b31a261944b7085f50c7e063434d869d1c52507c1d384cd11724a440ec95952e0d069e0d386f310f6507c87594e10b6607fc1d482e7290507fe37986612712545c7079533119e0fa41f941a7831a1224a0f90eb29c20e9c2d983370a9606a4a8983c90a32106c1f4845108b2228c1fc8235124a4704883404f8076507ca7083a70b66078c027957304f25b840d383370a96475c7fc8519104a114422c906a834f53840279573283e3844b8786b30d9207fa027c5b3009e475c28e8e36809f0634a0f90eb0b66013c5de88d7042e51bc0d38c3705163a349b5854a9d1b5c3c1fd4c378d3a1a6c2fe88e30a9500ee1d385b30d0e05bc8c6802f24760134089827f04c25b8435395172e1a25542a682e70aa252ccace850f0a3657c431786b308ae10bc68694812c4e03041f983d91d1a20b461b803b1e4a08047f9403b8a0221642dd85eb102e1d6c381803b210a404c9c78f68986f3c9c86e90931eee4134810802305e230da746d07320e24024834902d20b214042ac8e8cae1f233c708570d8b660e9c91d804d04fe5b841d486b3066e475cace882520d5512634e869b0b865122776c231252100ee1b8803900763bb2a11d4231dc95c1e798906a9c03257c2858e00a90b2794a42899eadf30c8c6a1810915b95ad68fb81bcad571a9c352895f0a1622bab26c2890d4d5856017811ca8bf194ca2f4f07a7222014b4b4eff9e0a3bfc3468f06981b15f42bf8c0c90bf46ec66a40f190be03c2a01c4eb09ce500a92ec15324b94bbe23692eeaba708e403943b3876649c2a9ec5372c6d4c961c583fa927b1b8c992893ca4df1fac0cd926e962716ec06d8b12aa574cd4992c19b2649546e16a8340a9f7114ca2d4131a3720b0c098547b8256574aa35c6e10ad64d5aa2dc2e1064149f60e4805f0dd60b64b26927ca4c7573c3cb872b0f7651ec06452598dda498c92c522b839a48ac0a3521fa43e07ea9ecc2e106614d2615585c909f54c7e9069600a61b20b44609514a197233c70750498ab2084a7b2cf43167d3cc6b0a91c09e5b3a84a894da1859e4d2269dcd3b1a56072c57a4d3b83a64c32686c6211b412c9686594fb219d0fd62f0951b29ad0fce1f9823907e9264e2d98966931b26345b4489b84da51aa443ca5f110d1d6638a8ee5035658b20adc45d2a56116200ec279003a08d4175946f02c2053ca0f90eb031a1224a08822f03aa0acc11c80c103c6079410b889b0322513c0ad8f6503d6522c0fa83e91cfe22bc36e856309f63e941fe89931f564c540128b250e1e134c97087e50eb234ea592c239018234343ac8f2d18411d6629b82090eb25be24c9c23913261c3c2698ce11a5254f43f2415b82b645ec1f693d89327367c6d196f119ee19c423387d58faa202a44dd2e50039178e22e8f30803b09e406b80d1045e0074a27899305ba0acc11c81e311361a9caf2931f072a522c8a384bb0d820ac47e4846b1146178c86690490a6e2c948c3531f8d4e0ebc22c84bb02765aac9a64d3ba2ee2fc47388d3491370074a27899305ba0acc44d839509864c7c865489b83c6264c16e82b3047234ec261889b263e423285ed70321ba42f47da904b203e0d342ae82f1113d007611a9691045e0acc1758279003a4f6611c845b2cb2433200ec01d2916102a7d2c6c127b13c8e0118f229ef707540c58113022a02ba7b2cfeb05613d0e7b28f431ef53d967d28f6502ea426a4b8c6f32a2e25c4707537186f24dc26cdc4491b354dc645580b0a3ef10f473951c7972e4dc28d1c1731ee938a63278d138352468a057c0af2d49056e0b0815b21ee38a427a91f699bf1aac8ac82751f552ea6355945b1f552d763318d130c15226e3538ba88927124c66f831116b911f68fa90be810b021423e889a9957471c16482b71955574633c8e0e9c97196432383e91c960214b83548d88ea12ea9a0d6b518b92ea69a0948d175135beae88d6e9c4b389489f4de58d3a1a6c44d4509892e37921aec50906b93ff604283c688fb11f41e44ef19de23cdc1008ffc92bf139c4af570788fa54cab82c6770909174e2e9913ea6173aec9854ead844a3ab2903d20708a142a613690a8ae075c0c86d850121b15c0e27e84ff21b95c06b808fb499bf337c5b554f5a25a53d2b80c27521b95bfe84e8d78a57b11cc95e4fe1a1463c541028fe0a227444c7b996fd87a242ea8acd1592121434e7b990d907a6434ab7cd0d91ee61eac85d56f598ae1c3c64656f19b4a49646c356d78cae1542b2cd6590a864ebaa7ac25309f54ebea7a93aeacb34274b2c96d6a13b14ec29b8d769fbf427478982051fbd)) (q (ReplayFast.packedGroup 6 0x2e5406483070c22049416f91bf056633b441e80631bde04145c540c98c22049416f80c8824b41348df883d172a04942eb8b8b277e0b645a7483d8dd6161216cd04d2bfa2e547ce8e450c222e2c08291bf0c02175c0e0832f0b0a0c1c37595c3278233e467a86f5118618b489f813b293e133436d824d0cee473499f9206824b2e542c283071f3a39143538489209a46fc0928a0919c20b643758b95038201741a087970fda1cac41e8cf904621f645ee483da46233da092c239045e413467c91bf19c20b643758b9503822f741a087930f1e1de48bb883d024a2d3a835c5fd21963882826cb9507de07045c58e1d0de247cc3f887992a352e567ce8e45209a2e5459e8610a09b29945b688fd172140d63a58a64a0575c3caf64d09891248ca5afc06303961bbc29c95fb2a352cf62fe86dd8de64c5a308d6b90c222d7c1828b3c8c230c1c1888c3e824b34ec70e8f9d1c8a4c5c37986a7091246fc26b87e910461bd467c86dd1716049415994670e1e42fc5b68acf0d724a54a168063142a345c1f68127a4b2348a092cf9d1c8a1a9c24491bf09ae1fc43cc87e722e21f943bf87e910461cec092963314ca0c1c55f4125a37e3e7472286a709122e2c4908ce116da2b3c0a881052b5a1af4a3395fd2886592491592950d6a349c093812500b644fc68493588b0b0fbc064c0c9237d0fbe7ce8e4516da1bcc670830b189617f498b40c996da338470e861104722854374830b1896071c1188be5014e3e8468b83eb1a461614064817924661f943f591770e5220ac06581eb23360804102914f07dd3e8637480612645032605380c90e521faca3f8ace8e8f4bf4a4f461199f23874374862f123e2db44908f9d28ce3e848158acf2bfa51fc3a387e90fca140441187b5217e184c30891450aae2e2c91692950336018c9448d1707da348a815cfa10bae18bca338cf91c3a247c4908f9d1c8a28543538489285a2c142bc857b0a0245142ed8b8a9f4318bca338e1d0c5e2b3cafe96189f3b3e74aaf8b6c9f3b0c54b4d4f8fa34e46a4a854ca99952446a721cfc91fd60aba71bd44f202930ee28383a912a930de142807492d315448fd821e91b30e541c248b185be090a41fd0a125211e1ea27821e8ebf513c826439b8a0e146c1cd940a8d8f25e419843778a06193ca249680863b4e3c178875f0f0e0c72033d533003225a2023d44f008e06bc03383770d8e587c87a84b70d361a74ac9850b01c213341f89251031d1b1ea2781af20e2011c0d78067289e00ec83784fd0d0e1b1cb4b90088d8f513c7ad816f10061c7c80493852722008c7854377835e4f2a033c1af279600ec0d3952108b2019c363804706ee056c0d181b30272507c3c2802f11610dde02381af06ee452441f88d9169709cc494cf8f206a3e8246cc04700ce1bd401d81af0d4e069ca90832309125b84a27803b28965bd241fc02f192d0dde01d81a72a42117422c915b072a3892033c03b034e548403386a10ce619e40d7804706ee236441f845c91b340aca298f9c907f11641ca8e4286ef019c01d81a72a421a9c24481af008e5b84a27916d21ea41aca6d8259872a1172033c6a106ee5b843538489035e513c33a915b008e07543c283c921ea00ec0d395210cf219cc12c916d2056117422c822f24423a5c0f3967f00ce325c0ad406780ce38da3c2c98923e10dde350867522b6545c0d780472dc2513c01d83770f0a07a4b6490f48f0b139c87a83c90f0a24b49108c3a86ef1a8433c867304b219d40d395210d4e1224a8b916d2056117422c837709ce20fc910823d1087515c10f483f846244c43c2c83f2db20f221bbc6a10cea39fc74b837703d24884b648842835f06bc02396e1185915561ef83ae841f53e41fd41af808e5b848e0803b0de6188c32f81af0d3646340c641af80761bcc311865f0bea17ec8b1832f008e133445c88bd2bee06bc642820f048650ec00a95c8841f0a8cb71802f283d06be0ec8943283e00bc4944047adc2513c01d868702de09847108047169612dc61b828b035e083c412828d227e588484590c1208a091c3b68785063a0bc480c420fa79606be5a58047186e0a2c34d869d0bf2079401d8e2104c25b84a27868702de116489f8825035e2364369926b09f608542aa9009205a4164178831d041e1d6c3c141af808e06ba46ccb4b0076388422c8047186e0a2c34d869d03c641dc46c84cd087603da83bc03b1c425b8422c845d008e078ca2794571c6f087c11e81d523e24dc410b4c3b843e08f261bcb4b096e55cc61b8281008e00ec71081a72796507c0ad4c37969612dcab9804700763884b70944f104a580414088a308ba0e549a74b4b831a011eb26804709de13a45a5918d2c392ef606a88ce969704540898b4b003e00eca2796e11c42060c5de8047030212dc33a84e909de0a24a8b8e7f0ac643b41e283ed28e12d2e01d944f2dc23884023867509de004c144827f2a2e069c2b183bf07f2035411781fb2a5a20947c040478306060408a803b1c425b84a2780470472555411895f1119e087c0f5962516963b949a68459215a0ebc8bc906a919f568ca2b81b4808f00ec71096e1289e2ef402380d5075606d4ad140478076513cb708e2103062ef40c08113022a30dc1fc80bb119e0ebc1ef8046919f12dc01d944f2dc238845de839508b2389408a811307f2) (q (ReplayFast.packedGroup 6 0x513c6cc908b02ea42340b78f551dee451a809c687289e32946cc817527764232801c3a91316289a7abd44f21213d5632d908a9def16bc4b34e3f8ab2403a6ccd44f1ec5262e11c85510039216623c8859289e3c9242cd44f08f23c4426f8479194a098442c868d289e3b340b9831d1ded216623c8287289e3c9a40dd44f2b891cce01381731625137e23c827909be513c78044dfa89e329401284df04f20a1c3af9037103605cc7a944df89be09e48298e3f2095137e13c84df289e412a26fd44f04f211e47808279050e11e46528285004a038426f862f003a411413c82870ebe36646528859208620647a944df84f23294143875f131636640128479050a411426f842320861ccc42ccd99131609e4143875f10b2451c25d85b5068a11ac1fd83f92b3e08f242cc16f10371a342808f5310b23c1c80147338ebe038400e86590c8e3b748208f5310b2027226fc279050e1d7c6cc868d194a098426f881b1ea621643994d9984f2513c81b498b84f2262c81b82791c9e40e24c5c2791316366413c9053000e3d5a6ccce4f2096393c42c498b84f2262ca279046931709e4143875f0d4e3294212868f1b31201620b80192ce91cd69e7889a813b155c03f918b100a0272289c5bb1ea90e1606d81e10ee600244c58039051a1c548424097a1220a1c8498279206e16ec0f08557069a445c8a285130a220f647ee83852109014e39a8721021a002402980969f63009c7d850119e263cd43468f329f6300947664fa99eda05cc93990929f1b08ac11e4f8983ae06127c1cea914b13dfe376935c9ed314048484835ab721ae4a214319a7a20c622c2d0b1202616147b44479a89e3e24a2b802b050e0a147bf80d5114606d4198806b125a473c1a1883508f24b6c1e44f7f9f063d8c7c19457213e09e4a2b8f7f1f0640dc80885bb194a036c28080d500fa156465280271f193e0e7bf9457194a09e41308f830a021a347d489231eae009c0b980071e0d3ea67a8868d0a02009c0b98b1320053e0ea2b90251efe515c652827904c23dd4829811182e6009c06d85bb05e246240884f7f84f2515c652828704c21d7c06d90931efe40a47c182f1004e05cc088872f0eb61dac27091ae9eff40847bf80db004e05cc9c792f302213e26a2b8ca504f20a1c7c44f8d8086477484282331fb93e26845904521a242dc49c90189e8351a451c40438056010c8a048f582c623d2473c8e7137d3b76235959300cd390610a81f8994b513c1428ca51f6938c62358e30994b0a14652944f1e8132966528e4f050a39047d982791f2632949449261050e33d48f9850128ae3b747c48fa9069614447c681e10ab248f49c74f8987be0e541c282051f11390693b8ca5a4de513c93091f3050e0a1467a827904c21a3492e8f8d07a60c744918fb102de3904652526f850a09e49375289850e0a1467a82790b7649bea278f92a4bb49747c95261850a513c1438cf523e609e47c982611f5649768fe8f8ca457141c27c51fd8d1a14042ac96970ffe35a63ad876b0b7635a28f9c2851f47513c7d14ed7840a3b5a8dfc0d51259468e14f8ee4a0e705840c24dc7a8fe1fa441186e92986185ca5a9344927f371c49f4ff5a0e6080c7fa519f99720ae46774f3989863ce28cdd6831d3546462bf8220a2e7098403a483b8dce20ea8a7c2df03b1450e45786a4821f036c2dd810e9ef33de41e8944f1ee544c625b9572927309d406d85bb12713de67bc944f2df944762d683fa9f3f050452d4887a7e6130c34e869b27ea133224bc49724b91b5636a88868c4f189cab54dc7893e371a223c4a11f3d0a76368829c808b011422341af856606ba05bc0b72c75058e0b193268603059c18050f19d0e5012876c1c72c51438e1a69172a18307448cf50a1a2aa438a483c503120d3fa6a9391b8865f0cbca9b4df18a0637c2495c92b1fd10cb619691fca0ef1bd4b0d506586664bb23fac6e30fe91c4e1678712a09b08dcb57457188a615c2666cccd129d1d263f291770fe20ca43a4822102464b8a7cfc1cd25953e669379334816304e40584f5f9ab212a45bc4f3f9e7e3e647af81731f3d3efea8a95fd1db220b24bec1cb062249844be4fb78196464448a4f9d85c608f279ecf3d0dd21bac68d4f3d9af21bc468f487b83a24abc43d4e459e7a3ad270ece1d0dde1b946d54e1d9a5a1b846984cf599ea3eda67cc39507be0fca67bc3d1228533d6b48839f1f7d33ce01c93a506dd22ce2c588b299e353dc9fc83e90d9259ea0dcc1b9294533b62e391f6817302e41554cdd826e0aa2658d07320da107c8344c47988e0bf258fd1d7066e567255ccab919ba2c7a55cc2db058a2ae2133d059206e099c849437f86fe419482f868b20c5311e19681a1035a057c2674bdd948a480c50c425782be095c17e4b95a18e43742118fb4971716e447b45cda3463ed2078c5cd01e12d3e03e802701b605ccb4a93b89187127c9ca483d907a0b5416d8ce8907b2b2416b8aba8c2345bca1d952c8bdf093cb6f45858d1a0c72214c50712a90fbe10a81fa853b1b0414e8cb085b31bec1708c46824b16e42f740c9972a0324183858481932afc09282b3172a03245a782eb02520fbc1838e1d0de248b467940c98c22049416f91bf01920b6470e8b95060e20f409282b31186282411c8cf908520fb467848c380ba37bc0bb870e85b3) (ReplayFast.packedGroup 6 0x10e421f837b02ea11740bb83f10d3612e42858f9082ef027c70986cf008e4fea0bacde527f9044634d869d0da5043628e8f60811b1bbc94c4037800a4672012c01d000a43640128037011a24c44bc86c705ca3c9414c8232811b3dd480f9091000a009401b8111011a412c8a6809d21ba431c7da816f03be01f4013913b04be1cc401a871d012a030471980551e490236088901f2122001417888db2122407c178803702de00947da8f75011a0434792805d00ae2d3a086c0251f6a036c848901f05e200dc0b794250662437419985bb0631023606d8f7500fa009c086872f0eb61dac2708212806f02340888036813b001404e4111804a3ed4848800504d25c04825809da716003ca1d4037806e3c9404680052122407c012801d21b2173459b80cf05e208148258ff3045e30f201bc08d000a424480f80251f6a077c070942500560cc4b808235068601ac8e7892d12e63dd490e85cd006a05b4013803708de097a046c0052122407c0128fb503be0384a0a809d284a00ac19890dd2e0202341168ebb046a08dc1a1806b12e63dd490e85cd006a053c013803716822c845a48b4502ee122434492490faa4de204ec025212217340888fb5000a433c04e865304ea023459f4111a19e00140128f251f6a424404e827505da08d484885cd019f296c02e89b6813b43748d093d6811b173c5ca4025800a01d40468005230253b4017901f03be42440b78025209624c41788f75243a236c2dd8a93192e431c0718e3906321dc419983311e4a008c02b870c804b00148c084eb005e038400e90d90cfa500c87f815f1fe60a6c012408d800a4604a7684eb005e4244070801d21b209ac825867d280643fc7f9829b04f6057c012c2051e4a033c010c331068625ca00ec005233a0094026801d031a008401bd0d52122437435397010d1e2d22010c005233a407c026801d031a42447ba80e124ce3c940ba80252472008400585070ca22594b5b808d1fe6412c01b80db04d222644db969500ba1cbc086401d800a4674070809d000a467402690912e0243747ba8175004a48e4010800f0016499c80f921d04f2412c088801d29e2196c8674279a03e077c84897011e4a4f9c7f98037247e097e8638b9502ef0d3c06e93a0811b001491c800f053a141c328808d2876097cb5b95bb293246d433381ad1f1902762d9809c82eb01340ba409d8a0e0014328809c804b01340128175a4ee3ef2012d2770049043e513806100c6268a04ed2250db20cdca24408d853a172412f869d0d36133445b90c2804b3df40b9909e800b513c002810f24ee433a00ed01f05e21cd2002d44f021e00942cd93e1011a329413084df003a043c28380250b36001480c409787523a52002c68d0a0216ec1788559113635a43b688170eba17ac824862f000a152c287889e804b023400e84df04c200942ac8d69012d0096a278261194a137c42c8025003a02340ba901b1ea2206404e9017202a11ac25d846b021e00ec25c41758d1a140421281771625043e26f808d003a3294130944f021e3dd40ba8111203d05d60878ca509be216400e808d289e0a1c8678279050a2e5418e90b1087205d218ed21d21b2433c01280db03c20d2c679842f02eb2e5472c845921b205d4858851101c219643238edd217908ce1028ff282eb10e41ca8456821f513c26f808d003a3294130810f1ede1a340b9831d2031043e00e808d0d1a513c26f8ca504c2043c7b98173063a4072087c01d011a1a34143944f2e06137c42c8ca5050a09840878f5102ea248c1788f6b084a3db439a8e311ee105d649c8f50821f1a3401280db02e62064399831d084a405c80d810f202a02761e8809c821f16ec0f0846b021e16140ba842f082e105400c84f5079105d6288834b19e60dbc03b87070fe60f22087c4391009025e3ff966c811b0234143944f21b9023604b944f011a0074652885909be0a1c7bb8cf9004a036c0f0902121660bc42ac807d235e0d2c01c92f0812f0a1ca2786ab1eee0a1ca27801d194a216401284df02e63a0c810408d850e513c868401da89e00741439092803b11e4a27801d011a025c00b408d803a0e2c65284df10b23664a278f691eae16ec01280db03c2014c1cd908f19f20fcc84383d9069a155c03f93e925ee1ec41c28fdc80a7513c845401da89e00748478053289e422c65284df10b23664a278f691eae421400e908f0a0e16ec01280db0cb6403c2ac807d04663f741d491fa80a70e6c845401d803a329426f88591b32513c7ab85bb01b607848458f69004a0984046914b210e0d342ab807f25ee014c7ee87b10ea24fa428883d911b24212046cf69004a023467c9084811b0d2c01c851116a2403a00ecca509be21646cc944f1ed23d5c2dd802501b6078400e914b011a043c847908b19f242141a580390a221c3471f874e821f513c04bd27721150076a27847910b20384143828521160074847865b20050076809944f1ed2137c2dd8261194a007408285f1102e422c65284df10b23664a27802501b6025c8438cf9210a0d2c01c9695201d025e26f8d99289e3da47ab85bb03c20d342ab80970ea60e542889084803b404ca278261194a11e426f88591b323da47ab8175211a05bc0708025050e0a14087908b1f523bdc8a386bf0cb2130c25d91ef003a11ac1fc908707b2445a77bc287194a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161a01acb1f045e06bc0ea82390566079401a817723ae06ac121827f25c900d60ea88d503c62c7c117948b035e03040b782472bfa16f476a828d0546092c13f81bd031a085c0b08489006a104c79d90271f8a0504011807d012a1c6c38b8065289e388a209c2390b7e14dc29c917907da2c04970881122c90a36498883d051a081c78c8f0505e23bf2146d0a720ae409a123c1d511aa078c159822f0bde098458f948b035e03040b7862f0c46513c209838b075e561c58992e504fe0a24121952d2da24f4cb8190fb0a1e01dc1238f25040e4362123c2471d9a081c7b94247851a0acc12382070a7a1dac78e453d8e321ff4000853d0ad61612123c2470e323c8c04a42478ed6301c81182472009301e3b5875b03be1564603834f048e1d4c2dc875e980f42649c7905088270acc46a822f163e522c0d784130cc62ff68c692e480ff01f403f8e3697d34c541038bc48827075422b8e25269a104c0b08818963f08e40ea8be90566141c5fe91c1066e2c7c0f1827f23e251da5f4c1af05663bcc2de81d917fa06cc5f445bd847216fcafe856b2d4616f25fec1d91286507c5fbc27f23012fa60ea82b309d607942858f312382382c9978b40969b2bac16a8d20906f20dc5a0493b927641945a64bdf847257a411c82d5057a2ad25eac2f1000d2f167bc90d8887f10fc3034b2b9a0a313c6208309190d2a0e3fb953507b9275e27891d489032a0c6038be9180e2a0c60b8bdf13ae54241618bc517aa188c2408ed893af305460b8bdf1832304c3768c0705665b845958ef713ae2a0c8358bf72562024c5fe4c19980e3dc45414bdf982e1bec60382b31c2e30645418c17165654241618bc517aa0ae45ef8c1308ca08fc48d4f71859e2f125f4c2d517d1301e6098f7117d23bdc4eb8a83180e2fdc607963d1eed30461958e24981f017c0e487e90fd61cec394814b03361db2603cbfd1ee22fa47bd8b2b1eee304c60b8f7117d21bec77b8f8f1832458c608848d15065b841708bd50252275c02e86ed0c4a4ceca3680a901f2303c603941f27a93e3e6098ef713ae2a0c0e48c170dc6129491987e90fd61cec394805d28da45ac0658c0f180e066c7bed3d5028603e4a0f4f7b9dee275c6098f7117d22a0c7bd805d27bd3dee5418ef713ae129c0e487290fd6463c7bbc2371829305e60b8be9046e3dda60bcc13150623f460b4f77982a305c54182db18263bdc4eb963d0fd6203c3f48823182e14dc41d8f758d7242fa77bc22f1dee2a0c16a8f718a86304a7b7ce2508ad3db6583968b17453da66c98fe315dd3d862a18dc89ebb2c247abcfe31b913d560e981cb160d3d469aa8b069e4f133433b8a5a9e03320c8978dce9def08d41178be89dcb35145698d3f039a23a469248e38c42165c8ba83730d5204d4471968c887f344c37a843e8a13373c2848bb88a534b7c29491429dbb054417a4eb3a2a20bd40a88ba08b8308dc1fd43198b820c62070c0e11db93ab607091a2910f0384443498b81c2262a010c0e1004133b60708cec916703844594e8381c2432273ac0e123a532a60708ca89c0303847004e7381c24bba730c0e12891396e070942286ef03841bb4e5981c23e3a033c0e100cd392e0708f7a92e303844b840f181c203c23acc0e10eb102be07080ae9c7f03847254e3981c247da267c0e1099d38ce0708eac9c6303849594de581c25b5a6ccc0e12aad35a60709450998b03849af447b81c211ea652c0e129d131de0709054987b03848e14bcf81c24ec25cac0e120f92d4607095bc969f0384b52411f81c2047a076c0e101d924ae070892a8b0f03842c34b4981c233125a2c0e12c1d241e070890696830384a774b3781c254ca2b0c0e10ac12c4e0708e729527038486b4a5f81c2398252dc0e12a9d289e070951092e703847dc496f81c255e23ebc0e10fad0e1e070838692a703847ae495181c23aca4a4c0e11cb524e60708ee4925b038452f492381c225ca28fc0e10a3d1206070848087e303841f848e381c225ba46dc0e112a51ee607087b8880f0384203489f81c2254244dc0e11291170e07085c29133038447140ef81c203ba36dc0e10db5195e07086568d9b038436646c581c21b12073c0e101cd133607084cc837b03840de411781aa045a42cc0e11ce9206607096b4900b08fc2eb87f381f2137a3f1d1bb0b970384a9885ca8fab038486b80190fc51e6e1858fa28ee30c8c63b89ec8edb07249604505839614123aec1cf0afa02a493187f68e6b1494af54733a7260c3c1ab473181c24edc05f90c88e5f09a41358cf48e3b16e42dd90428db3017456746cf838252ea363c1cd03822e42347c1cd039228da344c5d709bd0cf619e879b1b4518de2fc860109f517c6121965a8b9b05bc2e68aef2aee2a622e6c103020a31a212ac00f04aa4f4a1c0c3df070116662e393d68b0b3c9c78085bb051a3c743b588170bd618bca6d44e1800a500c0f444df800a0a2a23cc00524e910fe0709296885f0ea41fd439b84722c7c412438587c20fca1bdc22525210c76553831514b50a766928d450ad63502143c5ad0b310a161d695f884f316348174175887233e40ba8e0b2a424fea0dacbcf25a1038613c81b52242038213cc03301c106d6070839f0369097e062957f222108ce30b8636842700141724177a73a55a20bac39508ae0e541f983e519f2) (ReplayFast.packedGroup 6 0x24c5304099807a00fc5e7407f818201fc04c459b887a115a28bc5170472402a2c2d68d0b8e53322b7c65f1c1614f6311926a8a2b303c26a450f8b5a1332272d5630c751376b7696ef2b22294a265d57311f11326374805d05b654aa1e5c6f30866483a13ec10306223e8a0b3c23504fa0bb413e85fb26fe09f42e485fb0c860b9414c86532d321324379843309960cc4a1d8679060650542668167117a0f2c0f4800b235a5364856892500ea35747328c5d1abe4d044758ae08997194417644c984fa4672263c50311321532262c6d303f512d628584b487930f2449244b588661724140860889670a9429281fd002a1ee2239c0a710f5112e1be837907e5061e0068186886732142198046887317f49c244338c8617d42fd85fd0de610e445c822d099a1b34172869b03e210ca21cd18d289e194c32886430bea17ec2fe818d21d6507c34d8949118a22dc1fc823503aa035417283f328ba46b490a8b41056110ce0c690fb288e0ac2000c0010e91107e000952e881b00043a1437780024dda0cfc001033d0dc6000871086df17e430088bc86b710cc9e9434fad86424a0cec6ed298e54ea0cac1951af62e0c2578d6a832b52bc8f48d70831f140c2e184fa826b193c4b4409788761332018d34d11b244e2000c001012e00c41c596828003063c74c8097026a1aec0ca819d0d623a941e98e7902f21a441ad87e10fbe1c844008001259e13720c7cea5026a025c0c7834f04720e2c018836f1bee5094b358e691c8e16cc1018e9e86df00c41c5836f1d3e16a42d785c31d2a0ddc277926c86df0e3474a8cf91d090d3e2cd84cb1d16107c9f485570f3a1ffc2d98e9f09fa15ba0c7c097031e0e2c1f9418f812e04d4265818f01820d3c74580d51bee008c3d5434f871600c41f08e9508ba0fc434d9242831f4c9404bc13500620d3ca27837106de103404b84390756114c1d48df71d3e081c734850b000a1664a0f9251031e562221cd44f1d29025e09a834f289e0dc471384cb098a10e46c384c5099628fc2638db712b2256c01384c901163a941e9841f1d3211ac74880dd1d2a025c1d583951d3e37dc6798e84887304d41a7944f06e20dbc20684c7098a132c6db816128dd103671384cb098a10e42068b9a8873131421c840d172110e61f58031098e13142068baf17663a941e9841f0ad63a641f083bb08e22edc34e850b0fad0dbe1b88135099213141b78bad1b6a0fb46ce809314950dbe1b8944f06de131c26484c51baa36d425b83eb1b3a3764b3b8dd686df513c1a7836f1d310dc626484c51aea0dc4262944f069e389c09a8b83081b05cc73c4371869e513c71384c51ad63a5422e8031098a194c5728e6902123184b25804126a10dbe244818c86b7131c26281790d2212d21a7d18d0061077e1d48eb8826b00c47069683073e3852018d44f1c1a0d6c1b880310a1e16dc28081df098e13242628e8b0a2a3a441a785b9081a1f143df87c30ec61c1c1f983df1d0a10e4723813512fe3754729934d0ab251942728215278504d61b88e8b03be143c2db85151d220fcc1ef8e8507c20f8c018840d0f821f742598e990f7e1c1c26484c508e60ef409a91031b7e4d341b781a3110e112a1b7c4391c8e132449681bd2cb622ac74f802b06de37da09ac4c50269145601885b70a2a3a641e985848a2b0dc47458031098e13142358dc286e300c42db83d10b0904d66e6868d1cf100c601881df2d223a52018c50f0b6e14040ef84cb06b60dc4018853d1d22108c71381350a2a0fcc26384c507c2369c6cf9103110d04d62db850f0a02077c1f9853d083e33e41f0845708ba4fd44438451026a39e49a6841f098e131472985bd1bc61c0e1de802f1a1916f626384c50de612dc64287b917aa341a29ec4c7098a14f420f846b068e12e425d800722a6394c68382f11cf114f626585bd0a2b445c745443989961324a52403186b600c474c441f87a23a2a1b8c50f0b6e1a3473c835b83be5a42018c50f03be107c212803106e23a441ad8e2e806338d40188e9486e316dc1e9850f03be0dc4b4884c9098a3a1421c8d9c86e30f4c34584cb098e1314b488e270a7a12d43ed87030f3a0dc49f48e8a86e303ac1b894571bed0dc601c84cb09924fc41b88e9f0a2a391c21485a90b5e24aa2dbc1df2d223a920efc1df1d4a0e7c75e41df83be0e841cf83a30b6d12ce1e984b28b6f3adc6fd8207006e39ba0efc0971d3e077c6fb83ab1d29077e011850f0a020e2c265871b1d0a0d2c8cc8511040e00e43d28e690ec6001473c8e53271e077c2ac807d271a397c47b800905de16dc06c825c8e370e5474a4717919e47422dec4c7098a11ac6cf4585898a364a237c46f103114f60bc8e788a1f513c7554413845a4882146cc2d04864702032c95d00ca515c123d0cd04063fba10bc2b32bfa20b4311964682ef05dc16d961082ef330c57c4065874601cc01ac0d503aa00d4117823500ca46e449c81f902ba05842778177226a20b41e48be882ef00d4117806503f2139c0fb800b03aa24e48dc823507da45ec416911b17d1019601a8235035e4e4c0328235105a14ac11a8bdf0ad6168440987ed29fe2a7a032c035046a2f7c0d793931de615ac4164035846a075458f822f006a4674a8a883f17d201940f484e709d243dc7184065845e0754005802f03f60634a0f915709de)) (q (ReplayFast.packedGroup 6 0x297c04248018dde200212ac01904a9268e0d989a295df422484645d1a65e057c2e882fc95db36649e94ae18dee4c2a567c34b19e52afe0d68e3e955f14348894a9986664282114c229168925f6165897c94ff1b2c7394a658a06398251fc2b31e612166725946e88f711ec42c49e7836633b24d1c1a31c711ec68628fb28e23068c0d98b408d8f4b1caea4651894a491a2e6c6e32a7d108eb3089e684171b8c9b2408181022bec57a8423159e082c147933d2835082e57a808115f61c442e68423159e2bd40408afb134619448f2870f06262a64105882c8ca3020457d871115e917362118acf15ea00d43874423846a020457d8af50d8e268c57b822d14fe4cb4577420b81022bec1848315157e0a3c0af824b05f9043e21184348103082c2eb86c715ee020457c810f159e34ecae1420b821e0204afe8acf0d4e12243878af48103043c10595150102011c2aec28f00ea28fa040c20b0d8e2bdc5328ae10a72020421986510ca60a3c03a85cd1f750206087820b2a2a2a643638af714ca2b8429c86f3159e1bbc70786a711e619e42448af3157e0c14a1387970f1e1e543c6877f101e458494d925b01024eac2ae87b10ec6457c108420b800a384433c96170912043c56780470192480c57a410f8d8e2bdc08785370a722be45328ae0821f2bb415986c715ee2bc457c8a6505c208d40878aaf134608b453f80a704152bc6578800515d92bc61168a7f15da0acc578880d10462a6457785e70c712bc63638af7095b1b9c2564aed95ea5b8414786c715ee2bbcae689a3265608b453f4a97adc21bdc98b4a65952e32145328abe952f0a3c54b8af50dba17f454c8aef094608d4567831124052a5e54b828f13461b1c57b85fd15322bbc03a85cd1f460c44567822d14fe4cac57a4a9794ca574455f4a6595da10cc0d78af50de62bbc532964b159e483c579848b0e1d29965768a97153208d4567830514c92bb63638af715ea1bb414781510dba17f454c85cd15de0c2c9024a9793461bcc8b1843315ea2bcc70781d1119a2bbc6b08af094cb49ec57a4a4b896a454a363c2371c520acc5258af50472268c56781cf15de299457d84a129ae480c3f2830922ee2afc118930d14fe0fac0f586c694cb38a42d98fbe94972bd45678a4b15f257f493c4a4b8b662b3c37c8c530566545441686230cca4ccc0208456947f17343e149c19e860a3a4bfc66d25e923be47794551d6907c627384ef03e2567208fd545023d1a8635084c28b5716ac0c7496981aa473a4b2c07508662d6a4adc4e709e2187c5ae495980ea0754741493b9af61c3c690458d8b1a16242c593ad2a9104f672b8b37010604f40de48998a0e22642a5492b851e01d42e68fa29183114c176410d8c46092c4609541045e04348d3490782f20a3a06dc0db04d24e8247ccc0f26c904fe254813e91d7054498948d9a352209246acfeb2dc502661d58029013244f2399c111230919860c68ec5051d17e60d181b321f639d221fc1d918590e2603a87c307122e02214c45d2795109603a8eaf0f85108628b911c827f065c09f8baa84e309c41378cf4874b1ccc49d437b884241b2153c51d0a0e152a0fec0491dda10a41538661009244cc28e929103fa0a8c116828b00924a4410a82a7226619843e1843f02460e941bd8105084a507c59c437b9dee0dea212c543191a2d5c11789ee874b1f0c54d85f9091210941d28e6c86f7320454d8c8313da1bb4aa642a78092596c024837b0a060124153864912c90a9e153851d031e297c7e485c30a06147415384cd115e233e0f196568cc346348998049252208c428391d7119e14740fe82a70cc210a411780e5005e007c7e482a3027608941cb83f9016e0efc27d94191f49233e0249291046230ea21fc51d009207f4151929104c244cc112843f169622ae130923a887f1474483843e914f09841744843a9ba204603a8fa2871b073437484db0fd21f3ca5f873b0c2a4a3c1c6948e8d0b1a1444c48018dd61b946f643358a760cd23ffcf152146081c82f40f381e654023fec3450dfd07760ee92f68fc35aec26d424f9fa2093a3efcec305d9147e44c851f075d1f760029238895712942558b068fb724e40b08cc48f8b07447db47c3a89e3e6a2f4c5e919e91f061b892fa833b0414251819c8b6f07b441586b9052916be28d88a68a4718fc52f818e871316bc2db8a62849f3cfc147406b9c9e0acc421806b0cfa0634a0f82b30dfa16cc0d79625054a0e240f28281049e22dc99985b5099a056c236934e87130acc8e09337266501ae159913f0dfa0e240358137048611621c4c2b3005e078ca0f828c80d7393c11c806b04620acc0d7821f071207ec3648685055a5b8c23890fa871308c410f85b5098902e689f83890a4602e23dfc6f127ed1eae90481a72a411d2609594d48e8710cc35347218d361a74266471b86e602f42cb8b948e2312845774707847e3b72363ce7115d91aee8f58d968d634c8423bc19b18e5019e23b8066851f1aec3588b91051e2e4c53286c7297a1aec37692c9045a2ca235dcb6d14ca3f8c5c8428f846e1aec5bf8b6d047227045c882311652018414746bb8d760fac5c446bb847227040548b9116da1bc481a46b1846a2702327c6eb1bdd17e6b728a94884b109483c45bd8dda3dfc0cc88408b6f04140858a968b5f04140848b3a8b53) (q (ReplayFast.packedGroup 6 0x332c0948327081a029c163c22d0901048630c8ba500e2320c6e8831710862c22038cb0908c20d446a08a4700ba04840388dd1096e373c30c8ba51b920b1c2eb8af6824301c46e884b71b9e18645d28461148e25ac6658b0906a2350416e82b91a020c3c0a8866d0242370489f823f05ea1e043f688651b9104860a8832505b6017436f81c30c2a04ac94781210f4652ac3e087370a7614bc29985d9014a02a43bf837711ee156c17b4071896e118458483511a8201c4665812908c2373c16d8a4700ba18645d281c3175e4adc9ef407185ba01c225bc461148e18645d281c31b923d746a082e311f237442fe84b7161201c46b68ccb0d4e0b0c244851491f33d746a08dc908c2291c30c8ba503864c743f5822d0e5212043f98b0890a7129c9ae47078c323c0430380751f5a33d230ccb090e0e18623d0c45727951c1e6e48b0911f2373c37d87a11ba21c1c6b68461148e017c429893c91f31e846e887071ada11845238b0900be0b6c49e47a18e0e35b42308a4703ce37246e786e90f423504b7082b311f22c223d0cdcf0666150c159894f059a01c464147079612372430c87a11b62118452381c900ba45ac39487eb28fe373cb258c830e4e1cec6d087ad02521c1c1708cca8f431e843fecf5d1a811e862308a4703921e84b258dcf0ffa51fa3d0cc8308c22ebc52381c9045a1204053805d2a12032c39387290ef21fac2e6947f1ba2373c58187a1199654e46e047fd8fd61ca411684810fe7029c63246cf825216da30ccf571a810b1e1308b091b9e1184523896b12da372430c88651a021fa415c873b19965a9c16386cf047e1fca383c6f10dc63504b708dd0893b4c64a7e4461961208d46a082d5046a3d846a0417d80ea3eb43e141018cd61b940e58153062a127436d93db08c204040be4351948e0d44b218dc886a3291c02e82d503360d446e443cd948e45ac6d840718ffa0f340388d40879b0ccc58480472bca2e94680830719761e4c3cb878f0f9e208c8bb877f1a820c1c24081c116a20984343823d03220f346e786f30bfa23fc90b86690e0d0f3616a862f0dd60f342a88d6f20c10f361c580d51e12015c5198dc102565924a5f9361268e4e9c1e64a3387da527cb758db080e31ff42408b09008e2e9411a8a471b92029c02e82d91b9e1ba40388a3285b30d240d186f70bfa41ac0ec82d911e6522c7b747fd8ffa08b46a047fdabca340458482d5042a3bdc5238047174a2c2418387fd1b9e01749548f091b8250f4a4f4cbb9612072c9324b51829e0544a648d008ffb41ac1fd44618db6568423092c48cb319643fe4abf8686076a3d0c6f30c42233426688c52a2d16c655082c3186516ae55182c3186912de70790cb1c150f9e2d885aa86fb43b4a54910086eb10cc01d87a083cf0fec070c4330d4e10cc37985ad0b6632ec11b8231289e47bc339950d01c2079a1aad3151f561aac8ac827506aa01847a441e788660fcc25b86f308ae079c55f818523aa4d3410941e786ea0f9c1be84411cfe06f40f388d681c301cc0d383f3096e16b40d181a50306115c07083df29162d4466140e187d203842284cc3ace22ebc5719314997710cc3d54c8780ea37d43e14c6985aa02025d7ca331ed23492485c539121528ce11a8a33045a120405389451aba08dc6ca853900c215fc3e28d92928b020449795091b2607344a28baf1466017411b822d1b2a120437684c9255a51b46cb8cbb29f6363a5d7c235128b24bca848d250a86364a497c08118d2251411a8237045a28cc6ca892f0902029c02e8d93099218946cb964b11dd25160408d2503960b546c991550f2e1cac4a28a3300ba321c1f5888f1b2925160408d2505aa364c8aa87970fda1bc40e58c69175e25146849616928b441c24488ef276a25125d7cbaf010124be6ca80811b2607346618a331dee24bc2bf94792b71330e6c980810992365c59ed64b1679321e519916b1b052b8e571806300c2269a5c9c6fb172531765f490f498a7420c5304c3b868603c2491c1ad034a248a30ec0a90afa1f12080c101224a33da1dfc3bf07f117c60fe85f08bab18742ea4c198016004c0f788c6982f29b4562830f16312ca65948638982b305c01b8c1521a1305e11a8073074608d4039943d075a3fd486d4c15846a4f12609ce1b20b9301eaf18c8097ab114c3314097a556025a127c18d049d2ebe6928d9711fa364a270c00509c2002c9f74bad8e524f7a5d5c4b112052e6eb7993de92531884a914295840e081414a4273925209ca477d2eb11de39125c9c8cb0cc91ebe85a84808c6b0b5c29b87af06821ae431a4b918f32398a3a4c34506611b6e946949b250d1ad6439819b0c49199e0cd8872892f125c35a87488b131b6c33c86670b123a9a5c4c69b09792e06303875e96ff2dfc06a944f09862c9472290e11e5e08147fb4b7f96be2db600282ec96bf00d49e54b4b904a0bac9e5443f887e470259dd07b1e41200640081b49673088ca454b3787f257d41fd4b29a3ea135a134c26919ea3e8c1358f9684d309a481d82750ebd09a613490a8963f1bdc8b14afb83a607445114af984d647f236ac1d11f4111fe16a847e84531b54114496592ca4942475c30b11d52bde16394a08ac71a042b14855862e2152259c6c109652bd609c95fe95e706ac7564a7f8d7e29fa578c2d516bd24a61388928810b) (ReplayFast.packedGroup 6 0x8f406a81d903c623d20ecc503035a19246518133044d06b609990df26ce48bc14090fc826703dc31f8649079a06b42a0952d0b9224142068415047a0fb409992d3035620fc0ec413395263fa409982ae882b18fc1e68649121218fc32483cd1fd245a40d092d2881b18fc1e681ad01ee1504140952c835b0f34281895512860a041e6850312aa15344a18649098e37c433c916e81ef18fc1e6850301ee10340d68955045e0abc11681b31f19103645c8225193106b607b8541035a103428185c9120a22e42b188e4881b0f342a081ad0a0618fc20686490556090c1128fc90b86233a0d6c63f0c920f34281852314be08949a44135985a4f2a07bc649079a077c281918d045e08b423080f72bbe25547c681ad036643ac11382fd026a10fc0f185fd223e0e948454135879a04d2113c2811bf903de0ef822d231a0f3425b847f0366089c9e585410a061b1433d86490b8618fc0ef83cd087e0a040f180f7082a0e5c2c244b78a82077c1178461045a19241128523096e0e8478f44b7a31a077c24c84b707423eac41644b782820e84492808089330f340ef93ca88ff0f340ef8503045613dc45c96ad0b9228fc9e5446180e650f49c2802b239e5694b56437d851e58141be8f3e881b17d445c86cc87cf16cc19b43cd800a25821e5c503230a326c1f3854a86f70dec3e1439d815221ea1bec46b1d8200641e24377ab9a57f21a8c57f0dce1692193c2372bf90bde09a82f587524f2a09ad3cb074e140c09a42d990be33540758fae852f08bc1fd426d8a7e1b120cfc1fd055904c60908071148a34fc0cf826d02623204583804705be51346644131826233fc14b8dc3033e09b403881211a7e29140e7830525021e3c3bf824119922c1c02e944f008e4f64788429784da0f2c0cf426d826233fc0908d3f148a37343b387970e562c1c16c813119fe3734090931b1a7e29143b3878f0efe4db411f826d0f261cec0cf8071052e03e417a8b0721f622c46648f510252153a17accff0ece1e444038489064d0a5e69f8a450ece1e3c3bf936d047e1e44403866d00e206342448689234909b6583826d024234fc522807101f211fa136cc81024234fc522813119fe373498d80710ece1e3c3bf87970e5619b47d1829704da4db416cc19918e50a5e0e18694833f01c452281211a7e2e8c0cf8c81160e040c23f419f974604c467f81211a7e01c45228e63033e37343cb874512222eba0cfc1211a7e01c40988cff148a2e8c73187970e8a05448c386f30bfa2ebc9ba84890cde219a098c12102620a5c16c819f1b990b665d18a451a7e01c462c8bae852f04c458381211a7e01c40cf8dcd0e9a2ebc2b586ef0f261e543bc880f122e4d5cad98931090236bc35c823f04963b2466481eb052d070e2b58bae833f19e47084131824208f458381211a7e067c098812b00e22d5c5224131960e04c46df81c3058f114cafa419f8262067c6df8453160e070c9ea88e306e606ac09c8d9b1dc5070e03881211a7e1bbc5228daf01521d2a0cfcb07199204a403881211a7e1bbc5228c81059607fc3c888070f261de4982819f174601744be419f847e454c6e68c07033e50546e1419f89322eba098cd6b00e2048469f86ef148a073c444897b090236bc76481eb15e22c1a090c2c705ea0d445d182f705c604841998ad306fa1bec03883290afe029c09895751b9a45a40d1805d2c5635ac0e18cff061e067c6df93d512ea55f4229839d1e25070e15c81c2826308541a882f705b2332410a82e306662b4c8358e2100e62b8c098419f8cda05440958fed033e33243c080d312350d46090833315a60bd41be835085ef0bd41998ad306fa048417b835180e258f437692c9058d0bde03a833315a62e8c640810305ee54243e142f782060acc1708cc90252153c39b91770eee16dc163412185ea0bdc524835100ea37d40908fa286a30bdc5248071148a1bb417a89c306662b4c11684810afe0d44521931d0fd21f943bc837714160ae44fe82c32a710dde3bf830f0cda0ddc76e861b047e246c4fe4351948a01c41998ad3045a12042228a290afe1bec17182f513860bdc52484a906fa25d4295943085ef0bdc33c8e1105ee19e417a86fb00ea37d44f6822d0902542464382e11c1e27f4935865303da3e2a17bc2f51386282c59e82f685b30b8c16c42f780ea37d43cd89ec85eb0ccc56986fb00e2592c17a8a4513da1bb41168b03090254244fe857f088a28a417b837508664fb47078453141619a43fd8a4285ef0bd4522807106662b4c11684810afe073417b8a4885eb0ccc569807105ea2c2c1598351091221243a1893e86a3017437683358c4a066c95d4327a9262eba17bc8e9175d0bd61998ad300e208b458184810387443c664412193860c5c4f640718ffa0bd437d812100e2320c2308a470c322e940e18b092a1205f402e82e111f2332c6e888f3025219dc4a493e3118a1cf439483cc85eb04843fe8071190618642308a471b9e0b4458487071f5a017433b9193091216546e4412180e2320c17a8dcf05a21ff409086f70c322e946e2815308c2291c0e18b091f5a01d40be805d05d2210c1858d010cf23aec11692511a26132c2408329014e10340958dc11f9e4d3489c84cd28ae52c419a8d6c85eb18645d28dc502a61ff40388c8308c2291c0e18b091f5a54240be805d05c2)))) (q (q (ReplayFast.packedGroup 6 0x8bc5ff91cb1ce232fc102815c811b0304003955322ca02340698ad9162e14dc93481018ad60202069c0c1000e023437080d316ee354c29b810107da34cc695857d2c2615ac2588d490b3e202c4038699282a3392080cd530a6e035411c85511a36018c2f140d3800e030404691652aa608e4ab28795101e034c00d95cf0a7215acb7f83ed2de1034eaa991652aca15fc069822f1845034e8b288a4811b45945db8d551bd6229404640c18472354400395530472001c5d98de9162a0b54a4e8791100e1e3c3bf87970f1a1d143c9873b018204046ef81c11aee051c031947b1bae1414669868305be44fc0698d0a838308e40608b15000e2ecc6f4949d0f2e1e343c888070e8a04046ef83ed1b460704a0a8d0a838312c4a4e8791100e1e5c3a283151586225c1e8822f06a5057616f8f08828f08e458a8d7700c60b540038bb3038203546f38551213a563c32780e39e1e175c07c898a815f4e4c1848356800f12dc003944f006a001482c407790722eba003c00701aa078c0ea885d045e01dc22e846f08ae216405788d704fe22c4225815d1a1a36ec9d980f280ef00145af4007846a001c1ca83972ce6001414480470cc62dfa003c007075201345af400781aa513c0f1823503aa21741178239075e001c22c800504fe011c23f8931227e1bfc05787db1b75001e2298147098e075406a822f006a132c1f6944f03c6034442e816f04c20304002867d18ba587c785900922f6105c5a78939115a01dc7ad8023012a1c643ad876b01c64e3c00340e3a06641d417880e28997513c06a80051f01131e0ea80ed2366505425c4381870220e2076c0050de617f40d382f30752115c06880d70322069c26686790cee00ec076949f2ce63892076c0ed03c639d41454147828e12de002804725c9051e01a80f90102114c11a800504fe41ac4988147024622c465e41478472387404093732b5e051a24cc0d701a2039cb0a447f8752114c09d8115024608d42fc8825091203e411a944f20de11fc24c8239096e354c0238800896f08e4a6981b52ab5126611c8b170a6e2c5223fd44f20de08d411c95d70a863a32237c11501a20fcc0d885f88883145c476443f9e9e04ec2e981bc88132bac5318acd29a22b921dcc2391dce34721a9c2390e1e2c546108db91bd2072c40f92d686970204081828e867b11bc20d4213ac3e434c1038b3a828f08e40408d3b028e1cec3c9833d1a560d4c69641b1969e115c11a813b036212e4109804683632d3c22b84410b3611743818cf082af0464891966708b1038e07181b08073155c288834b09fa1d4c01c834b0f3a1c0420481570771033614c8343068a0332206c8ed2cc630f20cfc19f05550f2e25886c687432ddc0818c5486374f2c866863121a1082608485e8835b542462f4029805225348a04133826606b4a0485c082670ea40d694090a8e1bec07b813316160e9c45f86a1081906b611a80f70636151c32282e305c2196c09983a70df614ac1168209079645240d6843f124a0e8221fc133082b196c07b8cfc84131f74007831b02660e9c170865b05c608b407b854721960acc295841504b633f410443a5ab06083639783a48413126410487550eae45dc406820d087e30e45e6910f154d08365e48c7b08fe39c2104c209041a017454881ed14e912664fa89f113c227344f5843f03da1d94738447f979207b461a443f8dc244548af857d1785105637d85cb079510367d781208797228c090431b846a0b8c170865b026603dc1d3831b2292228c11b8120863708d492982e30cb604cc07b83a70c5e0ccc867908b19fa108c7818f350a021a342dd85eb103a1e2c18d82f11df10e963af82751f250e866178bc118e227a48958c6e835b297c1f0896e8267141c02691810b661bec8b481a31616502401780f7074e448c09081330d66130c66a4133875216bc22b94b3240d03de07b83cb01ee140c2d981df2a260cdc5328551074246345928132831f15ac2528b04826706344e040f78b6614ac07b8133035a08d424c818f074a2acc8ef89ad162a2a2415b857f0b6220ac2fe917716322024370915e874b063c24c8649035a0f348b481a1161608d409985d7074a0b0c1678cd316a630cc2fe96ad19ae048496986e1193e0544187897e874b063c24c81ad079a2c2c0999253058632dc5a98063087d063e0d6823507f606b411a8121082a150420684990c9206b41e69169034a06840df80f7161608d4099863f0bae14ac23f83a52a4a063a1d2c52b14be4b4c1d282c3096e2d644dc932d164512deb378cc71302327223fc5d705860b3c5aa8cdb0b562604b5692d3194110562a0840d093219240d683cd22d206fc099863f0a0614acb8786cd0aee56e416785aa881b25740d683cd01ee2c2c11a8415081911862bf80a70f891036295840d087f077c8c691f8882b12641e680f7035a2c2c11a8133237214ac20681df040246347a6440d932a3e0c53743a58b1e340a17bcb1900ba294a157d543020a04245a14227ad9650c20ecc081059e0b0c61741ad879a03dc11e80d505ee03dc0d681330c7e19242818c2d105a17f4b568a5f23b208f441c918d2c1906b60d680f7047a04cc32481df0a06153426381d90cee1264b41908b006a0e920ecc649079a077c34285fd026906b63248503035a1534263867922de140c0d6854d01ee) (ReplayFast.packedGroup 6 0xfb40ae91590d564c545e2820501da3eac13a8c7882bb02046958c6f2c462eba0a3c0750f86049e1578f6c821b116c9e540ed805e2562058c1271a5d01fea908433084901a621f84570cc6256c96a8b5c809708d48e04001800a0002003cbaf010204141474001800201fc2fe804b08b201040038991000e01fc00085fd0096116402080690d361a74117926a80d3000403f85fd0096116409c95cd104a4e5c1f6839501da4b7c086944f049d001e000807f0bfa012c22c9397072a0354058800100fe012c9cb83950bfa116411c8967032218a431b86012b9a010441281e305020fb40768007289e0354034824f00024b7cae6807f0bfa012c22c8041104a4e5c1f6839501da0984a27810d0346279c1bd961f125d043600095cd00fe17f44128007289e1144b0f837c80d33a5c34e84bb1ad205a4221843b090e0594786404b8002573403f85fd289e08e4025855100d1012e03f8281000257342fe944f01aa0fb408683af2ce6012c5a5410d81ee01fa076c28900fd038ea27961e8183368c2a18d2c80ff00140008687289e035406080e30d4e03b417a970300fe3c2c837810d027f08147ea410d87da4af411780d7289e0354b39893929b60eba03fd44f21ea41c4a2780d51df615cc401871f1eb63c2c011807e81db000407186a709120fb40f280c1000e5734aa9944f104a0ddc07683a9072e0e6c987827f263d03b611c85bf22ca463c3f287b5289e03540768be9047216fc1d8822f0a6e2c0496b939a81db08bca18822705b63032071c0c100025734a2780d50472154407193cb0b7e20948bc90ad0a723d3c1ef8bc51f7d038e22e80c1800203b435940ada89e4c0a000c22f00010236aae8d5a80030234003823901821bb400080ad046a554c0718a990e1e1e544078bb511fa18d4acc84ad0d162a3a071c6ed2aa64ba491987e90fd6208c40780e3021a2fcc2bf88e91a5d043629b84e50d7220ea071cd5b095a2fd2056c001011a001c11a80ad25d2001c04680c1000208d405695530dda513c06a92330fd6203c071917f05b64e6c6ad810d028e20f2071ca7b095a2b72056c2d705aa59e453892028003023400380e300020b540568a8f25422962056c0e300020b5406082b3000e08d4aa9808d289e15fc040933d11d250c490193930a72419431185ef29c609543d48885169a1a0c20e81ab07da130c4bb400181c6001c11a955301820234a2780d5027e15fc0ae800111d23384147810d010100062bf82b32aa61bb49c98adf16fa33ac311844502a22d341f68d3925d202b4000923282bb04fc07182b3046a0304046800702ba4e4c31187a90496078c9e9415daaa64ba40a3c57f11d20bbc376923328621f9410191770fa64644738821d033220c4a0a92851a5104fe07182b3000e08d4aa980c1011a513c06a8b2717ea29ec1618bd1021a2f6ca71868317d62fb4b7b8ef6821b4c743f3880722e212a418788750cda0544232920b234a159c2d38fb11c05038e04680c1021a1c3c07183ed000e08d4aa9813f17ea2f9cb038be4827f0234060810d0e1e1bb400382352aa648cc3f5880f0fca1ed48bb80e307da513c06a915f027e15fc47496c5028e34e209fcd23239639c465381eb05be4862086c00711dd038e003823501820234086965101c612a42518d44821b023406086ed000e08d4aa992330fd6203c38780e3027e10246908be32b9604342bf819d245a546416f862302e2066c000413f8dda493c53d8ef700c64a52086c6ed2aa648cc3f5880f0fd21cec387810d17c615fc4748d66821b493c53d945917a1038e5308b27088a2daa060c08d000e08e411a887d038205741a980e301821c3c0318b79252a01c2071c08d0472038c11a887d000e554c0e0835324661f9c8b882b317be0f2c6ac8adb16f20ee4086813f10e601c2086c23916ca0434a718456879708e490182d52d990d4e11c8f5f0a860b54a438a6e8383023400392eb082e0d4c1f6800701c608d4aa9808d04720f2c5ef8943047e092c0e043cba89e08e43878d2d07960ec487a441787da023411c80e3046a21f4003955305660b7c97592330e1e1f946578bf123ce34d21e5cd5917e22de45c78d3486a7038c11a800706a6130c4778005289e035411c87ff042651ca1a9c007046a554c0468239075215048dc94450c4654b4086823f03832d9443e84db24f61f946ac8b7919ce1dfc9b7415d847235fc5c28ae71a3a0b54a6840e3846a08e41a983ed0aa20234b5d800701aa16fc060815d0382355c9d783b92c32038c95f4353811a08e4003944f046a16fc060815d03822fc45bc8d35171e0ec40028d2d09863f420e0d4d111fa2ee20aecd5911fa37b2060c23914de2c74a688ada811b08d400380d5018202346aa815d07da34ac2b58ad91a36018c6aa8b771a5612c479c415d811a03046aa86e1289e035411781c102ba2fbc1008f248383513c002907102bb15ac695408d845e02340608b190e9a1e54407878f22ee1e5c3dd80072aa60b54a2780d5184a242c4498d7b07da36f48848da7028f39c41d880d3840a4c52046c0c1000e554c04680d305aa29b404083150795034eae792690afa15fc29c822f18120fb45fc408d8182001caa9856b01020b5404683ed1ac6242c1178bfe811b0304003856b01021d343c7917705aa0234aa980d5051e361c18a857d0036)) (q (ReplayFast.packedGroup 6 0x7149ed86db062a0f44962421d80020fda0eac30305fa0a04705403980721c620d8cae505b635e20c3d44f211d05d600083fa82cf0e2cb4f801682cb000438b40d79b4a035c51b413fa38230b48d388fe82230744647916a81df0eac9e540e381c603b611c91dc81c7574c1d580652795035eac284f281ab45fc62940d182224a4a060d2511c0102164c4873080d311649e54053928620ba025c001047900d6a2b95c4803716cca4b400181ae0344025801b27fa06f4261800101da507a00dc04b003608e401a8659045e035c0688235000201a4077805307e623043f140538036035c0258239006a1964068806908f615dc029865b056608d4a2780d507da0f8441c8081018244143fc80630a723f3479b4069846a000401a82e50096006c11c8659045e035c068806907da115c9a6925707ca03c2034c01b046a000401a9489289e0fcc0348839128a12644c3406987e6014c00d80350c8e08d4000804b0472196415980d70ac2059c1c1818702f601a201ac053003608bc06b80d1046a0004a2780e3185a54541228623010a0fb422981ad027e192c0b28e670362106401a88391ffa05d201ac0e3009600d20d8c053000208d40718c2d045e006c09f864b00965454a278085035a0fb414696df0356268c0ba8035806a130a0bac9771312261a0b2c13f0d7e513c00d808507da08d400080e32a2a30b4117804b02ca0a34b4396df060206ac4d184b912ed059600d8053010a114ca278419027e192c35f823501c600040d680d101da492a09fc01b010a014c1d483ed000208d40718c2d0c4608bc02582390cbe289cb2b408580a6000411a80e3185a035c0688245045e04fc0428441242e23fc0ea82fb11350216a2782350002038ca8a808510720fcc0298c2d0c46035c0688245003608bc02584c303625044308413fa89e08d400080e32a2a021441c83f300a630b4311801b0d861954983817508ad0216000823501c60fcc61680530036035c068944f01aa0f7c042865502ca101cb5f408587e60f840298001046a038c61686230036035c0688085027d075600d8001046a038c61680d701a204feb0181bc81c7012c00080e30aba126497240e3a89e587c068804b000203b4b064053803608bc06b804b046a0004a2780d504721bfcb5b89932382014c1f681d501c641bc785961f257a59745a2813e83ab000411a91c10036264cb5b944f0472030483785372da63692029c001046a470400d89932d6e513c11c965920dd006e029801b00962ff20e0cd1525cd014e0e08001046a012c029817b02d6006c07b944f01aa075421690ad04760fcc25f92f883ab012c11a8001289e0fb405896090475070600d80f7045e035c068804b046a0004a2780d5037a0704b398af3075e42b42ba8409085a463460941c181ae03440de801b01ee012c11a800101aa142c0e081d502f63f7a0eac2fd06060d7c14d91a68383035c068801b01ee012c11a800101aa0b948d58c2d05fa05ecaed401b80020344076944f00363ebc025960c8037035c0258235000208e40388ef7035a15fc0ea8f55043a070400d421d9656488c27641c1846a00040d681c1282201a20e0c1d5046a00040d681c100d1075611c80711dee15fc02582351dc90706295823900e23bdc2bf8235000206b4025944f01aa0ceca1387970f7607041f683af128a0d8c2b592a31b65070629581c1045e035c068804b046a0004a2780d5047235bc33182e528ba2c4c44f84f102c20e1c85693e48383070406b818d20e6012c25c41c1846a513c4518001035a012c2768068833b13c428e943482d305ec7d1416787da0f1a0b2c57518fa5452034c00100ea012c11a80691f4501fe1d08ad880d323bc03f404b800201a4b5b80690096194c32186f3289e03540b28a5f0022059c35286772d924e2a0b3c69b0e42147c1c24165809610cc000807500d2059c159823502ca12240ce81691f4612ecb4380c8833b049c3878eae82cb012c21980010de608d4a2786a50cf220e4064892a80ff049ca3a8eae80d3000411a80692382011c03f40e3a89e43d203fc2350002051c212807f0e1e1224071407f80021572034c04b0bea17ec0b288b90da21bcc0238235000208e406880d701ee46a403f8c2d048a2314034845302e22a4cadd96452d0a12ea0b8cc2d0da254b42908a3e82cb012c2fa86f3008e08d4000944f01a2035c07b80b3099a19dc33c8b89168201fc616913f2ab20fb452d88392a2901fe03f81358a86051a059c6230c8204d2056c15b0899012e05681af0dba02b4000804a815b02cc05683ed046a00043539517262e221c37982ed279502ce05683ed016608d400081d5045e011c353951705ca0bb43ef86f306ea29fc078925708ad02b60b28235000202b43539517091259743ef80470e1e1092058c3c3078a13a477440ad87e6059411a800101620bb405681708323128c5d7417181021a9c7078489175e23348b6870f1a4e04249ff40ad846a000405882ed2ba21bcc0b2944f01a2035c11780ad0e1e545c47980f10f6e03b45d440b1a89e43d411a80472aa6059411c86a70dba122438780b11a5905960008165028e08d4000816505da57447498127102105a6a278faa82cb08d4000944f01aa07548ad803b045e011c06886a72a2e1e14b5b82e50fbe5a8437983750cf229fc078925708ae) (q (ReplayFast.packedGroup 6 0x1d2e04f82e88e8b3de48724001800258ba11cc0010471035e00080d6810b0004042439d80020e7217bc00105ed0efe00083be8847000421147438002248a090c001024104c600081308e63000455f435580020d520f3c00103cd1c5e0008afa8e270004ac0470b80022cda08fc001023d1c1e00094e68e070004af04473800211ca37ac00115c51bae00087708d1f000434746df80021f5213cc00104f11b6e0008f8c8daf00047a0402180020082067c001019d1b3600088e68d8f00045ee46b3800221ea350c0011f39013e000804e8d330004a4246958002396a107c001041d1a2e000962683ff00040ff4689800243c2247c001091d1a160008e868cfb0004876466f80023d22330c0011ecd197e00094008cab000457644dd80021372327c0010dad19260008e048c8b00043be46438002294231fc001295118a600095b68c3700048f64619800250e2308c001142118060008df4818b000406245ef800221fa2f4c0011375174e000956e8b970004ab845c980024e8a2e0c00123c102fe00080be83b700040ed45bb8002269a2d8c001135d16be00088508b57000442745a5800227b22cfc00113c5166e00089f48b2b00044f24593800227ba2c7c001133116260008a0e8b0b00044fb4573800228322b1c001140d1576000899c8ab700044da45578002273a2a8c0011399153e00089de8a9b00044e9454b800227622a3c00113a914fe0008a408a7b00044d2453b8002285a291c001136514860008a308a3f00044d0451d8002274228bc0011455145600089c28a230004524450580022862281c001149913f60008a4e89cb000451044cb800227ea263c001146d12fe0008a3a896f00044f84499800227fa249c0011469121e0008a2e88ff00044cb446f8002277222dc00113d1113600089b6889700044d64443800226a2220c001133510fe00089b088770004502442f800227e2216c0011379107600089c8882f00044ca4409800226e2203c001138d0fee00089be87f3000450143f7800229521f6c00114010f6e0008a56879700044ed43c9800228e21e1c00110c50ee60008860874300044cf439b8002286a1c3c001143d0e160008a22870700044e2437d8002272a1bbc00107f10dd60008a0886bf000450a435d800228921a9c00114790d0600089aa8677000450e43378c462242185c187040e097a180c4250e1e051a179c33705e50bee0f282f3854e3fe2177d48b1c490a6e144811c84f700042d9842f1e25097ea278f1084ab304c040424f96761982008c6750bf6004446691cd0b260fca122c6f9281a469c118853c845f18b460841958dea0fac793410d80ba08f2070cc8922d9027e11b809f056604340008a131a36065456690f1008e01741188d21108e2f8a04fc10d046e2b340868245046e0004509809f1a36017411e8d1f01c2348411780cb0e521fac2238d18845f000450980a7045d091611b8194847b3e64a3f422f84622f8a0cac001021a2dac5098acd00ba06549ef8d16832b04345668b6b1a36000450987270e521cec3f5931d28fe348468f85b31db21c4c624410d80020ccc11e810d056608bc12f8a2b15ca2e0c02e81950e521e5419c834106223cf416f8c60846b1624249422f847a00045158ae500ba04341598333046a0bb40708d7b045e478a11ac23d000228ac572805d021a0acc16f8d7909e608be053823117f1043611e8333021a18bc3759179000228ac43f8ae503fe0174117874a832b2e0c9ef8d62821b08f40008a2b047a00040e7810d1af22b9407082d500ba35ec8f186e50469043611e8d79021a08f419982450b662b945c18c6105aa0bcc6b58195292a24ea122c2610666255c1c4410d8666188c8bc862d021908f62a1823d06660004159917901c216cc31182f30e16124c93d423d866608f48bc8542847b0004378823d0666188c2a182b30aea16cca06927b08ae0c24a7182d5157908f651881cf06662bac5a6805d04771d2c11ac341045f066c953409f83922b32039c235045e01cc9e593f5013e08ec0be823d1afe04cc179423d80e608d46bb8ae7013e08ec0be8b8500e21b8ca8c922d061e04a48cf423b845e1bec0398e16813f08d404f8d76846b2b9c11a8d7715ce08bc03986fb047635fc1678c630bfa04cc1ed423b95ce01c411d8b85020a128c0e684470fce45c49058cef047a318c15c82c3197108f61678ae6847708bc0398b0b15ce08d616a8d1c845f35f457382db085201ce0028072813f150c68e407380e6027c1178d1d0476318a117c073045e2e1463182b300e208d457382391afe08f45818cb9025250fc6bb423d88ba01ca11cc1e708b901ce63180730472347411dc23d047635fa11ec2b30d4e12247eb423b80e20c4c9138d76847308d41fd407395ce08e468e823500e628b40388c63021208ec1178b8515ce08e468e81d70f0a08f41a2835d12ca09148b183c91ac90916631822f170a35fc303830d1606095c677423d95ce08e468e823500e628b402e8f128473318c1178b8504720c141898cef149635fa11cc1cb05660ce43cb87ed1aee1bc4a3e422f98c608bc1888d1d061633bc18b8d7f1d76027c631822f0622347411a8a2d00e2042c0b7823904f62b9c8e4823b80ba3b7a11ccc63045e0c5c6bf830b23fe33ba117c07118c6042c0b78810844f454c25a86a6838b) (ReplayFast.packedGroup 6 0x59540d38e551c16545c3538687004a02fe875820e804b0d0c4c293b70302236c9db83430f0a05bcb818985066618bc11681f7017e00bc1ec811d01b20e5487180250d56020402e845a804b014401280e11d960c7c3c5881d2b7e144c2f540e1a22e405403e80231e0e15645e295070e3a0772067c06f0166383c0d390cb1caa013c4c286a7119a59544b8823702420e9403a8e0b13125a845de80f92e060acc2448687072a0ddc1ec80cf01c21aac0408cbd2bae1c0a070c0e1004a445c7b1826b1ea503862ef80e1004a42ac85d901508023daa070d09504d6413a067cecd1e4a445c78d404f816601bc70788cd2caa432c70582b3034e395435384890cf2545c37988f30d120b9419880cf07d606541cf9317009e038408184d50fd21cec0ae8baf0db204d20aed1590d5609d47d589890302060c5a4802f0462195209ad5c5262a03e404092371a4d040e56c83871a56017498a40e18e1e040c070931502b9038602e870301c215ca081c081158a03861829158809f0384a87866f009e077c98a40cf80de02cc70790cb1c16069c72a833105ca1a24466965505661a9c24486790cd2545c37988f30096033ca278103072a0ddc00080bd07d2500cb5483b1026a57141d2866f009e077e02e96e4826b01c409886ed0e1e34f4b448ce2820701bc02580b31c1e432c70581a71caa0b943398395065d033e03786dc816701bc0f386dc80df03dc2fd85fd03d21bcc03785f5001e00cc01780b30ca610e408186a50cee106c1bd87b1040e093a059c06f08662c944e04011802217f48ce4011819e17d42fd88b704da08dc21c806f08661bcc35292df0cf219dc1e78011119a0654747883901923f82008c43300de1bcc3528677079e4b7c11b85fd016601bc37986a50cf2033c2fa85fb116e09b411b84390866422c85680c900220e02067c5f50bf622dc1f884390ca609b42fe8433046e04d41ac821f239a19dc320806f079e42bc059c2352c82449a037c5f50bf617f434d806f116e09b44a483f1270a09143c3406f819e1a6c24481030bea17ec2fe8433043a01bc0ef83f10ca604d41d58187117201d41a48fa3153a06fc30093eb216a0abc2ce92dc80df087403780b3075a50948d440b38bea17ec03788b9019e02cc1e6818704be012c88595ef040a00dc7ee40b381ee46a2037c3770d3625242fd86f3099a232c31080cf0bfa10cc25d83bb04c601bc0d091690165098e65484bb12560eec8ac421d8d3608744629683019e0fc4845424187360cea0e7c05d0d69069637692dc819f033c2fa85fb116e22f41bb40cf8d3625241f880cf279504fe2c78aa315420204116890f14e9033e2fe8433027e01d4379869b099a187c36283f111fe17d4067826f04c656547ca40cf8bfa10cc03a82370912040c11681f9034a0abc30090b527d6073c0678912839f0abc30090b526564faa0d2cfbb04063e2a09fc5fd0d361bcc36283f1129204fc9e541038bfa10cc379819f020606940e7827d04820aacb60427d84fa122408186f3039e17f40cf894911fe10cc655842528ea051a13ec1030d0109061558240839f040c3798fff033e17d42fd88b9116e01c4240843304fa073caa981310d8e1bb49648856859701d43008fa2839f09f40cf85f50bf622dc03888bd086614545b88b990c8a073c377833f253a1e5c3dd927107a22eba13ec5f50bf622dc03888bd034a067c219827d0a2a2dc45cc8baf0eba0b2c534427d833e17d42fd88b9116e01c424081a5062214140fa8130834b040c0cf85f50bf617f421986f3167e313c0d2830718820aac352848904f90aae47f832c84fb32042d288b9116e120403881f5a182215a0d2c19f0bfa313c2d281030de632047ff91e4820717f40818c81033e17f40818c4f08662cfc33c8c41060e19dc63f85a509224792081c679033e17f4219810304825b02081c19f0866040c3c08677034a141469f921316e2240c5d741a5833e10cc081877f0f1e554c16483388207067c2fe8433020609f20cfc2370241040e33c85fd0866040c03a8756820717f421985fb115e19dc33c86690d921bcc120810305665102081c0751f46040c75981a5033e2cd455841039582040c5b0419f847e099489f82ab0f42067c0fa81351cb109f669f8ba300ea09f45834241860a0c445b041a591d609045d0411f834a047a24dd6bd0a950a6e017829a838b126c0e247558a0e2aba259c75516b5078636884b281b7078406d476b8f125672146c2b305191b6636c835e8ecf0fac45946f1a252311a325c05f127918ae31593488a1f16d4287463dab0a478a268c56b15b50e6e1ff839a869f0d3c8464171908206649ae41418c4218f209ac1350986190432983a90e4223142688376826b192c32983950752142c0a081350c1609e42e141358bea0cbc61681350849050628580750c82192c32983ab0752114c0a085f502e2012c1f588b71e4e5c141e7417182e21a2430081271d5e1ebc26a86f10fd649ec2a184730e5209bc0b98f9f0fb105c63e18ee1040e3f020a0c0750c1650dc0a085c302e21f0a0a0c601024e3abc3d788830fd649ec2a1872904de1f640a0831c8d031bcc35245c58b8a1a0427d443d95d60174290408388d64f74a0c84f5087a518c0418b4f0f3d1d96112804a8a5356ec294475b9c6625423abceaf2d823e8a3aac43324a1))))) (q (q (q (ReplayFast.packedGroup 6 0x9422a41899d6242bc63e890680cf004c1f5858b24a601ac85681890ece4fd422b90fb00ce114200cc237002616d41f5809f002e494c10f81dd0032587c11882628033004c1f5801883bb004465a82bd220901ae1ef8012802f001400985b307be0acc1f59253046e01ac0ef809f2d2231f485780171c46077400841df846e0b92035c23705ca01ac01280130b161be492188fe832b0ce43cb872b0a8622748db84c681db018403183a081a3303c208406b800a004c1f596910b66494c3a583df2bcd006604f8aac802701ac0028019046202c41e3800d0026487a058c4ef09d2258a00cc23700d600140588019001a0f1c33f954905da0b9437c865712e61584ab0401980d6001406880b1006e4e2c91c81e909d213ac1e38019046e505483b82ed05ca097431182b11312507c0bd924081a309b423c406b80d60f148df806b04624ef43c3406ba89e034410f96250b6608dca0a858d04620784076806b03f20fcc2da8219064e186406a809303be459c0ca4219843e15bc01284c3231a093c32f830a83f3087c85683af048a45e2035c06b075e0fca0f0c1f9155207da076d415046e03b4a27801120b2032402395ab046e150c00840eda89e03441189415043e4164b0f90090b6a5974235850f098a07840058013078e13a40f4826120e23d6c81691bd20d10346028813d046e505411885b304de16d492983ab073200b4071802b00a2034410c8e190a1603b49bd960504fa0a0c29440ed81da0a5e66e914084fb27ccb0285c910e21efc74e421981c623cc7168bb509864232068c02d01c60344479831b1c75034607180c90056014470c93830a1609f433b92c301a20a0c10c959d19ba3c32141c4892aa627cc2e48871273e4f7a13ec0e31bc109be92983ab005a038c07084c311de426c59280c884db13a48df83c684c749acb1c81f684ab129c5cd42499b4a13cc2634239814a032a11ac7b905ba226a117c75b045508762f3872f0ebd077e30c91650f7e1acc1ce847303be2f9a105c5430e05079e553805d0b35077604086910a8607720efc0a9014e4c24ac288fd1501077600884c71b4e009493e8da4831308e41f992430ecd061e14188b10c1902e605c8714830b097c0c3905f214a3e8c48e9096830304cc025413d81e603be077925281e7513c78540338a1a00cc7ac80f306c2416a079c02d0a1a0f4491a8e4f04a901060c8813d05ba44fc126813b2a0a0e4c0c2839507524d3411b83770082060407984c321a503ce0eb80f303c602ec40c4185846e1c2a09ec19102760b74a82913f262218b409e86fd2c96075c70b83770e16056c36183732ae603cc05b81dd030904f60c883930c5a04ec0c4813d05ba08dc1bb818109862cec103961e832308dc0ba413d846e0106040813b0c5a04f40c8837702ea01749ea9589031201020eec0f3125a3c5a020cbaf02760b74a82913f0572010413f825f03ba075c079818483bb1a1c147890d19f5064609e82dd227e08fc15c84c706ea02040e681912c962ebc97f828e8323073425f86d705b60fd45d7413d85ba04f41e484c706a65b84040828f0cc200940c884bf0dae0b6c41a413d827604f46d38dab02ea07746c682c1010107769ea8dad0992020209ec2dd2dc20a3c09e817503031bdc16e96e106e64c5c1b7822e827b020402e8025027a368c6d4963f1b1104f602e8025027a36946c58191049104f626485f31b0d045e7d1811704bd04d67958ecf07a23cca070c06f0cc502ce39387230ef245dc2db401181020d7c69581d10db200440598d2f2bfa08f2008c6d901020d7c69581d101c2348c8b587290fd651fc697835f1a560744a5e884509aa34b4698848900221a7c33b8bb081c334ac1af808107d634b436c81d1297a100c3f487eb03360294051873b0e52051406380271a56247c4908baf01fa21cca1440b38db20d7c69581d1004a34c410587eb0e52032c0538be5046205d202fc36324a9013e54a805f0166315c2ca85f30646013c2ca80b318ae017c54a80a918e61cac409857d0dc2168c2b58c4a80bf31340708c4b009e193c62a84a50166315c2b581c10bae165458284ff0a5624043f587290fd21f3c39d88e90af615e435c8a950dda017c46f88e100ba4434639808b0122066c052812118a2114c5ea95f505c904860a2942f0869017e62480b318ae14e454a85951892017c62580b318ae009462d856b0b4220343d38390820714dc06c40e186462a5462a84c90b29036675194bd0d7211f2067c5350dce033c40a88292ca6566a067c72d0e821ac2059c0cf189a0fac05940cf9896165454a81c918aa033c62d85cd0fd61ca40548c64819f009454a859500ba315454a832328fe1fac3948595039245aa059c0b3189102fe0128322816731540598595152a4d943f587290eda16540538231177d02ce37486e30646013e0128c5a806b49ec098402580de009401a87ab20d638840998297009500d6002802580de02cc86581a71caa0e7c02780b300de383c8658e0b0686261446681a70cea1a9c37988f3027a033c0278237016604840378e0f219623340d38e550cf2545c35386f311e6009401a80bf177a4c540408c6b18de31b461f868f1ac100d603780b3034e432c72a8e0f119a595402782370242009403a8034804b01bc36e80cf00de02cc865804f130a25c411b8e0f119a) (ReplayFast.packedGroup 6 0x57407b943d008646fc01e8ff70406438201ec489031a078424a8489176a17dc5c991a7028200f404f415d80420eac01594250e864e0c285943d009603dc26e84f70ed6236201ec3bb02cd00861d5802b00421d0c15a943d007a067c75084dc807b00ac8df804307560084a1e844f007a0a2c4c68d8503ca1d0c15a805102ba3334034415d80e2390ca3b88c709de157c27b86c1034e13742408e1722d2130c0d08f432ace2e8c28a8495122500f64b491bf008650f422783ab005600843a182b524ea13ac01e825b0892231c36884dd15fa3974034403d80e209cc0ae8a9b0b4a30c4279910f1d921202010c2b5089e00b401583ab08f2001427484eb287a0cc402191bf22821d240108afd182a0d0c0cf803f007a0ba4260965f0da21314290818c898b067c57e83ab098a148672b83e919fa13ca262d1371ec913065a0883701e2505475d84c11da2394215ac44f005a00ac1d58faf11460ad423c84eb12d2537c01042b5889e0eac01688a30b9e00ac15a943d237e3d1c0ae42b5805a422c028813d04e2228c5b484df24ce547486683230a420ad2227d129005a00ac1d5943d008625a40b280291c56450487d90ef000a079466e84c51616385c42481d70d82113c034889f19aa3332262c4bf098a46a45a545218c6230521d1c05d074510f610a804a847735ec21e853f15d608ec039852103a252f420187e903361cec0a28d71020a04245c3964b18cd14fe5a685431a4108ee2908d8109922baa0e5c1cb04750d4e040805d06a504fe118810900e1004e009813e8a6b004c3b24035802600d2179c01305e501ce009807285f7004c17d4001802600021dfc013077d14a6009865880e3004c0384131802604c20bec01302f9144e00987128a1f004c385450d80262262284c0131f59140e00987e089fb004c28442a780260a9a279c0130dd5139600986de89bb004c36d44d180261a82262c0131e59083e009820e897f004c34544b780264eba242c0130c9111f600996ba88e7004c54c446b80265762173c01305cd115e009954a8353004c0d44455802642e221cc0130a9110ce009876e884b004c43e44238026577220ec0131889106e00994d28803004c66843f780261bfa1fac0130b610fce009858887e3004c56343ed802634421f5c01317910f7e0098a8a87b7004c69a43d180262bfa1e7c01318150f2e009853e8793004c58d43c780262eca1e2c01316290f0e0098c1a8773004c28143a3802613f21cec01309c90e6e00984b68727004c20e439180262de21c0c01315450dee0098cae86ef004c6ab4375802632321b7c0131aa10d7e0098b0e86b3004c55a4355802629ba19fc0131a950cbe0098c26865b004c1fb432780260fb218dc01307b50c1600983ca85a7004c1e442c18026330215ec01319410ac60098c94855f004c6ed42ab8026342a154c01318410a760098b2e8507004c588427d8026222a137c013111909b60098de684c7004c66c425d80260f0a127c013077109260098ada848f004c5dd424580262ee211bc013180108c60098b1c8433004c6ac421780263772105c01319b507e60098c288097004c025406f8a161a740fc85c30d3601bc10593d7008e085c3eb84588417082c07b81f90d3a01bc060944f000a091c9e5420b8416086410fc005008d0866105869d0d361b4c31b821780263b4c1bb420b8d3a01bc06081f980260f841bb41e18dee14a20efc013175e01c46d9829d0eba14420eec0132bbe37920c0c013030105d60098174832b004c2688ade8313004c0408b190ad62c520b3c01306ed057645682a88223142c8d08603004a142c088828123fd04d600985be8223468430440e3800a198a070c3df11a9035e0f181e50e6a13ea04fc485092901ae4548ff280333fac39040178b86030401296568027005c0028237002e0bb4035809f073e08dc0098019002e20e403586470a1e16b437c809f116a4564012800508a6220406b83eb0ca60acc1728c4302ba150c02740d7a91a384a04fc09f002e00640358237000a004c01b86530d564c0c2119253056645641aa826b2252216a04fc01324a6006498a8037002d01ae00c8017002600dc4924019846e020400b82b30022082c00886890102005c159801905da150c0ca8c6f062600946d340198022020400b82b300d60b7c2a180191b4a131c1f5927d013d01ae00b80110d12020415982eb004a150c65f92a51b4d005e11b801680cf0a0448d4017802e019c008808100d6082c079406b80ce01aa064c703010101ae634801080cf004c03390f50b6a01ac1d3839f233501ae9e5806780ce081c035801301920e9c1cf874480d7004cb48806b019316cc5e2406b840e019e00b8013262a5a440098017262a0e7c09a40199b0e131c6d280a905ae092200bc0e3046e494c1f583ab075a014411880670022005c07082170032131c31e8da6803301ac147401781c6019c1478237002208c492983eb00a2005c00c80d700d71c3ca6884dd0222363200cc23700ce494c1d58216802f08dc03380110462494c1f580e300a2005c07782d70031005e00880170e1e035a00bc0112c0a0b4caf280c92406005a033d25307560e8c009892480331aec147401785ae3692009c5b3002e004c1f59690802f004c00b83eb24a6087c03585b5003242b40b3823100ce062413184c3298a)) (q (ReplayFast.packedGroup 6 0x56658f815903a2087414183f10916540c64984d682b31ba42ae834102b2122c338870908cd08762f3963d0fd21f240dc848b084d04fe092815d017e179c130841706aa58f40e387e91d5e208c0448a5d0c5a04fc8a6913f03eb0acc0cac5370c7104fe37b8679099a213413c87ae824b057405f826104b2074c3f88799024a29cc1aa96fb1d5e08b44268a58824b059c31785e702ba09840fa825903a61fa44118089024a0ac410e914d02761fc43cc81d101f20dcc16681610102127c09f96fb12f209240ca81c0827f04fc0e38adf03ae06f442680bd151d08762f3825903a61fa4411862f04c2181c0ae80f90ebe087413282ba859b179c12c81d30fd2208c044812503ea18bc130860702ba03e4ab98e25043a0acc15dc8fb0c7214dc09f42b188ba143a12cc0bf0a46105c12c87f10f325bec1d081d7017e105c0ae80f9249a488c2ae42598a4612843f741f58c5e1ba42f3810b024a0aec11988270fda074c29184a109a5074e0e8963d29ae08c2092c44106b2071c555884d0249072e08090e6838f0b34447415d82ba127c04041b9963e0d04a9e828282bb179c37487c709a5042e89c8259269902fe08584a3294e18bc13085e702de01d467a8607038e24dc3f391710fd2465c3e4842b07fa02fc29b816f07e20924a4c806f253e12ea092c22d14ed02fe2f384a3038e0b445944089857608ca027c5e100e1004e009804f0b4901b630b87f4809f013c009848102ba074442581ca809f08b4036804f004a31d2036c323002659a2027c1cb02ba48c43f88799045a013c3fb928b0396057491887f10f3208b402787f723ca022400980bf056201b207dd1a701ee22fa05fc013165502261168013009e543c012928a804f15ac2b2856724621f9c40391710fca1f4c3da95b51be619acad09287004e03ec04491a5024a16e440b879d0f7a1d4c38083b7081e0da41ee401382ba004c05f804f03ea47043874013802602fc02781f502ba00940dc859b0e1e480c18482b10b3d06e60fa815d039602fc02781d3231e1fc43cc87f723ca004c01282b105aa06e2158c2b3265e30b435f86cb002e1bc4705941f21be56342838438802707d40ae81cb017e013c0e9918f0fe21e64009844d23ca1fdc94580250e9a0c7205fc0bf00260ac41168b20856b03f4a1442b1845a07d405f81cb02ba154453a92310fd61ca40ae81cb0dda132402e8c730646066c58582b3257507d60ae8489093e122c0fa82b118e907d60ae849f00260a3c0ae804f11061fc43cc81d318ea013c0128323035e4f1a05fc15d017e122424f848b087a07d4158d1930cee31b20facc75017f072c05f832302ba52dc3f581e7901e12b205fc1cb0afe057401280bf0b36163c0e688e908b502fe0e5970b02b9004e0098323004a057425180bf039615fc0e3918f0fd6203c0b786ed03ce166c03a86010b463e8c34694ac83cf057425180bf03ea072a05fc1e702ba128c0b781cb00ea02fc261822d17821ebc5e6856b1f85079e0098323004a013c0ae81c70396128c8c787f10f3205bc15891e5251a0c740f386b48563013c946859a817f004c05f423980aa08e2009c15d0026013c73e80130c5e4702009c2b102ba071c0e584a3231e1fa4411816f0dee4c5c00985d713050ac615a83750562013a1bace7d02b90ad68d882b182de057425184c3038e072c8c787eb101e08b415884ad17990ac63178607039605742f08b8d132614dc87442978c2e0b1429b90be83c34ae422341cb82ba078419181cb0735087e049885283c30784027839b043e029c11683ea843f057401282b10dc60e041cd81d118ca1ca43f5947c841f04a405941e187023f8c0ae41cb8702074472e810c82d70ffc218415d82ba072c648415d82ba083c5a18c6f06ea164c2a9816a8397072c01281e082bb072c159815c841f072c1598b0b03c3397455041cb86ea164c0f081cb154208b410741cb8b260dd402786ef154201740e5420f978e029c8878c7318661cac1708813095a0c8a0aec04f02ba2a820f0c0ef01e6164c02e8aa082d708b45e3415d8b26504c02e813c823308b414340e781ce00bc08c408d82664a0a010c02124a5010e1f294d8805b0e6c2f3832c80570ddc00883850056356c6a9871712021fac407891717e6129404686ed005a34dc0218065876252e2021c597017a0044242820f124900b61bb80110056356c6a9871712021fac407808d129500ae6a98011005600b45bd804302d646d2021c3770dda0e14674903f104100b60088d53005a127c6a1402da2060ff4015801106ee354c38b918f0fd21f24b7c915b1a86175cabd402b8056087c5bd402b8022350ca0a8ce91aa6127c1c2809306ee1c5c8c787e722e20544ad68adc804300ac010942501dd00ae010942500ca00b4015943d052d00f61ac844108c229da016c02102ba00f476d9425075600b428580f7287a010c11681e12dc20a24b6a41e19db618bc15a81e100de24940bb42b5840618fc22a84db04b70b6c162835908824b2453b420385b617b20aed3850041019670c8020807b008470c80210a16509401583ab00a246349c1815d01ee08b4a1e8591008646fc01e80652056011c66694c10282027c312891303362a344398b30813f098c16183c880cb50f403284c3013d050621f82c307f1027e1d5802b00425094285918d2706) (q (ReplayFast.packedGroup 6 0x34cc8b592550e4e0d8c39d9587251e351a01fc38715b2072402e836f0056017c01f8d3322d6495439383630e760514091812b2afa351a01fcb77019e0454089802b017603441d58331228250848c68663007e0a12068c0cf005600946aa838715b20174068918d202103461c38ad900ba097c5bb8113005600946aa836f0752001414d827f027a382c77f8a9f2a3e339400882f10ad63bf2067c02b15b20e1c02e8131019e03fc0ca40cf80be00ac5bb838715b20174229941f1dbe0e64abe405f80562ddc56c838700ba04c40e4836f01f2033ca0f93d52afa017c69940cf81f2351c068883310261dec56c812b04c200ac01283870392017407e80ff251e04f439b833105be1f2c12f8cad019e4c1418c846281ff00ac5bb838715b2017454f941f116210640108281103503460158b77004a35541c38ad90392017439f872b0f1a4a3c8b582b3153e34cca0f8885229e541467281312d1e35240088c730142012c0f383bd0776035a067cd550cda0dbc37080111f9a15ac2d186930d72043a015c02b070e033c0e48ad8819f00ac69f8d53070e0344067838b01fe2b6402e96dd05b6087409e8d4706e60cc412f8103104e1cfc39584770295040e56c838700ba1ab416d96dd0be62ddc20d8537130618ec2f086131aaa0c7c01d878306d63ca207fc02b15b200ac69f8d53070e017408286bd018f1cf45d680108057034437680ff039a52f43f487eb1046203c015853705b6562a015c0d101fe0734a5e87eb0e521fa439d80cf005624cc49a83851a8608e46a6805d18e6122c0fa80c70336028c35a8107028903fe06886ed0d122b74036887710f22b4cb1e81030a6e1fac75196370e52203c2bc857b0bb617842f282392b321d448a28adf093e06bc530821f2d9e024c051805902e203fc004421d870e2b642f98d3283eb00ac6a68d530dda0e14724848d2d9e1f94964862516f61f4c5f980a1033202a469b81e707624a148b08d5b190a33a20f3c5970d5212141cc9314821b074412a40d186ee0dbc1ce81d10866043412440cf819e0e741b7807306ee10cc0688248819f494c25b9283019e0e1468f80610bc5033e0f3838722ca346c0678ad883cf106c3449253096e4a0c26d95b90fd21ae441190bf22f203b42f14107820e0ad2056c39116fa2dbc0568b7483a704ac0828144815b02b4a3541038d0a040a0e5c505085a54a4217410382062b720e3c4990e1e10ba0e2c3451875047e08f84ce83732e9c534851500e25b745cf4195800a04f20c9c0211de5057629b807282b309cc0ac406780ce26120a0c14105b601b20acc4df002504fe0eb96e124350496ad4830282032eac409883324fd02b6478881280db01b429180ad082e19f40c983f50896463c3f5880f02020e84012843f095a0492080c06d0a46112c1998025027d01b6225806d010204041a080ad082e07141d0413f8742064c30c870e80db04041a085bb027e148c33583f50dc202b420b81530c7e5bdc2718443002605642ae822d057211fc22083290afe0574036843e82bb0fd423f857f032602b420b81330df613444ba851f0a7250ca0acc13f0a4602b420b83f50c7e057209fc101068202b420b83f5004a112c33e843f011224dc00987e90fd6208c407829708820b7415c81590aba496428f87cd0a7a04fc221419382020d0405684170922112a080c44b07ea040429180ad082e18fc0ae94150ab9057698e87e7100e45c43f2877f095219b418784d926de482c8d2880500250406080847f015a105c1fa844b0cfa0204253918f0fd6203c01284ad087d040604094150aba040405684170cfa112c25383f5231e2e443f84101845a0e82056c101004a148c0568101004a148c1fa844b0dda08b4581847f010211042bf856b03262d1a080c1010026112c21f80890b7505661fa822d249e11fa09fc3731c4904061fa808108961bb40808523004a06bc21f85bb093e58c41d084d3045a1fac0f3847e82030fd4040844b0dda15ac25280ad2c9610fc08085ba824b08b423f40ad815a16ea080c5e11186134c35b87e7100e582a056c0ad0742489c22540bf82be0752056c3f502020e84184855d02be0c4c00980810896128434483a107ea02b4b1887eb03820acc40785e10b4210fc29581d4815b0fd42258689120102262f3862f02ba022405680bf07fa1064092813f02b20d7cb1e87e9104606520acc5e7011202b405f83fd0c5e057420c812510d104fe4348442824b098413281af170102fe05686e9017e04940e881d32c7a48cc881848b0505049604485e7088604949e483a0824b022422183f5017e02b431784590dd2179c13082d1268e209c3e888dd0372181c0e58522817f02b4317808902ba179c13087e9104604fc09284430c0a0acc05f85ca827f02242f3835f05a21812092c0ad0c5e022422c815d01f209840e3812515aa18540ac8607289e228a092c0ad011205742f3862f03ea02fe22c80f904c25b84303944f20cd02b604480bf0bce18fc53582d12b2d022605f85e70c5e04fc056841706aa58f43f487e510461ed40448a5d0c5a04ec9a6913906c611741ee958914cd02b6317815d01f2049409f81590c1e507c0564159835e503c040413f824a04fc0ac82272262454a0acc125027e06bc1fe815d0bce09840ac82592a7a087434c4259835e092410ed6310101) (ReplayFast.packedGroup 6 0x14c87c408f805e01d402581d71d0602848c084e7276e07ec894919d231a325c00980f9011e025404095d7039a53cc09584d50fd21cec0a4805d0996124c19b810a812b008404b9158811f00840478095012f1d5498a86ab04d608147a240958102131c38194eb18e5023e12f9159019101fe017811d01ca1bc48948075192e46348ce801301f208b414680030d12150c03f8b6d05ca009409883371a1e5aa419c908d0f261dd4704827680ff011c687826680f71bec0254065862e0c2a030c39502e9017e144801280730184031806c80570e2c0ba402380061b9401381ff0f2e1fb4025821502de0bac07780f30072418c7ac9007004617bca32807d0ec21c7c04a805d005500e601382eb01de000c189801306120bac372802703fe1e4c3bc804b0d0e03cc01c837f09121c3c2e081e303ca00fc4988251047e07ac14881c700ba2aca01fcac500ba18a201cc02701e6000c2eb85ef2a8e4634498818d09121c3c2e08635055500ae34381890b9a0202013c01f004e04d430c91790a72494c941942a804f117400fc02b00060b2400980272c02209400f82b3007243eca82918d289e0b6201cc02b00060b240098027104a007c15981650096045408980b5169e04dc4568087225207940f884f906c24462015c0030592004c00f8458804f000c1648013003e116400182c900262094159941f2a0a58040d7801f03ca180c26f944f2419007e15981af104a44fc00f83f7021644a40f2818d012e21bc0b3401fa27e093489c930f06f244a40f1818d003e0d1c9c0400381a2019401f842500be554c0018ff124661fac394802716fa351403d8ade804f017c001803f084a554c7f892330fd61ca4032802716ea34f403d8ad6804f019401f842500be554c0018ff124661fac40787290fca1f4c3da8027072222845b8807f076200ac0568b6f17961eb49ab8dff07ba0ed402c803880ff19ac234819918e62982015d55324660e449648b270d520d8c0b58b7306e605d2013c03f084a017caa980031fe248cc3f287d3250e0d3403287eb0e521f9c8b887e90e7600ac317807f00e22b4c493805d10aa31cc703819b028a05cc013934a80ff00fc212805f2aa6000c7f892330fca1f4c94383b12b4201943f587290f6a497c202807b049221dc964807f15aa2b4453d86a906c60dcc56680ed0ad901fe5e587ad1bfe0f741da808f159d01ee02e866718c9019601f842500be554c0018ff124661f9c40391710fca1f4c015835d067610b4ad081530cd6141434b8241002601b42d386112cfa072c161842e80bf00fc212800300ca123c26987eb101e1f9c40387e50fa60d7419d866b00be05d401580110ad6168cad88693009615f429585d70a7601fc1d89161250a3b242b1814f265e0bf42708e0a80cb017c0ba8003007e58f43f287eb0f6a1f4c394806500f6353c0088947076634e406183b100fd030e0e8842522c233ac9978adf0cd231cc0cc846880cb000c01f8e8900be00fc21281750096059c008856b00ca01fa01cc0391c99017e0ba8003007e086419f846b00be0ec40088167009601fe13c80bd2b3e1214492405f807e0e740e893690fd61ca43f287d3250a06646328248800700fc001807f00be0e743448011094a463c2b587e70f660f5a054c0050025017e02f805d007e01fc00182492c7a1f9c00887b3094a15ac1eb407f80be0d7402e8ade8007000c025407b884a08641ae8bf52e1258f203cc5551249000e001805f002201e403f842c80f301742d4400380be008c01f80a90d1201b41ae94150ac619b41ce85ab0b5e05bc00894ff0ad6129447486510fca1fc4ad8964f0af215ec186877f0a6214142ee8fa70ea21c643b98095000601e403d807d083e0d9c17c40a9842a008c21281d100ba015406184db0fca1fac3bf880f15be092443b8879282a2aec192866d002215ac474808b0b42593c2bc857b0a622b4c2ee87510ec60024108815506e2037c17c405f807e1094015805f015207443d6804b02ea033c071821907b602f400894ff0fd21fac39d87290196066c0f383bd077609246d081450296004c07c82b30586507c1bd914f2a0a035a071c011007e02a4b1e87e90e76100c0cd80a1009605d421281d102ce079c1d883bd25b24f342b58adf007e00ac6d0814b00260acc65986231832078c45d40cf884a1eb40e8839116de2df405e801125d215ac0f383b1279903160538402815300fc212835d005600fc0ba94150ac619b41ce801129fe15ac25287e7248a56c4403830d0a561a4c00985d701c60eac1cf8f2480bf017c008807f86ba0e740b7803f154a5054308405f807e10940868010807f05d401580cf06de00ac01f805f070e34cc054807f018a2b6402e8c7324aa1c9c39283630e7645c409884af03a604149058d4719ca55f4b469415035655cc17e407f818a0e1c2298ad90262351c02e8c73256a074a02fc03f02de0e1c02f8ad900fe0174068935b022d0346012802a819f00946aa40c78dc215ac258810080bf0e1c02f805d15b1017e015803f018a0e1c0988ad9020a017c6568a9f0252031c0a1405f804a355402f82c71a8d017e08284af018a074c39b87390f961f4c8b88497241635243418ce4807f05d40158b77004a0e1c56c805d007e505c09e833105ca097c621815f00be012c17e82991d91017e1c381c906de)))) (q (q (ReplayFast.packedGroup 6 0x22e036932b046209f41f8826f2db500f613682db078900ee02580a3007a009401d81f90176309454786ed01325b3c5998b0b05660b84a658bd880770264025803d0076028c04583df151215ac056818f11d2240425286b90fd207043bc85d7130a29dc0488a592d9e4ca40cd8294812300ec025803d01160f7c2b58a89015a12940e085d7130a23a435b86512c96004c050830d14f1022e01e804b004a1bec01d80a300ba05d404f856b011602440eb8b0b2c960b8400980a117c21f6c18680211fc9028612b89788123022c025803d014601740ba809f004a2cb406380d101be004c15c84d117ae0b0c09e408b814600f402e8175013e15ac0e4803b009623a448084a52d9e381c31286b90d6e1fa40e080910116066c05286510ef2175c4c280a1112a2c8c161829303c2036c99d40a19616592c159801304ea4cea04fc1c900960aa4371810d0b9a0a743f487eb16161cec39482b318ca45aca36819b079e3df41e1403d807a308c04c804b007a027c61586f701460cbc3768a8d00ba5b3c5989163035e307c2468334813f028c01e832f151a072402e88d311a202640c788e9120212942b5802b019214b429886b90aee15e460687e90fce381c31281c10e761f3c3d98091011602840cd80a5024230741b983e907620f5201dc0a3007a14ac0c0832f151a308c01d8c2b031e026201dc0f7007a0174197803b0d4e2cc4244809e814701b42a580ad0146026401e846f009600942a7854b060a15ac4748901094a070435c86b70fd2175c3288779026626142ab812905860a4c09e826b05c6004a051c03d08de012c012854b015a01b41828099017615ac47486b9120212940e081330fd21fac2eb8779101e26142d0855702520a5202ad64b002500f604c803d01b2017402580bd0a6e126c0c780bb015a038ca1886b901ca2a1c91887e910462c142b4857b0af21adc435886d00b201543739637217e06bc05b8093043e1c140b880a3285d039637b80ad11e6175c77540e3891212348c98677150d036601e80bd0a6e01b416d849b015a51fc3f495b910463dd2068c16f184a0344063403d8c5e00f401580e2807b03b43738537009600f454482db027a036416e80130d5a120206cc0e5151100f607680e9099221ac056838b01de0f6429b804b2c7a58dc751840301b21fa43f586b90af215ec0cd80a505a200f43e7880f002616842808041150a48045c5843481d303b43738537009601b416d811b027a03a42ab40ef81da14dc07780ad01ea132492c854681eb01b430e8a8081df2a242a585f3181100f610182db058a00f2076c30507be0aa40e882db047903a616e8013029a1202073c02b00e503962a58bd70392533a071ca7d17f614742648bf881bf2f841878b2c81af00dc08f8acb099d034661283171659033e01b88a2819305745fd40c39dea081c1009000817b0c1402e83de8177153c02e8a8e816f156c02e8a58815b07440e6806c81332ffc11b854d01021324601805d01320a3c0128c050952027e35a848081332ffc2a6804b010201740e484c918060094b258b03180a07645e9812903c2120204bc0a722ba2adc321805d08c1023e053857f0ed245dc395880918e60d4448a8b16810f04cc02580970446023c04381db01cd025e099804b1d92059a047c08f010e04cc07b83a91d42012c91d8e6b09b9023e1cb8133009615042b883a9075a08b404380f7074e023c0128167000202f404b80750be207f45e74097845a023c07d82ff02ce1aa404380f7005e009475080970c4630641ad83bf016e2414a0c85d4812f000c54f882d015e24649c9408f810e15145fb4087875a03dc047813302b2012c0f183a901f60e5c04b8159074e4834099800302ce1aa45d78159241a04c401280991cf6021c586932f036e246204cc159241a01c437783b101322c34036856b095652e204cc09907a65ac204cce1f20e1025eb4695872afa04e407a408f875203dc1d38159072e11249068133035a4f2a043c131161a4a8453440838a321c440ce402380e237347548510800b014c00282b30106008c1448a968047020c00282b3011e026426193fd03062c2c22c802302ee2ae41168939010e025604f82db058a0d62043c56b1de5020e002808f091203e40018095097250540418097153d020e00282b301f2014c244808f012a130c0c193fd009623240de8115097222b4043918d2252079404183c108e2189c0f884fa812b00940d78fbf0c3203548b28135012616f2011c053227e04ec0c380e9152e130c08a8b4f0176059a002c053000a0264244805301f203cc0118025098612e4585804b00065054464870f289e2d3c17b81230dca06d4562830920b1008e029827f02ea02642448053012a012c001870f231a008c02381a7005e0e540ab402381e6130c4648b4f00d20bdc09d8022812b023c04c8053231a513c54b84c309724ff40c18069012a43d40b383e3077a31da04ac069227e025405640b58416333c21d8bd92656335a056c0f31fa602b4102908120fe40c457c900c815b3f647e58fc715f23f6a04bc3572d664e4a04ac22d1271023e1d48174810b1084ac6822a80c30094261405380c2014a03fcae9161615d203ac0f306fe587c1a940538042460427484e7005e4edc03a9129023a039403f804b03f6075c6dd80850912161c04782b31616) (ReplayFast.packedGroup 6 0x571c165403589c200dc05482610116014c001805b0ca60094b32834f0069016e0018261006e014c159809b0b32044402d85e91d26223c20e405b8006016c035409b84c21a9c1349665069e3a0429b807081332d8c0048b668127033411182250389022e01b83af291608b401b83af0e2a0a7c8be8b390a4e13845b68c370152098439881bd19fa4e0c2858949001a003c2e2867b02d9022690a80b8810301c40e181de80f7197c03d407d8df615ba03dc25f20ca03ca035c0712aa611cc4528dca80c7012c0eb8b0b000a11640c58161013101761a481a72ad9016e5778fa280b306a404382e6802301ac7a5400780220a3c00387c31f460c5415f404f86561a8a023c3f900121262016c04b008e00b401d80590566016c01282e30ca60b840098053009e100403882092662085c24e820a80b7011c016845880b3011c01684591616016409e803900e6021c045817c80b3011ca2b813306160164167805080b32c2c012823106aa0c5c028c08b0025011e004804b008e0f2402c805100260adc1ac813322150146159805080b3002402383c90096016400982e327950166023804b00120f2401282310df600b401d804f027a2c2c01c835500e60c5c043910b234e49ac7e9404f804a08c41af82e106b253f43bd87ed015a535c0384047809600b40048047065a0ee4012805902560c6c9e582e3009e004a023c04b007602b402e8047004a016409e82e100f9016615982cf00af004c028c1330115011e01d804b005a002405682af025601441598e5d012a0ae41f68057048a011c23e92af0fe5015e0538329015a05441b887230fe501460168009055e04ac01d805d015a052c39e87290fe500b601680511fc6000a028c05b00b200b401d80ad004a516c03d806300ae0b8c009805100fb1fcc39487eb041e082c2e682c080c700b402c805b00f6516c012803b24a601cc031813d06861d6477781ed064e192c105407b8df618841598057011a199202dc059005a00ec056845300e201cc0318fe30006009402d807b05860c9c10580a70dc617fa03dc025007604f417186530026014c104831b0416083c3f9405b815a00b402c845300e6016c03180252d3a0c6c89f949f027a2c2c11f948b059e0e4c2328e2500261a0c1f9405b80761fcc0538fe30bfe1c8c00186af22ee5a743a34059805a002401d80ad065a1fcc39387230e521de48bb87eb00b218b426d8503110613543578003091220acadd86a703d60cac20584b509f9016619680950d9e098a028c31b00a20c9a02bc621010e01ec33240518252013ea1f8070805b013c039802d02cd013e01d806d014e00241e480ad0072032c39487eb004a2114118402d80120f24310803b08a64f541b989292bea048c0d18359009601b405380ad004a1bec09991690cba0acc17180b31bf24c02004c03b015a18bc37480a5009e136c3f487e50fd61fc43bc882322ee1ca43cc80e7001201b4137827d014e08e49c3845f0196000c02c802d00e202240098041012a0d640f685b7013608cc415821b025a14cc29785db0b02476a016c06d015a1ba426d87eb0e52029c065805908be08e413e826f07161f948bb87e910461f3c317835f0c2a52d4738882b04361adc2c0858300fa014410386330bae015c2dc802d073e5a4cb8140578c2a569c21a836d025e4e92028c61504fa09bc05686e909b61f943e987e90f9e565ca0385d709fe00b42ec85b9046210d437b86a711e6065c2448467050500b63a788f70e1a04bc21b4009814a039c1c580ad0dd2136c3f587290fca45dc3f488230f9e00ec16d87f304ba093c01683b90c2a0d94acb946d280e2504a5f80dd0b7213fc02d8057296a14bc738836d11ee1e942c080ab001100b66e380a5007602b437484db0fd61ca43f9832711fa000c3f287b50fd21f24317805100824d3403883fd002600b408480b5085501461b1838f254601cc1b983ca809f029401d80ad009e0b6c6e3947f0fd61ca43f9832701020f2c02883b9261e57d41b1838f00e50146a3f87e90f9e1ba41c6946d280e52fc03980510a560d8ca2783ae8103371c193947f0fca1ed48bb87e910460b6c3748e7125460d8c98783b90c2a52d4a36404f816e01b401d80a7014a1ba431780ad08224f2c3f487eb026a096c41187290642117c065835f040e1854319808101260d54b70804f046102de03680a50dd200ec05682b3016e0f4420887ad0fca45dc3da8e7123964a8c102835906c6501c987835e816f0acc052806d0076029c36a80730dd202b420887e90fca1fac41191770e52032c0288081016e088435c863b006e14ac03c40b7815a07b41028359280e57d41af40b585a6127c03840a58a6e00ec2bf80ad2b71026616e80988147092c44281ab05f9028605f81630096078c2898084813f08b401d409985de4c42048d25315ca145c02e82d501e5022e0128b0b045a1bec8b481a103aa1bec8b481bf0076019c0cf808b0122026404f84470fd21fac3bc87290fe60e4c204844503da0b0c9b183fb12ea0e0a04fc3c7080e443c5a9409986fa2d64887824681230d545368a73265a01b2045c19f0df645a40d0803b00ce0084048808b182e2c6418584af0986417a048c02101220a2420686630ade382c74d800509060e7c0bf8ef1196102460828fa30f860b0c05a830f095e161464f81cf0579)) (q (ReplayFast.packedGroup 6 0x33347c04015800e027c6b9803d289e0ebc00a8067000e027c01e944f1ae60ebc00a804108b100560088007014e00d472080150092014429284f109ce180c399815b0dee013a01ec007013e35cc00880b500fa00f41d78459008235cc01a8e4116d201248e2403d80ee01bc88d402d805a00f201fcec7042601d4147830b02f23bc2019c19306162ae4018c68d0185009e0c98ab90ad605da00fc095005a010c09e4013813e001e0098019000e007c029918d0cc5007e0038013004a006400f80270ba24cbc0558e0a804f004c003803f003e063424480250032000c0188026803f001c0108013004a006400f85cf282a12f424a80d900664684055403f931e001a019c2710309007e05c80d7013a49ec06a40078042004c012801900de000c21e800700be01e43318e0b000a024c2fc8243073e007c057830a803f04f482c8543007d001e21e800300de01dc00c80130042009400380bf017a0634a0f8489289e007c229802705aa0c2c05781bb0066188c04482ac806702d420c96e8804f04f482c870f007d007e01080190cc646a4044803709b9001e001801900260084012801f004e505405184bd0426001a013c07b0616416200fc43d000601bc03b801900260084012801f00f602c406e80cb01a2322c25f8071019202241cf8662803f008418580328027004c00f8019027a1a24013405b8aaa3172009c0130062006401080f32aa6009e02d80028027009c009402f84c200ba025c261009501f610a807c80c7004c10a8062805b085401640978142004a042c215012d011e10a804681070984041403b810a00ea029c26100a5028e051801280ff098403f4009842a0022052c215014902fe05f801280cf019c00940418082004a00bc261002d0386130938281bf0bec00940dd83aa004a06dc26107110366130830081af09840b440d584c2049a069c261028d034645c803a819b1cd400940cb82c6004a064d4f50025031e00982510075030601d876b002502f601d8e6b002502ee130923e817309840bd40b784c243e205ac28b002502ce1308ae88163094c00940ada622004a055c2612cad029e10a95ee813b09847574099842a0984910409385fe00ea045d19500750226140801280f309fc009407783ca004a038c1f3007501be0f1801280c304540094035842a07da013c02100060184013803480c30064344800301e6016e02d8472807f0bdc184803e80b7150c2e088a500870e8c1e2403581aa209416a82d7006a0c2a01bc3af242a48a40708088806700640199062806b0c1cb3c95e5159100c61648002803305d4008c0210152098400c80350086014c4bc941f00620044329850b0966027487982e8802300c400c80a904c2010c02980351f120d0c4bc8037068a024c8a6941d2ce208b427283e100222eba018c019015209840218053006a3e240c690eb068a0d0c2098b0308b200c42cc801722fa4d32018c05b044a1c6c23d803080b7522c5ca951727f9010e01a8345003202a41308037075e010c2598119002d010e1308343006e00bc1d7805b00c100be017811d1d0608b40214061875e0d141a1826112f243ac9a18093168208d427a811880b708b4a45404b8c12009430540358152098401a805300320acc01b90eb283e0634460800300960b94244870f16da5224098805b259a1064b38405b806e13841d24035806e0ebc01a816715960f9426e4035806e0ebc00c87152916016cb54918d2306059c28784eb0aaa0b6403b4019803202a41308061006a194c2858599045a0ba4a2f925708b100d601b80610152098400c8053006a024c03782e1033e4524b38406f815200d4130801900a6024c1748459247e042a011c071004614dc6e940618152098400c80530566000c5b680250a8601849ad8fa280c3049c3008509111e3aba022c26109d9010e5658706803301141a18019015209840454011978a034c008401980f2018401b83af008a0d1403c80350152098417480992706002c00c969900850066285895300de006204cc0a9006a01e4022803704c20d141a18093014e02ac04c95171d7603c456584e48133484404c40ab806e00d492040a7845a0112049c26901261cbc3af82751dae3e12049c25f040a3e1c7f3407981520984022834300f2022e11680d680f300dc1d780a904c201141a2803501160b84012822d1fbe024c9c1800f21fa01e48968287002d01e6130816700f2471a049cfaf033d022e0548035008a0d14130803705d25aac130822d1fbe0264aa88faf2d3201ae7a181b8808b000c01a80a904c20acc1768025006e00041d783631fbe0c4c18884570ba62a0c5ce40358152098401a808b00a61cc403583450126011401b8413053e08b405880a71d7623cc65284e703d200340078ae10d2a161c106809a814f0984035809300a61cc4209829f05c208b405882a1006e0d1405384bd08da056a053c229245e395c04c809b9f4645641a5404581260d1439886530c0e257c34d8045013638cc22c81fb24ae00542e3833c8137194c174406b8e62098429a804b05ca088c14f81ef037a2db40128529097a11d4117405b806e0ebc8be84e1015209845b68cfd0c9a005a01ac0a904c200d41a2841305c2016c9c1800b045a5724060405b806a02a4130841305c20a7c15080370116014c353822d02b6173c04c825f069e) (q (ReplayFast.packedGroup 5 0x10a401280070476000c58580da8007263c001831320b1001e0008021000a00240798039000e000c0488025047601cc37081ff0f2e1fb498e86cd012e5a4437a9059088e4e62004c021000a0004015800912ae0b3c059807f004a0234531806504750026000802b001208ec012819122f1002601580050002002404f8007036201cc052861b018a121a004c00322f22ab416a8091014640f455e400780ae00160008019074e006c046928301ee10f4198804d015207749be803b004a4ea428d808b036643acb16920d008a1bd413d4001800a03dc005800111560012000c0090002001c0058005010e14ac04f82a700f21644006400b801600040028059000e021c0ac85072c6a48ac00780831b220bcc0d581a3024900360168141011e3aa410180848017002400380050002021c15383e702b20e9c1d4800b0082037c02e920d283e130c035400b854e05641d3898d2be5002600082f50009001e00380051156001407b80070002021c0ac8507054e0164b1a8423001e13746c881b305e5001e0028001010e0024005807700de0f9c211922b087a030426e84bf0a3620940d980eb000d002e0028001010e0a9a004c00501ee0004043815900ee01bc15383e7084648ac21e80c109ba146c06388251c7a06cc003d20700d100060008005026600141d48005000202a4b1a800f001a0a9c1a2850d0a0e01340d483e7079a0e9c453946129ca2ebc66f96a116490006002804d000a0f3415980a916da196c865801d082a138405d8001019e0202002c021000e002c0eb8009000a014c4c7802e800b001c00581d7001201540308011013e385c3608013000a018c22c90fb2dce2124877837915ea11444eb8e408027001c005805500225b84004806100ee017c03c8013006e0ebc2c8803300d20dcc0b34013801201dc91a400b801200a400491730012017c00380110012002c03b9235152e130c01f400b80220024009806f129a1e7c1f780cd006900260088007027e008400a8011000e027c005898f003e142c02584f109ea468431580090df6009400b904d07c231745cb809a801302dc3e180d300123afa00fc011131e007c7c0400b800e027c00a80230a16038400583ef09e2012a011c0070022027c6b9801502b201f44c78099075e0a8c15280bb02b5007e138830a802b00840088007013e005403b8051004602242c8801f289e00c422c802706923a5c0df919309123e0401e82c305b6011c42694c0804f009c7c040318112164401893ca807b01b40d28203162d00c60b3805b02ed008e00380150022014404f80b5131a513c73b803d00ba02b4011806908b23f7c0188ffa807b) (ReplayFast.packedGroup 0 0x21000a002407980010072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34736 : (runProg 6 (evenMask 217) (s34736,get4 s34736 0) p34736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h34 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34736 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3814,Z7396,(R u1 Z4 1)⟩,⟨(R u20 Z978 20),Z4835,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2087,(R Z5478 u102 102),Z2087,Z2087⟩,⟨Z3009,(R Z6032 u70 70),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z213 1),(R Z4092 u76 76),Z7686,(R u1 Z213 1)⟩,⟨(R u82 Z1323 82),(R Z4958 u76 76),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2343,(R (R Z5568 u106 106) u112 112),Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z6532 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z470,Z4452,Z470,Z470⟩,⟨(R Z1496 u94 94),(R Z5034 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2546 49),(R Z5690 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R Z6808 u34 34),Z3317,Z3317⟩⟩,⟨⟨Z704,(R Z4696 u112 112),Z704,Z704⟩,⟨Z1812,(R Z5150 u106 106),Z1812,Z1812⟩,⟨(R u63 Z2821 63),Z5788,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3595,(R (R Z7034 u70 70) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R (R Z7452 u34 34) u85 85),Z35⟩,⟨(R Z1154 u24 24),Z4856,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2143,(R Z5503 u112 112),Z2143,Z2143⟩,⟨(R u127 Z3050 127),Z6124,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,Z4145,(R (R Z7726 u44 44) u94 94),Z300⟩,⟨Z1376,(R (R Z4975 u76 76) u112 112),Z1376,Z1376⟩,⟨Z2360,Z5595,Z2360,Z2360⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6560 u34 34),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4519 u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1553,Z5088,Z1553,Z1553⟩,⟨(R u113 Z2633 113),Z5716,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,(R Z6844 u34 34),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z742 79),(R Z4741 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1856 104),(R Z5173 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z5810 u102 102),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3647,Z7117,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R Z7589 u34 34),(R u65 Z117 65)⟩,⟨Z1236,Z4880,Z1236,Z1236⟩,⟨Z2224,(R Z5525 u106 106),Z2224,Z2224⟩,⟨Z3100,Z6246,Z3100,Z3100⟩⟩,⟨⟨Z353,Z4332,(R (R Z7754 u34 34) u44 44),Z353⟩,⟨Z1401,(R (R Z4995 u76 76) u106 106),Z1401,Z1401⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5622 u102 102),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),(R Z6686 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z579,Z4588,Z579,Z579⟩,⟨(R Z1631 u24 24),Z5110,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2681,(R Z5735 u106 106),Z2681,Z2681⟩,⟨Z3439,(R (R Z6891 u34 34) u70 70),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z759 15),(R Z4759 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1917,(R Z5422 u102 102),Z1917,Z1917⟩,⟨(R u49 Z2932 49),(R Z5840 u106 106),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3701,Z7167,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4037,(R Z7640 u94 94),(R u20 Z160 20)⟩,⟨Z1288,(R Z4910 u76 76),Z1288,Z1288⟩,⟨Z2300,(R Z5547 u112 112),Z2300,Z2300⟩,⟨Z3120,(R Z6412 u34 34),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z423 1),Z4379,(R Z7843 u44 44),(R u1 Z423 1)⟩,⟨Z1427,(R (R Z5012 u76 76) u102 102),Z1427,Z1427⟩,⟨(R u49 Z2518 49),(R Z5654 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),Z6744,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4644,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5131 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2743 113),(R Z5756 u102 102),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R Z6979 u70 70),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4813,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2006 104),(R Z5450 u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2977,(R Z5864 u112 112),Z2977,Z2977⟩,⟨Z3749,(R Z7349 u94 94),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R (R Z7424 u34 34) u85 85),(R u1 Z18 1)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z4840 u102 102),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2099,(R Z5484 u112 112),Z2099,Z2099⟩,⟨(R Z3015 u106 106),(R (R Z6060 u70 70) u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z249,(R (R Z4108 u76 76) u112 112),(R (R Z7691 u34 34) u94 94),Z249⟩,⟨(R u82 Z1334 82),(R (R Z4962 u76 76) u112 112),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2348,(R Z5577 u112 112),Z2348,Z2348⟩,⟨Z3190,(R Z6538 u34 34),Z3190,Z3190⟩⟩,⟨⟨Z475,Z4472,Z475,Z475⟩,⟨Z1504,(R (R Z5039 u76 76) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2575 113),Z5701,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,(R Z6818 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R Z720 u94 94),(R Z4712 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1817,(R Z5157 u102 102),Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z5793 u102 102),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3603,(R Z7058 u34 34),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R (R Z7488 u85 85) u118 118),(R u65 Z63 65)⟩,⟨Z1174,(R Z4861 u106 106),Z1174,Z1174⟩,⟨(R (R Z2158 u34 34) u44 44),Z5507,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u127 Z3061 127),(R Z6132 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4160,(R Z7731 u94 94),(R u15 Z309 15)⟩,⟨Z1388,(R Z4979 u76 76),Z1388,Z1388⟩,⟨Z2364,Z5600,Z2364,Z2364⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6566 u34 34),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4528 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5093 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,(R Z5720 u102 102),Z2645,Z2645⟩,⟨Z3395,Z6853,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z746 79),(R Z4745 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1861 104),(R Z5177 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u104 Z2891 104),(R Z5814 u102 102),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3656,(R Z7128 u34 34),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3996,(R Z7594 u34 34),(R u65 Z128 65)⟩,⟨Z1260,(R Z4888 u106 106),Z1260,Z1260⟩,⟨Z2236,Z5532,Z2236,Z2236⟩,⟨Z3108,(R Z6256 u34 34),Z3108,Z3108⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4348,(R Z7758 u34 34),(R (R Z377 u24 24) u40 40)⟩,⟨(R u20 Z1405 20),(R Z5000 u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5634 u106 106) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6719 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4604 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1655 u94 94),Z5114,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2694,(R Z5743 u112 112),Z2694,Z2694⟩,⟨Z3460,(R (R Z6921 u70 70) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),Z4765,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),Z5428,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2947 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3710,(R Z7304 u85 85),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z180,(R Z4052 u76 76),(R Z7646 u34 34),Z180⟩,⟨Z1294,(R (R Z4914 u76 76) u106 106),Z1294,Z1294⟩,⟨Z2319,(R (R Z5552 u102 102) u106 106),Z2319,Z2319⟩,⟨Z3124,(R Z6455 u34 34),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4400,Z7850,(R u65 Z440 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5019 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),Z5661,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z6767,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4660 u106 106) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1785,Z5137,Z1785,Z1785⟩,⟨Z2765,Z5762,Z2765,Z2765⟩,⟨Z3542,(R (R Z6992 u34 34) u70 70),Z3542,Z3542⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4817 u102 102),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2029,(R Z5457 u106 106),Z2029,Z2029⟩,⟨Z2984,(R Z5870 u112 112),Z2984,Z2984⟩,⟨Z3760,(R Z7353 u34 34),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R (R (R Z7439 u44 44) u85 85) u94 94),(R u65 Z23 65)⟩,⟨(R Z1046 u22 22),Z4848,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2108,(R Z5489 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3019 63),(R Z6072 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z260,(R Z4116 u76 76),(R (R (R Z7695 u34 34) u94 94) u118 118),Z260⟩,⟨Z1363,(R Z4966 u76 76),Z1363,Z1363⟩,⟨Z2352,(R Z5583 u112 112),Z2352,Z2352⟩,⟨Z3197,(R Z6547 u34 34),Z3197,Z3197⟩⟩,⟨⟨Z484,Z4492,Z484,Z484⟩,⟨Z1512,(R Z5048 u76 76),Z1512,Z1512⟩,⟨(R u49 Z2597 49),Z5705,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R (R Z6829 u34 34) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),Z4728,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R Z5161 u102 102) u112 112),(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,⟨(R u127 Z2847 127),(R (R Z5797 u102 102) u106 106),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3615,(R Z7096 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,Z7575,(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4867,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2210 u44 44),(R Z5514 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3086,Z6148,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z331 79),(R Z4176 u112 112),(R (R Z7739 u34 34) u118 118),(R u79 Z331 79)⟩,⟨Z1393,(R (R Z4984 u76 76) u106 106),Z1393,Z1393⟩,⟨Z2368,Z5606,Z2368,Z2368⟩,⟨(R u63 Z3235 63),(R Z6624 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4544,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5100,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u20 Z2660 20),(R Z5724 u102 102),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3415,(R Z6875 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z750 79),(R Z4749 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z5186,Z1871,Z1871⟩,⟨(R u88 Z2903 88),(R Z5820 u106 106),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3670,(R Z7133 u34 34),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z4007,Z7620,Z141⟩,⟨Z1267,(R Z4899 u112 112),Z1267,Z1267⟩,⟨Z2241,Z5536,Z2241,Z2241⟩,⟨Z3112,(R (R Z6310 u34 34) u85 85),Z3112,Z3112⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4361,(R (R Z7762 u34 34) u44 44),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u20 Z1409 20),(R Z5004 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5640,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6727 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4620 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5120 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2698 u84 84),(R Z5747 u112 112),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3465,(R (R (R Z6936 u34 34) u70 70) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z767 15),Z4803,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1934,Z5432,Z1934,Z1934⟩,⟨(R u113 Z2956 113),(R Z5851 u106 106),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3722,(R Z7330 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4068 u76 76),(R (R Z7650 u34 34) u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨Z1301,(R Z4919 u76 76),Z1301,Z1301⟩,⟨Z2329,(R Z5556 u102 102),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z6476 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4420,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R (R Z5023 u76 76) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R Z5672 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z6775,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z679,(R Z4668 u106 106),Z679,Z679⟩,⟨Z1791,(R Z5141 u106 106),Z1791,Z1791⟩,⟨(R Z2777 u22 22),(R Z5773 u106 106),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3560,(R (R Z6997 u34 34) u70 70),Z3560,Z3560⟩⟩,⟨⟨Z961,Z4823,Z961,Z961⟩,⟨(R u104 Z2075 104),Z5461,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2990,Z5984,Z2990,Z2990⟩,⟨Z3764,(R Z7359 u34 34),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R (R (R Z7448 u34 34) u44 44) u85 85),(R u65 Z28 65)⟩,⟨Z1142,(R Z4852 u106 106),Z1142,Z1142⟩,⟨(R Z2133 u106 106),(R Z5493 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3036 63),(R Z6088 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z270 u22 22),Z4135,(R Z7720 u94 94),(R Z270 u22 22)⟩,⟨Z1369,(R (R Z4970 u76 76) u102 102),Z1369,Z1369⟩,⟨Z2356,Z5587,Z2356,Z2356⟩,⟨Z3201,(R Z6555 u34 34),Z3201,Z3201⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4508,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1521 u22 22),(R (R Z5053 u76 76) u112 112),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2622 113),(R Z5710 u106 106),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R (R Z6837 u94 94) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z732 15),(R Z4737 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1851 104),(R Z5165 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2855,(R (R Z5801 u102 102) u106 106),Z2855,Z2855⟩,⟨Z3619,(R Z7107 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R (R Z7583 u44 44) u94 94),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4873 u102 102),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2217,Z5520,Z2217,Z2217⟩,⟨(R Z3095 u44 44),Z6156,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),Z4316,(R Z7744 u34 34),(R u79 Z343 79)⟩,⟨Z1397,(R Z4990 u76 76),Z1397,Z1397⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z5614,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3241 63),(R Z6680 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4552,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1627 u24 24),Z5104,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u20 Z2666 20),Z5731,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3433,(R Z6879 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z754 79),Z4755,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,Z5190,Z1896,Z1896⟩,⟨(R u49 Z2920 49),(R Z5832 u112 112),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3684,(R Z7163 u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4024 u106 106),(R (R Z7633 u34 34) u94 94),(R u20 Z153 20)⟩,⟨(R Z1283 u81 81),(R Z4906 u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5540,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3116,Z6404,Z3116,Z3116⟩⟩,⟨⟨Z406,Z4372,(R (R Z7766 u34 34) u118 118),Z406⟩,⟨Z1413,(R (R Z5008 u76 76) u112 112),Z1413,Z1413⟩,⟨(R Z2478 u40 40),Z5650,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),Z6736,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4633 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5126,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2707 49),Z5751,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3515,(R (R Z6971 u70 70) u94 94),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z792 79),(R Z4809 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z5442,Z1977,Z1977⟩,⟨Z2966,(R Z5859 u112 112),Z2966,Z2966⟩,⟨Z3739,(R Z7341 u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4079 u76 76),(R Z7681 u44 44),(R u1 Z195 1)⟩,⟨(R u82 Z1316 82),(R Z4954 u76 76),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2339,(R Z5562 u112 112),Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R (R Z6495 u34 34) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,(R Z4436 u102 102),Z459,Z459⟩,⟨Z1473,(R (R Z5027 u76 76) u102 102),Z1473,Z1473⟩,⟨(R u113 Z2537 113),(R Z5677 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R (R Z6788 u44 44) u85 85),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z691,Z4684,Z691,Z691⟩,⟨Z1800,Z5145,Z1800,Z1800⟩,⟨(R u63 Z2808 63),(R Z5784 u112 112),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3575,(R Z7013 u70 70),Z3575,Z3575⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z4827,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5469 u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2998,(R Z5992 u34 34),Z2998,Z2998⟩,⟨Z3773,(R Z7389 u44 44),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R (R Z7413 u34 34) u85 85),(R u1 Z12 1)⟩,⟨(R u20 Z979 20),Z4836,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2089,(R Z5479 u102 102),Z2089,Z2089⟩,⟨(R Z3012 u106 106),(R Z6038 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4096 u76 76) u106 106),(R Z7687 u118 118),(R u65 Z233 65)⟩,⟨Z1324,(R (R Z4959 u76 76) u106 106),Z1324,Z1324⟩,⟨Z2344,(R Z5569 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R Z6534 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z471,(R Z4456 u112 112),Z471,Z471⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5036 u76 76) u106 106),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2569 113),(R Z5691 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,(R Z6813 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z710,Z4700,Z710,Z710⟩,⟨Z1813,(R Z5153 u112 112),Z1813,Z1813⟩,⟨(R u63 Z2824 63),(R (R Z5789 u102 102) u106 106),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3598,(R (R Z7036 u70 70) u118 118),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R Z7476 u85 85),(R u1 Z36 1)⟩,⟨(R u88 Z1161 88),Z4857,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2146,(R Z5504 u112 112),Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z6128 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4148,(R Z7727 u94 94),(R u15 Z302 15)⟩,⟨Z1381,(R Z4976 u76 76),Z1381,Z1381⟩,⟨Z2361,Z5597,Z2361,Z2361⟩,⟨(R Z3226 u94 94),(R (R Z6562 u34 34) u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z512,(R Z4520 u102 102),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5089,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z5717 u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,(R Z6845 u34 34),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4742 u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1857 104),(R (R Z5174 u106 106) u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z5811 u102 102) u112 112),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3649,(R (R Z7118 u34 34) u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3976 u76 76),(R Z7591 u34 34),(R u65 Z118 65)⟩,⟨Z1256,(R Z4883 u106 106),Z1256,Z1256⟩,⟨Z2225,(R Z5528 u112 112),Z2225,Z2225⟩,⟨Z3101,(R Z6250 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z354,(R Z4336 u102 102),(R Z7755 u34 34),Z354⟩,⟨(R u20 Z1402 20),(R Z4997 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z5623 u102 102),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R Z6688 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z586,(R Z4592 u102 102),Z586,Z586⟩,⟨(R u88 Z1649 88),(R Z5111 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2684,(R Z5736 u106 106),Z2684,Z2684⟩,⟨Z3452,(R (R Z6896 u44 44) u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z760 15),(R Z4761 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),Z5423,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3703,(R Z7168 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4039,(R (R Z7641 u94 94) u118 118),(R u20 Z161 20)⟩,⟨Z1289,(R Z4911 u76 76),Z1289,Z1289⟩,⟨Z2312,Z5548,Z2312,Z2312⟩,⟨Z3121,(R Z6430 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R u1 Z426 1),Z4380,(R Z7845 u44 44),(R u1 Z426 1)⟩,⟨Z1433,(R (R Z5014 u76 76) u106 106),Z1433,Z1433⟩,⟨(R u49 Z2522 49),(R Z5656 u106 106),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3267 63),Z6745,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4648,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,(R Z5134 u112 112),Z1765,Z1765⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z5757 u102 102) u112 112),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3525,(R (R (R Z6982 u34 34) u70 70) u94 94),Z3525,Z3525⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z4814,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u104 Z2007 104),Z5454,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2978,(R Z5865 u112 112),Z2978,Z2978⟩,⟨Z3756,(R Z7350 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R Z7426 u85 85),(R u65 Z19 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4842 u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2102,Z5485,Z2102,Z2102⟩,⟨(R Z3016 u106 106),(R (R Z6062 u34 34) u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z251,(R Z4109 u76 76),(R (R (R Z7692 u34 34) u44 44) u94 94),Z251⟩,⟨(R Z1337 u94 94),(R Z4963 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2349,Z5579,Z2349,Z2349⟩,⟨Z3194,(R Z6539 u34 34),Z3194,Z3194⟩⟩,⟨⟨Z478,(R Z4480 u102 102),Z478,Z478⟩,⟨Z1506,(R (R Z5040 u76 76) u106 106),Z1506,Z1506⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5702 u112 112),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3324,(R Z6819 u34 34),Z3324,Z3324⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4716 u112 112),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1818,(R (R Z5158 u102 102) u106 106),Z1818,Z1818⟩,⟨(R u127 Z2840 127),(R Z5794 u102 102),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3604,(R Z7063 u44 44),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3866,(R Z7567 u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1181 u85 85),(R Z4864 u112 112),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2159 u44 44),Z5508,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3062 127),Z6136,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4164 u106 106),(R Z7733 u34 34),(R u15 Z314 15)⟩,⟨Z1389,(R Z4980 u76 76),Z1389,Z1389⟩,⟨Z2365,(R Z5601 u106 106),Z2365,Z2365⟩,⟨(R u63 Z3232 63),(R Z6567 u34 34),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4532,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5095 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,(R (R Z5721 u102 102) u112 112),Z2647,Z2647⟩,⟨Z3397,(R Z6858 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),(R Z4746 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1862 104),Z5178,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u88 Z2892 88),(R Z5815 u102 102),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3661,(R Z7129 u34 34),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R (R Z7595 u34 34) u118 118),(R u65 Z129 65)⟩,⟨Z1262,(R Z4890 u112 112),Z1262,Z1262⟩,⟨Z2237,(R Z5533 u102 102),Z2237,Z2237⟩,⟨Z3109,(R Z6276 u44 44),Z3109,Z3109⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4352,(R (R Z7759 u34 34) u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨Z1406,(R Z5001 u76 76),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5635 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z6720 u70 70) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4608 u102 102) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5115,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2695 u84 84),Z5744,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3462,(R (R Z6922 u34 34) u70 70),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z764 15),Z4767,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,Z5429,Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3716,Z7320,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4061 u76 76),(R (R Z7647 u34 34) u44 44),(R (R Z188 u76 76) u84 84)⟩,⟨Z1295,(R Z4915 u76 76),Z1295,Z1295⟩,⟨Z2326,(R Z5553 u102 102),Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R Z6456 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4404,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5020 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),Z5662,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R Z6768 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4661 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,Z5138,Z1786,Z1786⟩,⟨Z2767,(R (R Z5770 u106 106) u112 112),Z2767,Z2767⟩,⟨Z3553,(R (R Z6993 u34 34) u70 70),Z3553,Z3553⟩⟩,⟨⟨Z917,Z4818,Z917,Z917⟩,⟨(R u104 Z2062 104),Z5458,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2987,(R Z5871 u112 112),Z2987,Z2987⟩,⟨Z3761,(R Z7354 u34 34),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R (R Z7444 u34 34) u85 85),(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),Z4849,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2121,(R (R Z5490 u106 106) u112 112),Z2121,Z2121⟩,⟨(R u63 Z3023 63),(R (R Z6082 u44 44) u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z262,(R Z4120 u76 76),(R (R Z7696 u34 34) u94 94),Z262⟩,⟨Z1364,(R Z4967 u76 76),Z1364,Z1364⟩,⟨Z2353,Z5584,Z2353,Z2353⟩,⟨Z3198,(R Z6548 u34 34),Z3198,Z3198⟩⟩,⟨⟨Z491,Z4496,Z491,Z491⟩,⟨Z1513,(R Z5050 u76 76),Z1513,Z1513⟩,⟨(R u49 Z2598 49),Z5706,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3335,(R (R Z6834 u44 44) u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z728 15),Z4732,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1845 104),(R Z5162 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2849 127),(R (R (R Z5798 u102 102) u106 106) u112 112),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3616,(R Z7097 u34 34),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3878,(R Z7576 u118 118),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 Z1218 88),(R (R Z4869 u102 102) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2211 u44 44),(R Z5517 u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3092 u44 44),(R Z6150 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),Z4180,(R Z7740 u34 34),(R u79 Z335 79)⟩,⟨Z1394,(R (R Z4987 u76 76) u112 112),Z1394,Z1394⟩,⟨Z2369,Z5607,Z2369,Z2369⟩,⟨(R u63 Z3236 63),(R Z6656 u44 44),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4545,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,Z5101,Z1606,Z1606⟩,⟨(R u20 Z2662 20),(R Z5728 u112 112),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3418,(R (R Z6876 u44 44) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z751 79),(R Z4750 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,(R Z5187 u112 112),Z1873,Z1873⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z5822 u106 106),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3672,(R Z7134 u34 34),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z146,Z4008,(R (R Z7625 u44 44) u118 118),Z146⟩,⟨Z1268,(R Z4900 u112 112),Z1268,Z1268⟩,⟨Z2276,Z5537,Z2276,Z2276⟩,⟨Z3113,(R (R Z6311 u34 34) u85 85),Z3113,Z3113⟩⟩,⟨⟨(R u104 Z397 104),Z4363,(R Z7763 u34 34),(R u104 Z397 104)⟩,⟨Z1410,(R (R Z5005 u76 76) u106 106),Z1410,Z1410⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5647 u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),(R Z6728 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4624 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5123 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2699 u84 84),(R Z5748 u112 112),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3467,(R (R Z6961 u34 34) u70 70),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z768 15),(R Z4804 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1944,(R Z5434 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2958 113),(R Z5852 u106 106),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3733,(R Z7332 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4072 u76 76),(R Z7651 u34 34),(R (R Z192 u76 76) u84 84)⟩,⟨Z1304,(R Z4920 u76 76),Z1304,Z1304⟩,⟨Z2330,(R Z5557 u102 102),Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z6480,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4424,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1456,(R (R Z5024 u76 76) u102 102),Z1456,Z1456⟩,⟨(R u113 Z2532 113),(R (R Z5673 u102 102) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),(R Z6777 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,(R Z4672 u106 106),Z688,Z688⟩,⟨Z1796,Z5142,Z1796,Z1796⟩,⟨(R Z2778 u22 22),Z5774,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3561,(R (R Z6998 u34 34) u70 70),Z3561,Z3561⟩⟩,⟨⟨Z962,Z4824,Z962,Z962⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z5462,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z2991,(R Z5988 u94 94),Z2991,Z2991⟩,⟨Z3765,(R (R Z7360 u34 34) u118 118),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3848,(R (R Z7449 u34 34) u85 85),(R u65 Z30 65)⟩,⟨(R Z1150 u24 24),Z4853,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2134 u106 106),Z5496,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),(R (R Z6096 u70 70) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z271 u22 22),Z4136,(R (R Z7723 u44 44) u94 94),(R Z271 u22 22)⟩,⟨Z1370,(R (R Z4972 u76 76) u106 106),Z1370,Z1370⟩,⟨Z2357,(R Z5589 u102 102),Z2357,Z2357⟩,⟨Z3209,(R Z6556 u34 34),Z3209,Z3209⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4512,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1522 u22 22),(R Z5054 u76 76),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2623 113),(R Z5713 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3373,(R Z6840 u34 34),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z735 15),(R Z4738 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1852,(R Z5168 u112 112),Z1852,Z1852⟩,⟨Z2859,(R Z5802 u102 102),Z2859,Z2859⟩,⟨Z3620,(R Z7108 u34 34),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R Z7585 u94 94),(R u1 Z104 1)⟩,⟨(R u88 Z1228 88),(R Z4874 u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2218,Z5521,Z2218,Z2218⟩,⟨(R Z3096 u44 44),Z6168,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4320,(R Z7745 u34 34),(R u79 Z344 79)⟩,⟨Z1398,(R Z4991 u76 76),Z1398,Z1398⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R Z5618 u102 102) u106 106),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3244 63),(R (R Z6682 u44 44) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4576 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1628 u24 24),Z5105,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u20 Z2667 20),(R Z5732 u106 106),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3434,(R Z6881 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z755 79),Z4756,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,Z5191,Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R Z5833 u112 112),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,(R Z7164 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4028,(R Z7635 u94 94),(R u20 Z155 20)⟩,⟨(R Z1285 u81 81),(R Z4907 u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R Z2293 u76 76) u112 112),Z5541,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3117,(R Z6408 u94 94),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z414 1),Z4375,(R Z7767 u34 34),(R u1 Z414 1)⟩,⟨(R u20 Z1414 20),(R Z5009 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5651,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3263 127),(R Z6737 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4635 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5127,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2713 49),Z5752,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3517,(R (R Z6972 u34 34) u70 70),Z3517,Z3517⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4810,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z2001 u40 40),Z5443,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2968,Z5860,Z2968,Z2968⟩,⟨Z3742,Z7342,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4080 u76 76),(R Z7683 u118 118),(R u1 Z199 1)⟩,⟨Z1317,(R Z4955 u76 76),Z1317,Z1317⟩,⟨Z2340,Z5563,Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R (R Z6496 u34 34) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z460,Z4440,Z460,Z460⟩,⟨Z1492,(R (R Z5028 u76 76) u102 102),Z1492,Z1492⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z5678 u102 102),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3297 127),(R Z6790 u85 85),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z693,Z4688,Z693,Z693⟩,⟨Z1808,Z5146,Z1808,Z1808⟩,⟨(R u63 Z2811 63),(R Z5785 u112 112),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3578,(R (R Z7027 u44 44) u70 70),Z3578,Z3578⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z4829 u102 102),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z5471,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨Z3002,(R Z6011 u44 44),Z3002,Z3002⟩,⟨Z3774,(R (R Z7390 u44 44) u118 118),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3817,(R Z7420 u85 85),(R u1 Z14 1)⟩,⟨(R u20 Z980 20),Z4837,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2090,(R Z5480 u102 102),Z2090,Z2090⟩,⟨Z3013,(R (R Z6044 u70 70) u85 85),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z238 65),(R Z4100 u76 76),(R (R Z7688 u34 34) u94 94),(R u65 Z238 65)⟩,⟨(R u82 Z1328 82),(R Z4960 u76 76),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2345,(R Z5570 u106 106),Z2345,Z2345⟩,⟨Z3175,(R Z6535 u34 34),Z3175,Z3175⟩⟩,⟨⟨Z472,Z4460,Z472,Z472⟩,⟨Z1501,(R (R Z5037 u76 76) u106 106),Z1501,Z1501⟩,⟨(R u113 Z2570 113),(R Z5692 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3319,(R Z6816 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4704,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1814,Z5154,Z1814,Z1814⟩,⟨(R u63 Z2826 63),(R Z5791 u102 102),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3601,Z7055,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R (R (R Z7481 u44 44) u85 85) u118 118),(R u1 Z37 1)⟩,⟨(R u88 Z1162 88),Z4858,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2155,(R Z5505 u112 112),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R Z6130 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4152,(R Z7729 u94 94),(R u15 Z305 15)⟩,⟨Z1382,(R Z4977 u76 76),Z1382,Z1382⟩,⟨Z2362,Z5598,Z2362,Z2362⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z6563 u34 34) u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z513 15),Z4524,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5090,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z5718 u102 102) u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3393,(R (R Z6846 u34 34) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z744 79),(R Z4743 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1858,(R Z5175 u106 106),Z1858,Z1858⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z5812 u102 102) u112 112),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3651,(R (R Z7123 u44 44) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3980,(R (R Z7592 u34 34) u44 44),(R u65 Z126 65)⟩,⟨Z1257,(R (R Z4885 u106 106) u112 112),Z1257,Z1257⟩,⟨Z2230,Z5529,Z2230,Z2230⟩,⟨Z3106,(R Z6254 u34 34),Z3106,Z3106⟩⟩,⟨⟨(R Z375 u40 40),Z4340,(R Z7756 u34 34),(R Z375 u40 40)⟩,⟨(R u20 Z1403 20),(R (R Z4998 u76 76) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5624 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6713 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4596 u102 102) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u88 Z1650 88),Z5112,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2687,(R Z5737 u106 106),Z2687,Z2687⟩,⟨Z3456,(R Z6919 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z761 15),Z4762,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1919 u102 102),(R Z5424 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2943 113),(R Z5844 u106 106),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3706,(R Z7170 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z163,Z4040,(R Z7642 u94 94),Z163⟩,⟨Z1291,(R (R Z4912 u76 76) u102 102),Z1291,Z1291⟩,⟨Z2313,Z5549,Z2313,Z2313⟩,⟨Z3122,(R Z6452 u94 94),Z3122,Z3122⟩⟩,⟨⟨(R u65 Z434 65),Z4384,(R (R Z7846 u44 44) u118 118),(R u65 Z434 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5017 u76 76) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2524 49),(R Z5659 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),Z6747,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4652 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1770,Z5135,Z1770,Z1770⟩,⟨Z2755,(R Z5758 u102 102),Z2755,Z2755⟩,⟨Z3536,(R (R (R Z6987 u44 44) u70 70) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z4815,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u104 Z2009 104),(R Z5455 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2979,Z5866,Z2979,Z2979⟩,⟨Z3758,(R (R Z7351 u94 94) u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R Z7431 u85 85),(R u65 Z20 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z4845 u112 112),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z2104,Z5486,Z2104,Z2104⟩,⟨(R Z3017 u106 106),(R (R Z6063 u34 34) u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z256,(R Z4111 u76 76),(R (R Z7693 u34 34) u94 94),Z256⟩,⟨Z1341,(R Z4964 u76 76),Z1341,Z1341⟩,⟨Z2350,(R Z5581 u112 112),Z2350,Z2350⟩,⟨Z3195,(R Z6540 u34 34),Z3195,Z3195⟩⟩,⟨⟨Z480,Z4484,Z480,Z480⟩,⟨Z1507,(R (R Z5041 u76 76) u106 106),Z1507,Z1507⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5703 u112 112),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3325,(R Z6824 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4720 u112 112),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1828,(R Z5159 u102 102),Z1828,Z1828⟩,⟨(R u127 Z2841 127),(R Z5795 u102 102),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3613,(R (R Z7072 u34 34) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R Z7568 u34 34),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4865,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R Z2162 u34 34) u44 44),Z5510,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u127 Z3063 127),Z6140,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4168,(R (R Z7736 u34 34) u44 44),(R u15 Z320 15)⟩,⟨Z1390,(R Z4981 u76 76),Z1390,Z1390⟩,⟨Z2366,(R Z5604 u112 112),Z2366,Z2366⟩,⟨(R u63 Z3233 63),(R Z6568 u34 34),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4536,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5098 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u20 Z2654 20),(R Z5722 u102 102),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3399,(R Z6869 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4747 u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1863 104),(R Z5179 u112 112),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z5816 u102 102),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3666,(R Z7131 u34 34),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R Z7596 u34 34),(R u65 Z130 65)⟩,⟨Z1264,Z4891,Z1264,Z1264⟩,⟨Z2238,Z5534,Z2238,Z2238⟩,⟨Z3110,(R Z6286 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4356 u112 112),(R (R Z7760 u34 34) u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨Z1407,(R Z5002 u76 76),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5636 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z6721 u34 34) u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4612 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5116,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2696 u84 84),Z5745,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3463,(R (R Z6927 u44 44) u70 70),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z765 15),Z4799,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1932,Z5430,Z1932,Z1932⟩,⟨(R u113 Z2953 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3718,(R Z7321 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4063 u76 76),(R Z7648 u34 34),(R Z189 u76 76)⟩,⟨Z1298,(R (R Z4917 u76 76) u112 112),Z1298,Z1298⟩,⟨Z2327,(R Z5554 u102 102),Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R Z6474 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4408 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5021 u76 76) u102 102),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2528 113),(R Z5663 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R Z6769 u34 34),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z669,(R Z4663 u106 106),Z669,Z669⟩,⟨Z1788,(R Z5139 u102 102),Z1788,Z1788⟩,⟨(R Z2775 u22 22),(R Z5771 u106 106),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3557,(R (R Z6995 u34 34) u70 70),Z3557,Z3557⟩⟩,⟨⟨(R u20 Z922 20),(R Z4819 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z2063 104),Z5459,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2988,Z5872,Z2988,Z2988⟩,⟨Z3762,(R Z7356 u34 34),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R (R Z7445 u34 34) u85 85),(R u65 Z25 65)⟩,⟨Z1129,(R Z4850 u102 102),Z1129,Z1129⟩,⟨(R Z2130 u106 106),(R Z5491 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),(R (R Z6083 u44 44) u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4131,(R Z7706 u94 94),(R Z268 u22 22)⟩,⟨Z1366,(R Z4968 u76 76),Z1366,Z1366⟩,⟨Z2354,Z5585,Z2354,Z2354⟩,⟨Z3199,(R (R Z6551 u34 34) u44 44),Z3199,Z3199⟩⟩,⟨⟨Z502,(R Z4500 u112 112),Z502,Z502⟩,⟨Z1516,(R (R Z5051 u76 76) u112 112),Z1516,Z1516⟩,⟨(R u49 Z2610 49),Z5707,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3341,(R Z6835 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z730 15),(R Z4733 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z1849 104),(R Z5163 u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2850 127),(R (R Z5799 u102 102) u106 106),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3617,(R Z7102 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7577,Z88⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4870 u102 102),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2212 u44 44),Z5518,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3093,(R Z6151 u44 44),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z340 79),Z4184,(R Z7742 u34 34),(R u79 Z340 79)⟩,⟨Z1395,(R Z4988 u76 76),Z1395,Z1395⟩,⟨Z2372,(R Z5608 u102 102),Z2372,Z2372⟩,⟨(R u63 Z3237 63),(R Z6676 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4547,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1618,Z5102,Z1618,Z1618⟩,⟨Z2664,Z5729,Z2664,Z2664⟩,⟨Z3420,(R Z6877 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z752 79),Z4753,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1886,(R Z5188 u112 112),Z1886,Z1886⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z5824 u112 112),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3680,(R (R Z7135 u34 34) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4012,(R Z7626 u44 44),(R u20 Z147 20)⟩,⟨Z1273,Z4901,Z1273,Z1273⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5538 u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3114,(R (R Z6312 u34 34) u85 85),Z3114,Z3114⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4364,(R (R Z7764 u34 34) u118 118),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u20 Z1411 20),(R Z5006 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5648 u112 112),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3259 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4628,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5124,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z5749 u112 112),Z2700,Z2700⟩,⟨Z3508,(R Z6965 u70 70),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z786 79),Z4805,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1945 u34 34) u40 40),(R Z5436 u106 106),(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨Z2961,(R Z5853 u112 112),Z2961,Z2961⟩,⟨Z3735,(R Z7333 u34 34),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4076 u76 76),(R Z7676 u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨Z1307,(R Z4952 u76 76),Z1307,Z1307⟩,⟨Z2331,(R Z5558 u102 102),Z2331,Z2331⟩,⟨(R u127 Z3152 127),Z6492,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4428,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z5674 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z6778,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,Z4676,Z689,Z689⟩,⟨Z1797,Z5143,Z1797,Z1797⟩,⟨(R Z2779 u22 22),(R Z5775 u112 112),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3566,(R (R (R Z6999 u34 34) u70 70) u118 118),Z3566,Z3566⟩⟩,⟨⟨Z963,Z4825,Z963,Z963⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z5463,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z2992,(R Z5990 u34 34),Z2992,Z2992⟩,⟨Z3767,(R Z7361 u34 34),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3849,(R (R Z7450 u34 34) u85 85),(R u65 Z32 65)⟩,⟨(R Z1151 u24 24),Z4854,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,Z5497,Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6106,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4140,(R (R Z7724 u44 44) u94 94),(R Z272 u22 22)⟩,⟨Z1371,(R Z4973 u76 76),Z1371,Z1371⟩,⟨Z2358,Z5590,Z2358,Z2358⟩,⟨Z3215,(R Z6558 u34 34),Z3215,Z3215⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4516,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1525 u22 22),(R Z5055 u76 76),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2624 113),Z5714,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3375,(R Z6842 u34 34),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z739 15),(R Z4739 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1854,Z5171,Z1854,Z1854⟩,⟨Z2870,(R (R Z5803 u102 102) u112 112),Z2870,Z2870⟩,⟨Z3642,(R Z7113 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R Z7587 u94 94),(R u65 Z115 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4875 u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2219,Z5522,Z2219,Z2219⟩,⟨(R Z3097 u44 44),(R Z6234 u85 85),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4324,(R (R Z7746 u34 34) u118 118),(R u79 Z346 79)⟩,⟨(R u20 Z1399 20),(R Z4992 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5619 u102 102),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3247 63),(R (R Z6683 u44 44) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4580,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1629,(R Z5106 u102 102),Z1629,Z1629⟩,⟨Z2668,(R Z5733 u106 106),Z2668,Z2668⟩,⟨Z3436,Z6882,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z757 79),Z4757,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,Z5192,Z1912,Z1912⟩,⟨(R u49 Z2927 49),(R Z5834 u112 112),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3697,(R (R Z7165 u44 44) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4032,(R (R Z7638 u44 44) u94 94),(R u20 Z158 20)⟩,⟨(R Z1286 u81 81),(R Z4908 u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5542 u102 102),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3118,(R Z6410 u34 34),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z415 1),Z4376,(R (R Z7768 u34 34) u118 118),(R u1 Z415 1)⟩,⟨Z1421,(R Z5010 u76 76),Z1421,Z1421⟩,⟨(R u49 Z2510 49),Z5652,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R Z6738 u34 34),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),(R Z4636 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1761 u102 102),Z5128,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2719 49),(R (R Z5754 u102 102) u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,(R (R Z6977 u44 44) u70 70),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4811,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5445 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2971,Z5861,Z2971,Z2971⟩,⟨Z3745,(R (R Z7343 u34 34) u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4084 u76 76),Z7684,(R u1 Z200 1)⟩,⟨Z1318,(R Z4956 u76 76),Z1318,Z1318⟩,⟨Z2341,Z5564,Z2341,Z2341⟩,⟨(R u127 Z3163 127),(R (R Z6514 u44 44) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z463,(R Z4444 u106 106),Z463,Z463⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5029 u76 76) u106 106),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2542 49),(R Z5679 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3299 127),(R (R Z6791 u85 85) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z694,Z4692,Z694,Z694⟩,⟨Z1809,Z5147,Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z5786,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3579,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3579,Z3579⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z4831 u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2083,(R (R Z5474 u102 102) u106 106),Z2083,Z2083⟩,⟨Z3004,(R Z6012 u44 44),Z3004,Z3004⟩,⟨Z3793,Z7392,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R (R Z7423 u85 85) u94 94),(R u1 Z15 1)⟩,⟨(R u20 Z990 20),Z4838,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2096,(R Z5481 u106 106),Z2096,Z2096⟩,⟨(R Z3014 u106 106),(R Z6052 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4104 u76 76),(R (R Z7689 u34 34) u94 94),(R (R Z244 u70 70) u85 85)⟩,⟨(R u82 Z1329 82),(R Z4961 u76 76),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2347,(R Z5571 u106 106),Z2347,Z2347⟩,⟨Z3177,(R Z6536 u34 34),Z3177,Z3177⟩⟩,⟨⟨Z474,Z4468,Z474,Z474⟩,⟨Z1503,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1503,Z1503⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z5698 u112 112),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3320,Z6817,Z3320,Z3320⟩⟩,⟨⟨(R Z719 u70 70),Z4708,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1815,Z5156,Z1815,Z1815⟩,⟨(R u127 Z2834 127),(R (R Z5792 u102 102) u112 112),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3602,(R Z7057 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R (R Z7486 u85 85) u118 118),(R u1 Z40 1)⟩,⟨(R u88 Z1165 88),(R Z4859 u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2157 u34 34) u44 44),Z5506,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u127 Z3057 127),(R Z6131 u34 34),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4156 u102 102),(R (R Z7730 u94 94) u118 118),(R u15 Z308 15)⟩,⟨Z1387,(R Z4978 u76 76),Z1387,Z1387⟩,⟨Z2363,(R Z5599 u102 102),Z2363,Z2363⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z6564 u34 34) u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4525 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5091,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z5719 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3394,(R Z6847 u34 34),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4744 u76 76) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1859,(R Z5176 u106 106),Z1859,Z1859⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z5813 u102 102) u112 112),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3654,(R Z7127 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R Z7593 u34 34),(R u65 Z127 65)⟩,⟨Z1259,(R Z4886 u106 106),Z1259,Z1259⟩,⟨Z2235,Z5531,Z2235,Z2235⟩,⟨Z3107,(R Z6255 u34 34),Z3107,Z3107⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4344 u106 106),(R (R Z7757 u34 34) u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1404,(R Z4999 u76 76),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5631,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6715 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4600 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u88 Z1652 88),Z5113,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2690,(R Z5739 u112 112),Z2690,Z2690⟩,⟨Z3458,(R Z6920 u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z762 15),(R Z4764 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),(R Z5427 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2946 113),(R Z5846 u106 106),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3708,(R Z7295 u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z174,Z4044,(R Z7644 u34 34),Z174⟩,⟨Z1292,(R Z4913 u76 76),Z1292,Z1292⟩,⟨Z2318,Z5550,Z2318,Z2318⟩,⟨Z3123,(R Z6454 u34 34),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z437 65),(R Z4396 u106 106),(R (R Z7848 u44 44) u118 118),(R u65 Z437 65)⟩,⟨(R Z1442 u84 84),(R Z5018 u76 76),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2525 113),Z5660,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z6764 u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4656 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1783,Z5136,Z1783,Z1783⟩,⟨Z2764,(R Z5760 u102 102),Z2764,Z2764⟩,⟨Z3539,(R (R Z6989 u70 70) u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),Z4816,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u104 Z2010 104),Z5456,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2981,(R Z5869 u112 112),Z2981,Z2981⟩,⟨Z3759,(R Z7352 u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R (R (R Z7434 u34 34) u85 85) u94 94),(R u65 Z21 65)⟩,⟨(R Z1045 u22 22),Z4846,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2107,(R Z5488 u106 106),Z2107,Z2107⟩,⟨Z3018,(R (R Z6064 u34 34) u70 70),Z3018,Z3018⟩⟩,⟨⟨Z258,(R Z4112 u76 76),(R (R Z7694 u34 34) u94 94),Z258⟩,⟨Z1343,(R Z4965 u76 76),Z1343,Z1343⟩,⟨Z2351,(R Z5582 u112 112),Z2351,Z2351⟩,⟨Z3196,(R Z6546 u34 34),Z3196,Z3196⟩⟩,⟨⟨Z483,(R Z4488 u106 106),Z483,Z483⟩,⟨Z1510,(R Z5044 u76 76),Z1510,Z1510⟩,⟨Z2594,(R Z5704 u112 112),Z2594,Z2594⟩,⟨Z3326,Z6826,Z3326,Z3326⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4724,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5160 u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2846 127),(R (R Z5796 u102 102) u106 106),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3614,Z7095,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3874,(R Z7573 u44 44),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4866,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2189,(R Z5512 u102 102),Z2189,Z2189⟩,⟨Z3071,Z6147,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z328 79),Z4172,(R Z7737 u34 34),(R u79 Z328 79)⟩,⟨Z1392,(R (R Z4982 u76 76) u102 102),Z1392,Z1392⟩,⟨Z2367,Z5605,Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R Z6612 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4540 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5099,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u20 Z2656 20),(R Z5723 u102 102),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3412,(R Z6874 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),(R Z4748 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1868,(R Z5183 u112 112),Z1868,Z1868⟩,⟨(R u104 Z2902 104),(R (R Z5819 u106 106) u112 112),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3668,(R (R Z7132 u34 34) u44 44),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z139,Z4005,Z7606,Z139⟩,⟨Z1265,(R Z4898 u112 112),Z1265,Z1265⟩,⟨Z2240,(R Z5535 u106 106),Z2240,Z2240⟩,⟨Z3111,Z6290,Z3111,Z3111⟩⟩,⟨⟨(R u104 Z386 104),Z4360,(R (R (R Z7761 u34 34) u44 44) u118 118),(R u104 Z386 104)⟩,⟨(R u20 Z1408 20),(R (R Z5003 u76 76) u102 102),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5637 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z6726 u44 44) u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,(R Z4616 u102 102),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5118 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2697 u84 84),Z5746,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3464,(R Z6929 u70 70),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z766 15),Z4800,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1933,Z5431,Z1933,Z1933⟩,⟨(R u113 Z2955 113),(R Z5850 u106 106),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3719,(R Z7322 u34 34),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4064 u76 76),(R Z7649 u34 34),(R Z190 u84 84)⟩,⟨Z1300,(R Z4918 u76 76),Z1300,Z1300⟩,⟨Z2328,(R (R Z5555 u102 102) u112 112),Z2328,Z2328⟩,⟨(R u63 Z3137 63),(R Z6475 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4412,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z5669,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R Z6774 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,(R Z4664 u106 106),Z671,Z671⟩,⟨Z1789,Z5140,Z1789,Z1789⟩,⟨(R Z2776 u22 22),(R Z5772 u106 106),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3559,(R (R (R Z6996 u34 34) u44 44) u70 70),Z3559,Z3559⟩⟩,⟨⟨Z960,(R Z4822 u112 112),Z960,Z960⟩,⟨(R u104 Z2066 104),(R Z5460 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2989,(R Z5915 u34 34),Z2989,Z2989⟩,⟨Z3763,(R (R Z7357 u34 34) u44 44),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,(R (R Z7447 u34 34) u85 85),(R u65 Z27 65)⟩,⟨Z1141,Z4851,Z1141,Z1141⟩,⟨(R Z2131 u106 106),(R Z5492 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),(R (R Z6084 u44 44) u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z269,Z4132,(R Z7719 u94 94),Z269⟩,⟨Z1367,(R Z4969 u76 76),Z1367,Z1367⟩,⟨Z2355,Z5586,Z2355,Z2355⟩,⟨Z3200,(R (R Z6552 u34 34) u44 44),Z3200,Z3200⟩⟩,⟨⟨(R Z506 u76 76),Z4504,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1519,(R (R Z5052 u76 76) u112 112),Z1519,Z1519⟩,⟨(R u113 Z2621 113),(R Z5708 u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R Z6836 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),(R Z4736 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1850 104),(R Z5164 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2852 127),(R (R Z5800 u102 102) u106 106),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3618,Z7104,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R (R Z7578 u34 34) u94 94),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4872 u102 102) u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2214 u44 44),Z5519,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3094 u44 44),(R Z6152 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4188,(R (R Z7743 u34 34) u44 44),(R u79 Z341 79)⟩,⟨(R u20 Z1396 20),(R Z4989 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2384,(R Z5613 u112 112),Z2384,Z2384⟩,⟨(R u63 Z3238 63),(R Z6679 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4548,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1619,Z5103,Z1619,Z1619⟩,⟨(R u20 Z2665 20),Z5730,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3432,Z6878,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z753 79),Z4754,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,(R Z5189 u112 112),Z1894,Z1894⟩,⟨Z2912,(R Z5828 u112 112),Z2912,Z2912⟩,⟨Z3682,(R Z7136 u34 34),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4016 u102 102),(R Z7630 u118 118),(R u20 Z149 20)⟩,⟨(R Z1282 u81 81),Z4902,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5539,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3115,(R (R Z6332 u44 44) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4368,(R Z7765 u34 34),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u20 Z1412 20),(R Z5007 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2477 u44 44),(R Z5649 u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3260 127),Z6735,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4632,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5125,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z5750,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3510,(R (R Z6966 u44 44) u70 70),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z787 79),(R Z4806 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z5439 u112 112),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨Z2965,(R Z5857 u112 112),Z2965,Z2965⟩,⟨Z3738,(R Z7338 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,(R Z4077 u76 76),(R Z7679 u44 44),Z194⟩,⟨(R Z1314 u18 18),(R Z4953 u76 76),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2338,(R Z5559 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R (R Z6494 u34 34) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,Z4432,Z455,Z455⟩,⟨Z1471,(R (R Z5026 u76 76) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R (R Z5676 u102 102) u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R (R Z6783 u34 34) u85 85),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z690,(R Z4680 u112 112),Z690,Z690⟩,⟨Z1799,(R Z5144 u112 112),Z1799,Z1799⟩,⟨Z2806,(R Z5783 u112 112),Z2806,Z2806⟩,⟨Z3572,(R (R Z7000 u34 34) u70 70),Z3572,Z3572⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z4826,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5466 u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2995,(R Z5991 u34 34),Z2995,Z2995⟩,⟨Z3771,(R Z7388 u44 44),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3854,(R (R (R Z7451 u34 34) u85 85) u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1153 u24 24),(R Z4855 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2142,Z5501,Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z6120,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4144,(R (R (R Z7725 u44 44) u94 94) u118 118),(R Z273 u22 22)⟩,⟨Z1375,(R Z4974 u76 76),Z1375,Z1375⟩,⟨Z2359,(R Z5594 u112 112),Z2359,Z2359⟩,⟨(R Z3224 u118 118),(R Z6559 u34 34),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4517 u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1526 u22 22),(R Z5056 u76 76),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2632 113),Z5715,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,(R (R Z6843 u34 34) u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z741 15),(R Z4740 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1855 104),(R Z5172 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2880 u40 40),(R (R Z5807 u102 102) u112 112),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3644,Z7114,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R Z7588 u34 34),(R u65 Z116 65)⟩,⟨Z1235,(R Z4879 u112 112),Z1235,Z1235⟩,⟨Z2223,(R Z5523 u102 102),Z2223,Z2223⟩,⟨Z3099,Z6242,Z3099,Z3099⟩⟩,⟨⟨Z349,Z4328,(R Z7747 u34 34),Z349⟩,⟨Z1400,(R (R Z4993 u76 76) u102 102),Z1400,Z1400⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z5621 u102 102) u112 112),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),(R (R Z6684 u44 44) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z568,Z4584,Z568,Z568⟩,⟨(R Z1630 u24 24),(R Z5108 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2678,(R (R Z5734 u106 106) u112 112),Z2678,Z2678⟩,⟨Z3437,(R Z6889 u70 70),Z3437,Z3437⟩⟩,⟨⟨Z758,Z4758,Z758,Z758⟩,⟨Z1913,Z5420,Z1913,Z1913⟩,⟨(R u49 Z2930 49),(R (R Z5839 u106 106) u112 112),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3699,(R Z7166 u44 44),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z159,(R Z4036 u112 112),(R Z7639 u94 94),Z159⟩,⟨(R Z1287 u81 81),(R Z4909 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2295,(R Z5544 u106 106),Z2295,Z2295⟩,⟨Z3119,(R Z6411 u34 34),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z420 1),Z4377,(R Z7836 u44 44),(R u1 Z420 1)⟩,⟨Z1424,(R Z5011 u76 76),Z1424,Z1424⟩,⟨(R u49 Z2511 49),Z5653,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R Z6743 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4640,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1762 u106 106),(R Z5129 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2738 113),(R Z5755 u102 102),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3522,(R Z6978 u70 70),Z3522,Z3522⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4812,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),(R Z5447 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2975,(R Z5863 u112 112),Z2975,Z2975⟩,⟨Z3746,(R (R Z7348 u44 44) u94 94),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4088 u76 76) u102 102),(R Z7685 u118 118),(R u1 Z201 1)⟩,⟨(R u82 Z1322 82),(R (R Z4957 u76 76) u102 102),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2342,(R Z5567 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R (R Z6516 u44 44) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z466,Z4448,Z466,Z466⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5033 u76 76),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2543 49),(R (R Z5689 u106 106) u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3316 u112 112),(R Z6807 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z695,(R Z4693 u112 112),Z695,Z695⟩,⟨Z1811,(R Z5148 u102 102),Z1811,Z1811⟩,⟨(R u63 Z2815 63),Z5787,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3589,(R (R Z7030 u44 44) u70 70),Z3589,Z3589⟩⟩,⟨⟨(R Z969 u81 81),(R Z4834 u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2084,(R (R Z5477 u102 102) u112 112),Z2084,Z2084⟩,⟨Z3006,Z6016,Z3006,Z3006⟩,⟨Z3810,(R Z7395 u118 118),Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34736 ok34736)
