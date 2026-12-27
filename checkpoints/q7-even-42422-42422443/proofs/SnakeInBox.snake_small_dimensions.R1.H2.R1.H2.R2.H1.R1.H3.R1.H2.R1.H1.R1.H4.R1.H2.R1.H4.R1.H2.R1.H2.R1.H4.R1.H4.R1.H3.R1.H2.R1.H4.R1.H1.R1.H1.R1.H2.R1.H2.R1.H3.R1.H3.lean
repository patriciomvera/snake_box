import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s32580 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 57349) (lf 57349)) (node (lf 221199) (lf 819754091852234792) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 1004406082942500914) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 765693305882492948) (lf 7584211023) (lf 7584211023))) (node (node (lf 110511187435657) (lf 3539327) (lf 110511187435657) (lf 110511187435657)) (node (lf 499755) (lf 1008908583192444980) (lf 499755) (lf 499755)) (node (lf 121509793849485) (lf 1099000918181838922) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130743) (lf 846767995316830246) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520417976457) (lf 702640709391581200) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916265447603) (lf 1008923977966075980) (lf 103916265447603) (lf 103916265447603)) (node (lf 999917328870719638) (lf 747672310840082440) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974959) (lf 828760194950823986) (lf 974959) (lf 974959))) (node (node (lf 48932092846089) (lf 8043681219631762702360) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550665754) (lf 1004413776973873164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668512) (lf 6936741460621285212172) (lf 140752589668512) (lf 140752589668512)) (node (lf 3408159) (lf 1098979471933669432) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3293533) (lf 1335435) (lf 1335435)) (node (lf 2214830097) (lf 123157785034792) (lf 2214830097) (lf 2214830097)) (node (lf 48933703852103) (lf 1004418177973239864) (lf 48933703852103) (lf 48933703852103)) (node (lf 70926084153425) (lf 828743702276407316) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 11476787339) (lf 1080953531236483100) (lf 11476787339) (lf 11476787339)) (node (lf 11745452199) (lf 8043681236124437119030) (lf 11745452199) (lf 11745452199)) (node (lf 44535523156041) (lf 1004423677276291154) (lf 44535523156041) (lf 44535523156041)) (node (lf 113643491687329514818043960) (lf 6789203553321033809962) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013756563) (lf 1008918476381323280) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1080987069696573518) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 828737104132898824) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067569) (lf 9002956961756329164850) (lf 8658067569) (lf 8658067569))) (node (node (lf 828750302635278472) (lf 1080987066072694808) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 1004396185324437524) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 7305739392490930634764) (lf 1925283) (lf 1925283)) (node (lf 3522857) (lf 103361073053756) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1105927) (lf 3260781) (lf 1105927) (lf 1105927)) (node (lf 434181) (lf 1117004865827602472) (lf 434181) (lf 434181)) (node (lf 99739700883462732043010058) (lf 103361073111100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577880243) (lf 990873288056635412) (lf 16577880243) (lf 16577880243))) (node (node (lf 112710479126669) (lf 819754099167117364) (lf 112710479126669) (lf 112710479126669)) (node (lf 32439284441139) (lf 1080987068354396218) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026216531) (lf 122610311299164) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599019) (lf 846770193803214890) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339626131) (lf 1008892088638734360) (lf 99516339626131) (lf 99516339626131)) (node (lf 828762948696850582) (lf 1135043460572610680) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1567303803656044572) (lf 74773770665992) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3285391) (lf 891813886658396216) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 1134992876326158364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685058205) (lf 81370840555540) (lf 12685058205) (lf 12685058205)) (node (lf 16040911015) (lf 891789699281633292) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 111056580640842) (lf 3277113) (lf 3277113)))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 1135043453861691432) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173263995018) (lf 108858899685446) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16443662517) (lf 7453250308979743342630) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 1116994973108994106) (lf 11745222795) (lf 11745222795)) (node (lf 3825639475) (lf 1008923977697640520) (lf 3825639475) (lf 3825639475)) (node (lf 1810643) (lf 630578719991365640) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658288700) (lf 990885382684540970) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 1008901984243531800) (lf 5838921751) (lf 5838921751)) (node (lf 11511025036863824265240) (lf 74773166751752) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832738461) (lf 666609716570521612) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 101162049732664) (lf 3178773) (lf 3178773))) (node (node (lf 103914654638221) (lf 8043699236229295472668) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 91266445205542) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 1098955282677694476) (lf 7315742795) (lf 7315742795)) (node (lf 3195211) (lf 134148204068944) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 90119) (lf 3539287) (lf 90119) (lf 90119)) (node (lf 1319067) (lf 927840484519739432) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 122607492595762) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194343) (lf 6789203541226405904404) (lf 16175194343) (lf 16175194343))) (node (node (lf 900803497552822404) (lf 819744752043212816) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315365931) (lf 1008918478797242420) (lf 7315365931) (lf 7315365931)) (node (lf 44535523139655) (lf 14965997648) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781943) (lf 9002857875967457067046) (lf 16577781943) (lf 16577781943))) (node (node (lf 720655664502898824) (lf 927820693310341136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702859460787) (lf 1008926176989364300) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526426882121) (lf 9002758780282980319240) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105595) (lf 846774592386596914) (lf 2105595) (lf 2105595))) (node (node (lf 84628054252200188107194376) (lf 7600977376260437671960) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393267) (lf 1004418175020449804) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 765688908372852748) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 891816087292264508) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 1319069) (lf 927851479636181032) (lf 1319069) (lf 1319069)) (node (lf 48933166964745) (lf 101162318291000) (lf 48933166964745) (lf 48933166964745)) (node (lf 13577380161132323209296) (lf 7453331363877431509012) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624500363) (lf 100066497314856) (lf 13624500363) (lf 13624500363)) (node (lf 16040452263) (lf 9150503894947532996662) (lf 16040452263) (lf 16040452263)) (node (lf 44535523123217) (lf 122609640243282) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303956283577) (lf 801734199408476202) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 9150512881256066826256) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1008926177660452950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 7453331357280361742344) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050849) (lf 1098976173398622258) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107144219) (lf 9298239960631389061144) (lf 6107144219) (lf 6107144219)) (node (lf 4094124061) (lf 1004406080929234964) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 8117396131735627300876) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 990895279363031100) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 56627600613383) (lf 123159127375912) (lf 56627600613383) (lf 56627600613383)) (node (lf 120410416455883) (lf 1099000917242314812) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224480056519836713138) (lf 990873288056700948) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918813498284261508) (lf 123157383241780) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816619602099) (lf 9298276008120105762874) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470404365078690807826) (lf 1099000919389798492) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315707) (lf 846770195682263082) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339658901) (lf 810731499300388888) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107986125593821334) (lf 666607518017028104) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890977949) (lf 990866691792273416) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178761) (lf 891813888537444408) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569877) (lf 6715425576528734748700) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135011022429913244) (lf 1098959680724262932) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1108016365720617126) (lf 909804097791148044) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440955) (lf 990902975675990090) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79790579942186610048679940) (lf 3539321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 1008906383766503470) (lf 7046766601) (lf 7046766601)) (node (lf 59928820162635) (lf 111057050402890) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980549861) (lf 801732000385220646) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892968591) (lf 1080976071694614604) (lf 13892968591) (lf 13892968591)) (node (lf 3557187605) (lf 8855419050058031251528) (lf 3557187605) (lf 3557187605)) (node (lf 16443400341) (lf 6124985639985762959368) (lf 16443400341) (lf 16443400341)) (node (lf 141304224719037) (lf 945849387484594218) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429659287) (lf 6862999526919656341528) (lf 14429659287) (lf 14429659287)) (node (lf 101717107974297) (lf 74773770788872) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 9002677717688710758412) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 945857083797553208) (lf 3293461) (lf 3293461))) (node (node (lf 121508719730829) (lf 1008926173768138780) (lf 121508719730829) (lf 121508719730829)) (node (lf 15369609417) (lf 1099000915765919782) (lf 15369609417) (lf 15369609417)) (node (lf 16040943787) (lf 76973062553612) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 990907373722501202) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 1106053) (lf 1106053)) (node (lf 1269911) (lf 900819985864507432) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 97863783407666) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943791) (lf 801722104512135188) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885787659) (lf 810737553325326360) (lf 2885787659) (lf 2885787659)) (node (lf 892941) (lf 1008923976355463220) (lf 892941) (lf 892941)) (node (lf 131405532717255) (lf 14966128720) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440295481) (lf 91266713518118) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570207763) (lf 7379508356586416799760) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025301) (lf 1117015866581385292) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549304248486510664) (lf 765686708812726280) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2056439) (lf 9002857882564526833714) (lf 2056439) (lf 2056439))) (node (node (lf 88520954912905) (lf 9298077831044803428376) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260109995) (lf 1004423672578670604) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 6789203536828359393292) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 945859281344397372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3211625) (lf 106501) (lf 106501)) (node (lf 15100813465) (lf 1080973869248479272) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874249) (lf 909830485197799484) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852679251) (lf 8117414150532183326740) (lf 7852679251) (lf 7852679251))) (node (node (lf 42333143965709) (lf 113260637044776) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 1117015865104990262) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418129) (lf 122610311200856) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905708437688) (lf 7453313361573549899818) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10182728842672787832836) (lf 1008926172962832400) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669491) (lf 1135030265761988694) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 8117414143935113560072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105593) (lf 97863783481394) (lf 2105593) (lf 2105593))) (node (node (lf 10537361547) (lf 837755296490520604) (lf 10537361547) (lf 10537361547)) (node (lf 8389107765) (lf 81370236452884) (lf 8389107765) (lf 8389107765)) (node (lf 893029) (lf 846753701128798220) (lf 893029) (lf 893029)) (node (lf 3424565) (lf 1098981670956924988) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 819750800901554310) (lf 123159664312360) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221707) (lf 945864779774967878) (lf 120410282221707) (lf 120410282221707)) (node (lf 13724936103172250681444) (lf 990873288862040084) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1171471) (lf 981884785264377910) (lf 1171471) (lf 1171471)) (node (lf 133603213615283) (lf 1008918480139419720) (lf 133603213615283) (lf 133603213615283)) (node (lf 14698602707) (lf 134155384815720) (lf 14698602707) (lf 14698602707)) (node (lf 9298289549712696230074) (lf 7748542331546732412970) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147957909) (lf 918817891967893528) (lf 12147957909) (lf 12147957909)) (node (lf 66524279136309) (lf 891787499385962504) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766813) (lf 6124985642184786214924) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326217) (lf 909828285704781880) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736280076) (lf 7379535384781250838556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 1004403883113906214) (lf 1548473) (lf 1548473)) (node (lf 66527500509225) (lf 76972793921548) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 120952453791824) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014209030) (lf 3391869) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102816082649227) (lf 1117015864568119342) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710733) (lf 122609103208522) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298276040563618513076) (lf 828753596270444582) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035172900632860393480) (lf 131956429054064) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3825639445) (lf 9150666034429723279432) (lf 3825639445) (lf 3825639445)) (node (lf 2007189) (lf 666607517010395144) (lf 2007189) (lf 2007189)) (node (lf 9445872513900345000124) (lf 990885383758381098) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429642887) (lf 7379517368183718068248) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 1099000913752653832) (lf 12416622745) (lf 12416622745)) (node (lf 1843423) (lf 6936723446222775697420) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 101162049798200) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615939724) (lf 1135030261869674524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1679493) (lf 122606955724842) (lf 1679493) (lf 1679493)) (node (lf 1126030764498567338) (lf 747678907372978196) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3178833) (lf 7248609368) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138823) (lf 3178845) (lf 1138823) (lf 1138823)) (node (lf 1826967) (lf 1116992771199516712) (lf 1826967) (lf 1826967)) (node (lf 1035941177416278150) (lf 1004406083345154104) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8855513644349823500462) (lf 7305739396888977145876) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722763) (lf 810737553593761820) (lf 9597722763) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 1135030263480287284) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 999912930287337614) (lf 134155384815696) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66527500640313) (lf 990883184466690086) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 1008916277358034960) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1008923978100293710) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 6936777487219280986120) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 990889780731052082) (lf 2023647) (lf 2023647))) (node (node (lf 6789122479188201341064) (lf 1008923974476415000) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126003273486450858) (lf 122604942622732) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925351) (lf 8117369110137863028748) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 103361341423676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122437) (lf 3342697) (lf 1122437) (lf 1122437)) (node (lf 1368227) (lf 963882476215304232) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 103360469073980) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 9002902902068126203924) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720907) (lf 131952334995496) (lf 86321394720907) (lf 86321394720907)) (node (lf 16174669969) (lf 1008916280176607290) (lf 16174669969) (lf 16174669969)) (node (lf 101553901283135817486237712) (lf 14966161496) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389615707) (lf 828755796904312874) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931263069331460) (lf 9150666003643397701648) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 100617327796375) (lf 1135030266030424154) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398229021) (lf 891787498916200456) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162371) (lf 846777890921480248) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 963856087935942684) (lf 14698111123) (lf 14698111123)) (node (lf 12685107357) (lf 81370236518420) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 846753703007846412) (lf 7047274567) (lf 7047274567)) (node (lf 3473719) (lf 1098987168514900038) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 136354475212840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768011) (lf 990900776048754758) (lf 129207314768011) (lf 129207314768011)) (node (lf 13724936103172250566708) (lf 1098959680724336660) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731956875) (lf 1135007172595253302) (lf 9731956875) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 8043708267617806041160) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14698569875) (lf 6124949611188743929864) (lf 14698569875) (lf 14698569875)) (node (lf 68727329366077) (lf 909820590465564714) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6641530511650192507012) (lf 1080947480969150488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638497305) (lf 74773166686216) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103322218701) (lf 6936642381429482881036) (lf 139103322218701) (lf 139103322218701)) (node (lf 3408145) (lf 9002920936257845018680) (lf 3408145) (lf 3408145))) (node (node (lf 103914386186389) (lf 1008916278163341340) (lf 103914386186389) (lf 103914386186389)) (node (lf 2105533) (lf 122606687223846) (lf 2105533) (lf 2105533)) (node (lf 108807751456828358694338600) (lf 945832894810177548) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260743) (lf 120953259130960) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110511187370119) (lf 3539325) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053944579064422562) (lf 7896026217641687826484) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 122609103339594) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986667575) (lf 828753598149492774) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389081661512712200) (lf 7526956208386795044880) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 7852236853) (lf 1008919579919499340) (lf 7852236853) (lf 7852236853)) (node (lf 65426915254343) (lf 6272640657369000624136) (lf 65426915254343) (lf 65426915254343)) (node (lf 1056887) (lf 6936804531906789441586) (lf 1056887) (lf 1056887))) (node (node (lf 18143619751945) (lf 9150404799263056248856) (lf 18143619751945) (lf 18143619751945)) (node (lf 1116994424628740248) (lf 1004396184787566604) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 140752589668572) (lf 747674511205515276) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391773) (lf 990893080339775544) (lf 3391773) (lf 3391773))) (node (node (lf 270359) (lf 900815587817930792) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 93465736896554) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194637) (lf 6567806583544469602324) (lf 7584194637) (lf 7584194637)) (node (lf 3293521) (lf 1098999263142969436) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90117) (lf 3293523) (lf 90117) (lf 90117)) (node (lf 778263) (lf 837768490630152232) (lf 778263) (lf 778263)) (node (lf 98531217821732469624815622) (lf 1004411580500721714) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 765693306419363860) (lf 7584210991) (lf 7584210991))) (node (node (lf 684626317392527492) (lf 15033720899) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 352269) (lf 1008916279773954100) (lf 352269) (lf 352269)) (node (lf 14832738445) (lf 115455096930384) (lf 14832738445) (lf 14832738445)) (node (lf 16577880279) (lf 8117414160427787976742) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940489) (lf 1008892088101863440) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 8855401037858544992332) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951382) (lf 8117315064743311228936) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974943) (lf 828760195219259442) (lf 974943) (lf 974943))) (node (node (lf 84628054252200188107210772) (lf 1008916277894905880) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 76972189941772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 7305676342096147333132) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 891816085681651772) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 2214797329) (lf 1116994970222805032) (lf 2214797329) (lf 2214797329)) (node (lf 57729796874311) (lf 122607895248952) (lf 57729796874311) (lf 57729796874311)) (node (lf 13577380161132323242088) (lf 828743702544842772) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 1116982328255512604) (lf 13624270987) (lf 13624270987)) (node (lf 11745452175) (lf 1008916279908171830) (lf 11745452175) (lf 11745452175)) (node (lf 62127843434573) (lf 115455701016658) (lf 62127843434573) (lf 62127843434573)) (node (lf 113643749955258445145505848) (lf 6936777505910978658346) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161240211) (lf 9150503874056812068880) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 1117015866715603022) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 828737105206640648) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034801) (lf 990889780731117618) (lf 8658034801) (lf 8658034801))) (node (node (lf 828750302635262088) (lf 1117015863091724312) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4094124085) (lf 1004400583371014164) (lf 4094124085) (lf 4094124085)) (node (lf 1990819) (lf 7453313345080875483148) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 103361341489212) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 1315106070263562244) (lf 1135019264605519912) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 99740291179273090748661770) (lf 122608163815484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846315731) (lf 81370840432660) (lf 16846315731) (lf 16846315731))) (node (node (lf 112710479093893) (lf 837768497676632116) (lf 112710479093893) (lf 112710479093893)) (node (lf 30240126951443) (lf 1117015865373425722) (lf 30240126951443) (lf 30240126951443)) (node (lf 50033618214931) (lf 120953527591004) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599003) (lf 846770194340085802) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312403) (lf 8855139800492854706200) (lf 10537312403) (lf 10537312403)) (node (lf 1107986675685277862) (lf 9298276037806919712880) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1567320846287716380) (lf 74774039101448) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3293443) (lf 891813887195267128) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 6641611578635998052380) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 122605479460884) (lf 16980091061) (lf 16980091061)) (node (lf 16577781959) (lf 909804096448970764) (lf 16577781959) (lf 16577781959)) (node (lf 3309881) (lf 111057654382666) (lf 3309881) (lf 3309881)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 7379508373079091216430) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173398212746) (lf 122608834936902) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16980582645) (lf 765703203097755686) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706443) (lf 1135009371618508858) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 8855401035659521736776) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832787605) (lf 630578720528236552) (lf 14832787605) (lf 14832787605)) (node (lf 114852675792889672121417788) (lf 93465468338218) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893331) (lf 8855220865286147522584) (lf 10268893331) (lf 10268893331)) (node (lf 94300641405253634983526424) (lf 122604674023432) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16980353181) (lf 8117234002149041668108) (lf 16980353181) (lf 16980353181)) (node (lf 3195157) (lf 101162318168120) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682637) (lf 1008918477186629660) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 122606687420454) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 990868890815528972) (lf 7315742763) (lf 7315742763)) (node (lf 3244363) (lf 134148204101712) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3178841) (lf 155655) (lf 155655)) (node (lf 1319063) (lf 123157382332456) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 990889780932476978) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194319) (lf 6936777493816350752788) (lf 16175194319) (lf 16175194319))) (node (node (lf 900803498022609030) (lf 123156242235408) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7315218445) (lf 8855355988668131672116) (lf 7315218445) (lf 7315218445)) (node (lf 61028331806791) (lf 120952655151184) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577650871) (lf 91265371340838) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 123154966315024) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 8855419052257054507084) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106505241) (lf 6789167505832317108232) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105591) (lf 8117414167024857743410) (lf 2105591) (lf 2105591))) (node (node (lf 84122774184073) (lf 1008918476918194200) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399583387) (lf 76972190007308) (lf 103916399583387) (lf 103916399583387)) (node (lf 843843) (lf 765688909446594572) (lf 843843) (lf 843843)) (node (lf 3195173) (lf 891816087560699964) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3260771) (lf 1409359877) (lf 1409359877)) (node (lf 15100813469) (lf 963880277192015912) (lf 15100813469) (lf 15100813469)) (node (lf 57729259986953) (lf 122607895412792) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577380161132188991568) (lf 846758099175309332) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 7453250302387237781643) (lf 102265520603176) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 1008923976489680950) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 1098993765584724050) (lf 62127843434513) (lf 62127843434513)) (node (lf 140754200477940) (lf 9002812842170206535722) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 29139004497941) (lf 1008923973939544080) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 9150566962934502342742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 846751502105542664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105597) (lf 990889781536456754) (lf 2105597) (lf 2105597))) (node (node (lf 6107389979) (lf 9298275989428408090648) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 1004411578487455764) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 828739304229896204) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 9003002003250161090620) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 30239724199943) (lf 1080977167783411752) (lf 30239724199943) (lf 30239724199943)) (node (lf 129206509478091) (lf 1004413780866187334) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007157) (lf 81370840498196) (lf 2007157) (lf 2007157))) (node (node (lf 918820095555379338) (lf 1080962877555081268) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 100617462112403) (lf 7600977402648716738632) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512451469747699730) (lf 7248609375) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250203) (lf 7453376411968333201450) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537345173) (lf 819738698689347608) (lf 10537345173) (lf 10537345173)) (node (lf 1515577) (lf 1004384089891045384) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 74774039298056) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 9002902921859335503928) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569869) (lf 7379508363183486566428) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 1099000914557960212) (lf 516155) (lf 516155)) (node (lf 66528037642313) (lf 945832893065330700) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473723) (lf 111057923014730) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920940896786378440712) (lf 1008916279371300910) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535388921869) (lf 122609103142986) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104664461493) (lf 9002812839971183280166) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7600842263877932630150) (lf 123159128072270) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852171315) (lf 1080987069293920328) (lf 7852171315) (lf 7852171315)) (node (lf 2007261) (lf 6272559592575707807752) (lf 2007261) (lf 2007261)) (node (lf 139104664395965) (lf 93465468403754) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12282159251) (lf 7379508360984463310872) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 122604674154504) (lf 12416639129) (lf 12416639129)) (node (lf 778331) (lf 6272640659568023879692) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 945857084065988664) (lf 3326229) (lf 3326229))) (node (node (lf 6936696433977169445004) (lf 9150566931048665137180) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1876169) (lf 1004403883382341674) (lf 1876169) (lf 1876169)) (node (lf 16846250187) (lf 1098955282677825548) (lf 16846250187) (lf 16846250187)) (node (lf 3440975) (lf 1098993765584797778) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 1138821) (lf 1138821)) (node (lf 1269903) (lf 918834384642424872) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 122607492759602) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911055) (lf 801722104780570644) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 819744752580083736) (lf 5033271307) (lf 5033271307)) (node (lf 7315365901) (lf 1008926175378751540) (lf 7315365901) (lf 7315365901)) (node (lf 113813078204559) (lf 7248535632) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306077785) (lf 945847188461338662) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570453523) (lf 7896017190651223769104) (lf 5570453523) (lf 5570453523)) (node (lf 134702859460757) (lf 1135030265090900044) (lf 134702859460757) (lf 134702859460757)) (node (lf 1549287205854838808) (lf 765686709349597192) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2056431) (lf 9002902918560800620594) (lf 2056431) (lf 2056431))) (node (node (lf 101715631349909) (lf 7896134288639582126104) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001260109979) (lf 76972794044428) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 6936777489418304241676) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 103359999246396) (lf 3326245) (lf 3326245)))) (node (node (node (lf 172037) (lf 3228009) (lf 172037) (lf 172037)) (node (lf 1319057) (lf 1117002666804314152) (lf 1319057) (lf 1319057)) (node (lf 57730333745161) (lf 103360469008444) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852679219) (lf 846758100785922068) (lf 7852679219) (lf 7852679219))) (node (node (lf 5167521805) (lf 117658683621416) (lf 5167521805) (lf 5167521805)) (node (lf 1071952929991475342) (lf 1135030263614505014) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843385361) (lf 6980100184) (lf 62127843385361) (lf 62127843385361)) (node (lf 140754200477880) (lf 828755795293700138) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10182836931263069331474) (lf 1080987065535823888) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717107859607) (lf 9150666042126304673878) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 846751503716155400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952545) (lf 1098976173398753330) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550643867) (lf 900805692213231644) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810909) (lf 122605479264276) (lf 68723570810909) (lf 68723570810909)) (node (lf 958565) (lf 846753701665669132) (lf 958565) (lf 958565)) (node (lf 3359031) (lf 108857557385286) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531652258) (lf 1117010363385823272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314800843) (lf 1004418178912763974) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250681396) (lf 990873289130475540) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3154255887) (lf 123157517459510) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 8855355999663247949896) (lf 133603213598867) (lf 133603213598867)) (node (lf 16309215443) (lf 134148204101727) (lf 16309215443) (lf 16309215443)) (node (lf 2072701) (lf 909820589123387434) (lf 2072701) (lf 2072701))) (node (node (lf 99516339626117) (lf 927825091356852248) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772715033) (lf 1004411577682149384) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305037) (lf 6272559594774731063308) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 8117477220718175928376) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663780156267462668) (lf 1008908581581832220) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685090977) (lf 1004406082137194534) (lf 12685090977) (lf 12685090977)) (node (lf 108807751488355205487820872) (lf 76973062357004) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162439) (lf 6980042832) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014209028) (lf 3416479) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 129204361715851) (lf 1135030263077634094) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625501773) (lf 990902975072010314) (lf 59929625501773) (lf 59929625501773)) (node (lf 2023543) (lf 828753596807315494) (lf 2023543) (lf 2023543))) (node (node (lf 10035389073414974177288) (lf 136354475565176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852204085) (lf 9298239987019668127816) (lf 7852204085) (lf 7852204085)) (node (lf 134155184259220) (lf 666607518621007880) (lf 134155184259220) (lf 134155184259220)) (node (lf 1153060609606779068) (lf 9003001993354556440618) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14429905047) (lf 7527091320773662916632) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 666609717040283660) (lf 16711622837) (lf 16711622837)) (node (lf 1827035) (lf 7748380185467472363532) (lf 1827035) (lf 1827035)) (node (lf 3490073) (lf 101162318233656) (lf 3490073) (lf 3490073))) (node (node (lf 8117414155484147122316) (lf 9150666010240467468316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1876101) (lf 1004423674591936554) (lf 1876101) (lf 1876101)) (node (lf 68727060930667) (lf 747678908983590932) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211601) (lf 134148204068952) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204359) (lf 3195229) (lf 1204359) (lf 1204359)) (node (lf 1826959) (lf 900822184887795752) (lf 1826959) (lf 1826959)) (node (lf 1035945575462789254) (lf 1004411580903374904) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1974385) (lf 828743700665794580) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 819744752848519196) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852390) (lf 9298239976024551850036) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998050958) (lf 115455096979538) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955258445950943320) (lf 91266713714726) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161191059) (lf 8855337954478412857360) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 8855401038958056620110) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398278219) (lf 9002812823478508863496) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 97863514849330) (lf 1958111) (lf 1958111))) (node (node (lf 720660063086346376) (lf 1008926173499703320) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126003273486450842) (lf 1098955282677751820) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990887) (lf 801717706465624076) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 1098981670956695612) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 981896874993221672) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 122608163684412) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662547) (lf 909808495569223700) (lf 16443662547) (lf 16443662547))) (node (node (lf 112709673787531) (lf 136350381572136) (lf 112709673787531) (lf 112709673787531)) (node (lf 1974417) (lf 9298059835337991585850) (lf 1974417) (lf 1974417)) (node (lf 12396716465226540220432) (lf 134148203995224) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8389615675) (lf 828755797172748330) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657363) (lf 9298275985030361579536) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418983) (lf 9298276025712291807322) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 891787500258377736) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 846777891995222072) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 123155771621404) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 122605479329812) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 9002857861673805905932) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 108858899759174) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3342709) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825541159) (lf 138553498501160) (lf 3825541159) (lf 3825541159)) (node (lf 1053962173398221003) (lf 1004423676470984774) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16712114419) (lf 1098959680724369428) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956871) (lf 918836589504331834) (lf 9731956871) (lf 9731956871)) (node (lf 8929061900174174208146) (lf 1008919579651063880) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16309182611) (lf 6272523563778688778248) (lf 16309182611) (lf 16309182611)) (node (lf 68727329235005) (lf 9002920928561263624234) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 1116976278524985368) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 122604673957896) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890863261) (lf 7305577262904345001996) (lf 123709890863261) (lf 123709890863261)) (node (lf 3457297) (lf 945857082321141816) (lf 3457297) (lf 3457297))) (node (node (lf 103914386186381) (lf 8855337961075482624028) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515681) (lf 1004418176765280294) (lf 1515681) (lf 1515681)) (node (lf 108807751488355205487591464) (lf 990868890010189836) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293511) (lf 120953527566416) (lf 3293511) (lf 3293511)))) (node (node (node (lf 84122371432581) (lf 3359103) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053937981793255562) (lf 1008906384169156660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100344827939109294114947084) (lf 111057922941002) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712130803) (lf 9002839861568947552294) (lf 16712130803) (lf 16712130803))) (node (node (lf 79724190736521) (lf 7600743184681767469072) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524299797) (lf 8855365009061525962828) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151126) (lf 6789149491433807593480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056879) (lf 828760193340211250) (lf 1056879) (lf 1056879))) (node (node (lf 31337759285257) (lf 1008908581313396760) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 1004400582834143244) (lf 1531963) (lf 1531963)) (node (lf 123709958095008) (lf 9002758782482003574796) (lf 123709958095008) (lf 123709958095008)) (node (lf 3473693) (lf 9003002001051137835064) (lf 3473693) (lf 3473693))) (node (node (lf 270351) (lf 927837185984806952) (lf 270351) (lf 270351)) (node (lf 56630687948871) (lf 122606955888682) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501005) (lf 6789167512429386874900) (lf 8389501005) (lf 8389501005)) (node (lf 3162451) (lf 134148204101736) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155653) (lf 3342675) (lf 155653) (lf 155653)) (node (lf 516111) (lf 900818886352863272) (lf 516111) (lf 516111)) (node (lf 118211393167559) (lf 122607492530226) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449731119) (lf 765693307761541140) (lf 7449731119) (lf 7449731119))) (node (node (lf 7379382255801213173892) (lf 89619861667856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 892971) (lf 8855337974269622157364) (lf 892971) (lf 892971)) (node (lf 120960038027404) (lf 122609640030288) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880247) (lf 846767996390572070) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 900799095143464976) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025331) (lf 9150548943038434689100) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553853078) (lf 747672311913824264) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 909407) (lf 9002839868166017318962) (lf 909407) (lf 909407))) (node (node (lf 84628054252196339615170568) (lf 8855337958876459368472) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916399648939) (lf 122604942393356) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 7453250294686092181516) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 891816086218522684) (lf 3473695) (lf 3473695)))) (node (node (node (lf 729663413244969092) (lf 3514795) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10805813401) (lf 1135009369000722472) (lf 10805813401) (lf 10805813401)) (node (lf 44535120453641) (lf 1004423675531460664) (lf 44535120453641) (lf 44535120453641)) (node (lf 13577312605488510992464) (lf 9002839851673342902292) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476885643) (lf 1134996726765027356) (lf 11476885643) (lf 11476885643)) (node (lf 16040452267) (lf 8855337975369133785142) (lf 16040452267) (lf 16040452267)) (node (lf 44535523155985) (lf 122609640210514) (lf 44535523155985) (lf 44535523155985)) (node (lf 113643749955257345633878072) (lf 801734197529428010) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161436819) (lf 7896134284241535614992) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 1135030265225117774) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 828737105475076104) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050873) (lf 97863514914866) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269787) (lf 1135030261601239064) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 1004403881905946644) (lf 33539064504349) (lf 33539064504349)) (node (lf 1089999768121016482) (lf 828739302619283468) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3359023) (lf 1098981670956761148) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 963883575726948392) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 103361341546556) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315699) (lf 81371108868116) (lf 16846315699) (lf 16846315699))) (node (node (lf 702640716170477700) (lf 963869287243235380) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920813158069854226) (lf 1135030263882940474) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 63228026183699) (lf 122610311331932) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980598971) (lf 8117414162626811232298) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147925139) (lf 9297861658262689251352) (lf 12147925139) (lf 12147925139)) (node (lf 1107986675685277846) (lf 630578720997998600) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12839492372788972978204) (lf 74773770731528) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3326211) (lf 8117459206319666413624) (lf 3326211) (lf 3326211))) (node (node (lf 33537050976269) (lf 1008901984511967260) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 81371108990996) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 8117477196528920117260) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 111057654448202) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825541129) (lf 1008905284254859310) (lf 3825541129) (lf 3825541129)) (node (lf 1679437) (lf 1098987168514957382) (lf 1679437) (lf 1679437)) (node (lf 16712114405) (lf 765703203366191142) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745222791) (lf 123158725419080) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 9150548940839411433544) (lf 64325255864371) (lf 64325255864371)) (node (lf 2007251) (lf 630578721601978376) (lf 2007251) (lf 2007251)) (node (lf 114852675792886373586534460) (lf 93465736773674) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893319) (lf 9150368770466037219352) (lf 10268893319) (lf 10268893319)) (node (lf 11511308765289616048152) (lf 990866691188293640) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103053652125) (lf 666609717644263436) (lf 139103053652125) (lf 139103053652125)) (node (lf 3227925) (lf 1098979471933440056) (lf 3227925) (lf 3227925))) (node (node (lf 103914386137229) (lf 1008919576698273820) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 91266713640998) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 990868891083964428) (lf 7181262891) (lf 7181262891)) (node (lf 3260747) (lf 990907372917162066) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 155659) (lf 155659)) (node (lf 1319055) (lf 1080962874132037672) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 1004423675128807474) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194287) (lf 801722102901522452) (lf 16175194287) (lf 16175194287))) (node (node (lf 900803498022609028) (lf 734172511369134104) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 499725) (lf 9298077846437966217268) (lf 499725) (lf 499725)) (node (lf 100949364644900102929465358) (lf 122610311200848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150697582724241866934) (lf 990883183661285414) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1812111379) (lf 6641611572038928285712) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 9298140910026889052236) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882073) (lf 6936741458422261956616) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105583) (lf 846774593460338738) (lf 2105583) (lf 2105583))) (node (node (lf 101715094462613) (lf 8855355973274968883224) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001394393259) (lf 122604942458892) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 765688909715030028) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 9002902924058358759484) (lf 3227941) (lf 3227941)))) (node (node (node (lf 73733) (lf 3309923) (lf 73733) (lf 73733)) (node (lf 10805780625) (lf 981894675969933352) (lf 10805780625) (lf 10805780625)) (node (lf 57730333810761) (lf 1099000916973879352) (lf 57730333810761) (lf 57730333810761)) (node (lf 17181843694) (lf 7748479269057321205780) (lf 17181843694) (lf 17181843694))) (node (node (lf 1155085) (lf 109962102112296) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 1008926175512969270) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418185) (lf 1099000918718709842) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153058410315284664) (lf 6936804527508742930474) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29138736029701) (lf 8855401004873196158992) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107957927) (lf 1080987070233444438) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 7748479262460251439112) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018097) (lf 990889781804892210) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590957988797898440714) (lf 783712100156768284) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 909808494965243924) (lf 68723570860061) (lf 68723570860061)) (node (lf 860261) (lf 828739304498331660) (lf 860261) (lf 860261)) (node (lf 3162419) (lf 103361341620284) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 10847144907794660253702) (lf 1117005965339246632) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 113813212455051) (lf 108858027147334) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727597867123) (lf 81371108933652) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 918820095354028164) (lf 1135006073083625524) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 133602945179827) (lf 7896125307828606435400) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470512453668770955282) (lf 14966161512) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250171) (lf 891806191956049962) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516071190661) (lf 837753097467265048) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813353) (lf 1004393985495842824) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353243) (lf 1098953083654569992) (lf 16980353243) (lf 16980353243)) (node (lf 3260681) (lf 909828285167910968) (lf 3260681) (lf 3260681))) (node (node (lf 85835946946058649289785356) (lf 1008905283046899740) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 1004396186532397094) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 76971720179724) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522875) (lf 1098989367538319434) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 8855337970971087274030) (lf 1400875) (lf 1400875)) (node (lf 59929625469003) (lf 1004418179181199434) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980549813) (lf 6936804525309719674918) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187857) (lf 123159664943190) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 1117015866312949832) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810581) (lf 6789068426640514777096) (lf 1810581) (lf 1810581)) (node (lf 1153060609606975708) (lf 93465736839210) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642899) (lf 1008905282778464280) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 74774039224328) (lf 16711622839) (lf 16711622839)) (node (lf 778327) (lf 6567788564747913576460) (lf 778327) (lf 778327)) (node (lf 3375385) (lf 9002956965054864048184) (lf 3375385) (lf 3375385))) (node (node (lf 8117288054694580748428) (lf 1080987066341130268) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646725) (lf 1004411579963850794) (lf 1646725) (lf 1646725)) (node (lf 16846250155) (lf 1098955282677858316) (lf 16846250155) (lf 16846250155)) (node (lf 3490127) (lf 1098993765584830546) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 1826971) (lf 927841584031383592) (lf 1826971) (lf 1826971)) (node (lf 1035945575865450695) (lf 1098976173398679602) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040911023) (lf 9002812830075578630164) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033385995) (lf 123156242300952) (lf 5033385995) (lf 5033385995)) (node (lf 1351139265865924620) (lf 1080987067951743028) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 131405532717199) (lf 14966161488) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306077753) (lf 91266445148198) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 1008905282241593360) (lf 10134659219) (lf 10134659219)) (node (lf 846777897163571348) (lf 9150666036628746534988) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12691900403601495359512) (lf 765686710423339016) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056415) (lf 9002920932959310135346) (lf 2056415) (lf 2056415))) (node (node (lf 101715094446217) (lf 1008919576429838360) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001260044443) (lf 122604942589964) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 801717704855011340) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 990895278289190972) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3260777) (lf 9463472261) (lf 9463472261)) (node (lf 15100813457) (lf 1135017065582231592) (lf 15100813457) (lf 15100813457)) (node (lf 13490512009) (lf 122608163618876) (lf 13490512009) (lf 13490512009)) (node (lf 7718199347) (lf 846758101054357524) (lf 7718199347) (lf 7718199347))) (node (node (lf 5167620109) (lf 119857706909736) (lf 5167620109) (lf 5167620109)) (node (lf 1433745) (lf 9150666024534118629430) (lf 1433745) (lf 1433745)) (node (lf 12396716465226540220488) (lf 14966128728) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140754200461496) (lf 828755795830571050) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10182836929063844724740) (lf 1117015862554853392) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669479) (lf 1080987070501879898) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 846751503984590856) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 1098976173398786098) (lf 2105585) (lf 2105585))) (node (node (lf 14698127515) (lf 918820090991149084) (lf 14698127515) (lf 14698127515)) (node (lf 8389107741) (lf 945837291984273428) (lf 8389107741) (lf 8389107741)) (node (lf 2007269) (lf 8117414146134136815628) (lf 2007269) (lf 2007269)) (node (lf 3408183) (lf 108858899562566) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3195253) (lf 11208417415) (lf 11208417415)) (node (lf 1035923583015338118) (lf 123159932780584) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439435) (lf 108858027212870) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724918087124272316468) (lf 9003001981259928535060) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301739535) (lf 1080963977066709046) (lf 5301739535) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 9298077857433082495048) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 134155384815724) (lf 14430134419) (lf 14430134419)) (node (lf 70926889492573) (lf 8117477213021594533930) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537312389) (lf 981868287690604568) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136297) (lf 909801897895477256) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980386013) (lf 6567707499954620760076) (lf 16980386013) (lf 16980386013)) (node (lf 3293453) (lf 909828286778523704) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736230924) (lf 9150422815860589019164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17248526521) (lf 1004411579695415334) (lf 17248526521) (lf 17248526521)) (node (lf 108807751488355205487820840) (lf 1098955282677628940) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211591) (lf 7248478288) (lf 3211591) (lf 3211591)))) (node (node (node (lf 84122371432583) (lf 3473789) (lf 84122371432583) (lf 84122371432583)) (node (lf 129205167022219) (lf 9150666020136072118318) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132727140365) (lf 1004423676739420234) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121147479) (lf 8117396146029278461990) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035389081661512728588) (lf 138553498820732) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325255864341) (lf 7896134317226884448332) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 666607518889443336) (lf 1761367) (lf 1761367)) (node (lf 1139548161054572732) (lf 93465736970282) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7896026202252887867526) (lf 1008906382290108440) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614280857) (lf 1004384090159480844) (lf 136901614280857) (lf 136901614280857)) (node (lf 1827031) (lf 747674509863337996) (lf 1827031) (lf 1827031)) (node (lf 3522841) (lf 1098979471933505592) (lf 3522841) (lf 3522841))) (node (node (lf 8117414157133615890572) (lf 9298275991627431346204) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125358017413252) (lf 93465468461098) (lf 125358017413252) (lf 125358017413252)) (node (lf 68727060930637) (lf 747678909252026388) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244369) (lf 134148204101720) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335431) (lf 3244381) (lf 1335431) (lf 1335431)) (node (lf 999887088542466190) (lf 918836583665713192) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1035945575865442438) (lf 1004413779926663224) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129856946281) (lf 828743701202665492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476770955) (lf 837759151358033948) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 1008908583326662710) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998018190) (lf 122609640079442) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 113643749955258445950943288) (lf 1098969576328986662) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 9150485859658302554128) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574676) (lf 9150548944137946316878) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104576584825608357357895706) (lf 6936804508817045258248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058960071049438) (lf 97863783284786) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 828750302635278484) (lf 9150566928849641881624) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1126003273486385306) (lf 1099000914021089292) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1892515) (lf 9002812825677532119052) (lf 1892515) (lf 1892515)) (node (lf 3375401) (lf 945859281747066940) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1155205) (lf 3195245) (lf 1155205) (lf 1155205)) (node (lf 1466531) (lf 123158993141800) (lf 1466531) (lf 1466531)) (node (lf 50032947060747) (lf 990895278490615868) (lf 50032947060747) (lf 50032947060747)) (node (lf 16443662515) (lf 9002920916466635718676) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093899) (lf 138549404860456) (lf 112710479093899) (lf 112710479093899)) (node (lf 16107552912) (lf 1008918479199895610) (lf 16107552912) (lf 16107552912)) (node (lf 12396716465226540187664) (lf 134155384815704) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8255135803) (lf 9002839863767970807850) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516071190675) (lf 702645107438092312) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418967) (lf 1117024664016584816) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718491165) (lf 909801898499457032) (lf 68725718491165) (lf 68725718491165)) (node (lf 3219847) (lf 846777892263657528) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 1080949679992406044) (lf 14698111115) (lf 14698111115)) (node (lf 103916399665309) (lf 990873288258060308) (lf 103916399665309) (lf 103916399665309)) (node (lf 6912794663) (lf 891789697402585100) (lf 6912794663) (lf 6912794663)) (node (lf 3522871) (lf 1098987168515031110) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 1117024657037197352) (lf 2751782921) (lf 2751782921)) (node (lf 981897982156300426) (lf 108858631249990) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16980549875) (lf 6789167522324991524902) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745239183) (lf 123157785894970) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 8855365006862502707272) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361377491) (lf 6789032397843495747592) (lf 133605361377491) (lf 133605361377491)) (node (lf 68726792364093) (lf 945849385739747370) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 1134990677302902808) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119897) (lf 945830694914506760) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218653) (lf 666609716033650700) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490065) (lf 101160975990840) (lf 3490065) (lf 3490065))) (node (node (lf 121506572230797) (lf 9150485866255372320796) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105529) (lf 122606687289382) (lf 2105529) (lf 2105529)) (node (lf 108807751488355205353373736) (lf 76972793987084) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342663) (lf 1098999263142838352) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110510650499205) (lf 3383707) (lf 110510650499205) (lf 110510650499205)) (node (lf 1053944578863022218) (lf 9297978767246163886132) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832738507) (lf 122609103372362) (lf 14832738507) (lf 14832738507)) (node (lf 16712130791) (lf 7305757421183091310630) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 1008889889078575120) (lf 9731956877) (lf 9731956877)) (node (lf 7852171285) (lf 9150512914241415659596) (lf 7852171285) (lf 7852171285)) (node (lf 135804116066455) (lf 6936723444023752441864) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056863) (lf 828760193877082162) (lf 1056863) (lf 1056863))) (node (node (lf 48929945329673) (lf 8855274908481676066840) (lf 48929945329673) (lf 48929945329673)) (node (lf 94902964506261946789871642) (lf 1004403881369075724) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1153045214564941984) (lf 6567806579146423091212) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 101162318364728) (lf 3490077) (lf 3490077))) (node (node (lf 778273) (lf 123156979630120) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 1099000916034355242) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110016824881924623630630988) (lf 6936741465019331723284) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3195219))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 548869) (lf 548869)) (node (lf 86441664369572614215221262) (lf 918833285130780712) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 1004418177570586674) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194347) (lf 9002776801278559600660) (lf 16175194347) (lf 16175194347))) (node (node (lf 900799099506311300) (lf 810737552788455440) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4093992973) (lf 9298059832039456702516) (lf 4093992973) (lf 4093992973)) (node (lf 1695823) (lf 6376063056) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 846767996659007526) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715081) (lf 918813493921382416) (lf 10805715081) (lf 10805715081)) (node (lf 103915996995733) (lf 9298122895628379537484) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 747672312182259720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 846774591849726002) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210760) (lf 9150485864056349065240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399648923) (lf 945832893937762316) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 765688907835981836) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 8117459208518689669180) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 10805813393) (lf 918844280247222312) (lf 10805813393) (lf 10805813393)) (node (lf 57730333745223) (lf 122607895380024) (lf 57730333745223) (lf 57730333745223)) (node (lf 13577380161132323242064) (lf 7305757411287486660628) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13624369291) (lf 98966985670696) (lf 13624369291) (lf 13624369291)) (node (lf 11745419407) (lf 1008918478931460150) (lf 11745419407) (lf 11745419407)) (node (lf 62127843434569) (lf 115455969452114) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905775554745) (lf 8117369126630537445418) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7748434236364146507923) (lf 1008919575892967440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 9150666037728258162766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 7305757404690416893960) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050865) (lf 97863783350322) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959660571) (lf 9150666008041444212760) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 846758100181942292) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 828739303156154380) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 990895279094595644) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 30239724216359) (lf 981897974504865832) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 1098981670956818492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 1098959680724140052) (lf 16309182643) (lf 16309182643))) (node (node (lf 7526974222789667537028) (lf 981883685752750132) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11289920815357093109778) (lf 9150666026733141884986) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12470512453668972421186) (lf 1098999263142862940) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315739) (lf 846770195413827626) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321931657349) (lf 783709901133512728) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107986675685179542) (lf 1004379691844468744) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101305051) (lf 74774039166984) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 891813888269008952) (lf 3350935) (lf 3350935))) (node (node (lf 51129237020685) (lf 9150368772665060474908) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971869) (lf 122605479493652) (lf 139100905971869) (lf 139100905971869)) (node (lf 15503777959) (lf 909804097522712588) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 111057922883658) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 7046897705) (lf 9297969756748374245422) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140427) (lf 1099000917913403462) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712114357) (lf 801731998506172454) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892706439) (lf 123158993854540) (lf 13892706439) (lf 13892706439)) (node (lf 4094074931) (lf 1008926176720928840) (lf 4094074931) (lf 4094074931)) (node (lf 1728661) (lf 630578721870413832) (lf 1728661) (lf 1728661)) (node (lf 139105067245757) (lf 1098971775352045610) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282175639) (lf 6715425574329711493144) (lf 12282175639) (lf 12282175639)) (node (lf 12416639157) (lf 1004423672310235144) (lf 12416639157) (lf 12416639157)) (node (lf 9298167940976811278492) (lf 666609717912698892) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3277077) (lf 945857082723811384) (lf 3277077) (lf 3277077))) (node (node (lf 121506572181645) (lf 1008923974744850460) (lf 121506572181645) (lf 121506572181645)) (node (lf 1679561) (lf 122606687453222) (lf 1679561) (lf 1679561)) (node (lf 16040943819) (lf 9003001976861882023948) (lf 16040943819) (lf 16040943819)) (node (lf 3490125) (lf 115455700959314) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 9518817189505810874372) (lf 3227993) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1826977) (lf 1135006070465789992) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 122607492726834) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943823) (lf 801722103438393364) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 89620398538776) (lf 1138699) (lf 1138699)) (node (lf 892989) (lf 1008919578308886580) (lf 892989) (lf 892989)) (node (lf 100949364644900102929432590) (lf 6980100176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2039929) (lf 91266445082662) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 6715425569931664982032) (lf 3422724115) (lf 3422724115)) (node (lf 134702859493557) (lf 1080987069562355788) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426767385) (lf 7453250292487068925960) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105567) (lf 846774593728774194) (lf 2105567) (lf 2105567))) (node (node (lf 101715094462601) (lf 9150503878454858579992) (lf 101715094462601) (lf 101715094462601)) (node (lf 102816351084699) (lf 990868890211549196) (lf 102816351084699) (lf 102816351084699)) (node (lf 13060808272824844976194) (lf 9002776796880513089548) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3260709) (lf 909830484191166524) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 1319065) (lf 123158724673576) (lf 1319065) (lf 1319065)) (node (lf 48933703852041) (lf 1004411581171810364) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990771) (lf 846758099712180244) (lf 1990771) (lf 1990771))) (node (node (lf 1946296333) (lf 112161125400616) (lf 1946296333) (lf 1946296333)) (node (lf 131403384971407) (lf 1080987068085960758) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388905489) (lf 120952655151192) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153058410315284664) (lf 7305739408983605051434) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004465157) (lf 9150548910053085855760) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957911) (lf 1117015867252473942) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 846751502642413576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018081) (lf 9003001997752602951730) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361555) (lf 810733698323644444) (lf 10537361555) (lf 10537361555)) (node (lf 4094074909) (lf 1004413777510744084) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 9002839847275296391180) (lf 7852630117) (lf 7852630117)) (node (lf 3309875) (lf 1098981670956892220) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912192706764806) (lf 1135020364117164072) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 129207314784459) (lf 122608834707526) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727597867061) (lf 1098959680724205588) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918820095555379332) (lf 837769597188259894) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816485367955) (lf 8043699260418551283784) (lf 102816485367955) (lf 102816485367955)) (node (lf 102158438020456222074355730) (lf 134148204068959) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846119099) (lf 909820588586516522) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268876933) (lf 900803493189976088) (lf 10268876933) (lf 10268876933)) (node (lf 31339772813337) (lf 1004403881100640264) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853149) (lf 1098953083654602760) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 7748542339243313807416) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280084) (lf 9150404801462079504412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 1004400584578973734) (lf 516143) (lf 516143)) (node (lf 62129453998121) (lf 990868890010124300) (lf 62129453998121) (lf 62129453998121)) (node (lf 3350935) (lf 115454627168336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3959808043) (lf 9150503890549486485550) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688525) (lf 111057050468426) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443547829) (lf 7453313359374526644262) (lf 16443547829) (lf 16443547829))) (node (node (lf 44531361882121) (lf 123159933378650) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094107701) (lf 1135030264822464584) (lf 4094107701) (lf 4094107701)) (node (lf 16443482261) (lf 6936642379230459625480) (lf 16443482261) (lf 16443482261)) (node (lf 1153060609606975676) (lf 1098971775352111146) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12282159239) (lf 8855247886883911794712) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297241) (lf 1098953083654496264) (lf 136901614297241) (lf 136901614297241)) (node (lf 778319) (lf 6789149493632830849036) (lf 778319) (lf 778319)) (node (lf 3408153) (lf 990893079266000952) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615939732) (lf 1117015863360159772) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1876173) (lf 93464864358442) (lf 1876173) (lf 1876173)) (node (lf 15772246187) (lf 6936723450620822208532) (lf 15772246187) (lf 15772246187)) (node (lf 3539279) (lf 120953259130968) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 1237135) (lf 123157516566568) (lf 1237135) (lf 1237135)) (node (lf 963883583378350214) (lf 1099000916571226162) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16040714415) (lf 6936804515414115024916) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 89620666974236) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 1117015864970772532) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 134148203995216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528305946681) (lf 91266713583654) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094675) (lf 9297969740255699828752) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675520925874) (lf 9298276018015710412876) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549304248486395928) (lf 765686710691774472) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2023663) (lf 97862441107506) (lf 2023663) (lf 2023663))) (node (node (lf 101715631349897) (lf 8855364980474223640600) (lf 101715631349897) (lf 101715631349897)) (node (lf 846779546229620890) (lf 76973062479884) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876131) (lf 801717705391882252) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 103361072988220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 1843361) (lf 927853678659469352) (lf 1843361) (lf 1843361)) (node (lf 13490503816) (lf 1004418178241675324) (lf 13490503816) (lf 13490503816)) (node (lf 16577896691) (lf 9002857866071852417044) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000833945388945089052676) (lf 15033720872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1974447) (lf 9298276005921082507318) (lf 1974447) (lf 1974447)) (node (lf 12396576851988690042896) (lf 7248535640) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056315) (lf 8117396148228301717546) (lf 2056315) (lf 2056315))) (node (node (lf 10182836931262867980292) (lf 1135030261064368144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669463) (lf 1117015867520909402) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605901) (lf 9002857859474782650376) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105569) (lf 846777890384609336) (lf 2105569) (lf 2105569))) (node (node (lf 12550627475) (lf 927827290380107804) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 1004418175557320724) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 846753702739410956) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 108858631192646) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981061849222) (lf 131956428636200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509461643) (lf 122608834773062) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724936101522781798452) (lf 81371109064724) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301985295) (lf 1116992774085738550) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273753084066) (lf 7896134315027861192776) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16309248211) (lf 5460866824533992112136) (lf 16309248211) (lf 16309248211)) (node (lf 68727329366109) (lf 909820590197129258) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147990677) (lf 123155503185944) (lf 12147990677) (lf 12147990677)) (node (lf 66524279136281) (lf 1004413776705437704) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101304989) (lf 6789068428839538032652) (lf 15101304989) (lf 15101304989)) (node (lf 3375377) (lf 909828287046959160) (lf 3375377) (lf 3375377))) (node (node (lf 86322065875085) (lf 7896107269240841109532) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548449) (lf 1004413778718703654) (lf 1548449) (lf 1548449)) (node (lf 108807456308923179341512744) (lf 945832894541742092) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227975) (lf 134148203937872) (lf 3227975) (lf 3227975)))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 110510650499207) (lf 110510650499207)) (node (lf 837765199679471754) (lf 7379517383576880857140) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928820162573) (lf 111057654505546) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147447) (lf 828753597881057318) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389081661512728584) (lf 1135039058432458864) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 4094074901) (lf 8043708269816829296716) (lf 4094074901) (lf 4094074901)) (node (lf 48934106587207) (lf 9002677715489687502856) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153060609204125884) (lf 1098971775352274986) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1253401) (lf 8855256894083166552088) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1004393985764278284) (lf 16711622809) (lf 16711622809)) (node (lf 1827023) (lf 747674510937079820) (lf 1827023) (lf 1827023)) (node (lf 3244315) (lf 990893080071340088) (lf 3244315) (lf 3244315))) (node (node (lf 270363) (lf 810743593928343592) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 122606955855914) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 9002758786880050085908) (lf 8389533805) (lf 8389533805)) (node (lf 3260753) (lf 1098999263142936668) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204363) (lf 3277149) (lf 1204363) (lf 1204363)) (node (lf 2214830105) (lf 927843783054671912) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 122607895183416) (lf 1646665) (lf 1646665)) (node (lf 62129722695761) (lf 8117396136133673811988) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624254603) (lf 123156242333724) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 9150422830154240180278) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 990907373118521426) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445950812216) (lf 1098969576329019430) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 7896125277042280857616) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520925844) (lf 1008926177123582030) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 104576584825607806998102042) (lf 828737103596027912) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8658067577) (lf 1098976173398556722) (lf 8658067577) (lf 8658067577))) (node (node (lf 828746454143238280) (lf 9298140881439586730008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126002723126591642) (lf 1004393986301149204) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990891) (lf 6936804511016068513804) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 990895278289256508) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1220741) (lf 3244397) (lf 1220741) (lf 1220741)) (node (lf 434217) (lf 1080976068271767592) (lf 434217) (lf 434217)) (node (lf 99740291233317385855918146) (lf 1004423675799896124) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577880275) (lf 81369766690836) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720901) (lf 123156980588590) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 1008923976758116410) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 120953259155548) (lf 1728595) (lf 1728595)) (node (lf 16980599027) (lf 7453331375972059414570) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268876947) (lf 6862891440528599253016) (lf 10268876947) (lf 10268876947)) (node (lf 135801968320663) (lf 1135039062526099568) (lf 135801968320663) (lf 135801968320663)) (node (lf 1567320846287716428) (lf 74772696924168) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3227907) (lf 9002857885863061717048) (lf 3227907) (lf 3227907))) (node (node (lf 14698373275) (lf 1116978477548240924) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 1004423673115541524) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 891789699013197836) (lf 16040911047) (lf 16040911047)) (node (lf 3211577) (lf 1098987168515063878) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13745036271623) (lf 3375481) (lf 13745036271623) (lf 13745036271623)) (node (lf 7046766631) (lf 1135039055815114792) (lf 7046766631) (lf 7046766631)) (node (lf 1053955576194228362) (lf 122608834904134) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104664576181) (lf 6936741474914936373286) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892722831) (lf 1080966176089964602) (lf 13892722831) (lf 13892722831)) (node (lf 1482805) (lf 8043744296414825070664) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113170) (lf 6936606350433440595976) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 114852675792889672658419772) (lf 93464394596394) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838675991) (lf 6641611576436974796824) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 1004418174752014344) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353229) (lf 7748299120674179547148) (lf 16980353229) (lf 16980353229)) (node (lf 3522833) (lf 990893079265935416) (lf 3522833) (lf 3522833))) (node (node (lf 88521223348365) (lf 9298059818845317169180) (lf 88521223348365) (lf 88521223348365)) (node (lf 140750106329248) (lf 1004423674323501094) (lf 140750106329248) (lf 140750106329248)) (node (lf 1925227) (lf 76973062422540) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 7248609360) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110511187370117) (lf 3408255) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633913991695749628042) (lf 7379535397975390371892) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980237) (lf 1098989367538212938) (lf 13758980237) (lf 13758980237)) (node (lf 16712130775) (lf 846767994779959334) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956873) (lf 8855121781696298680336) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 8043744298613848326220) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 747672310303211528) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007727) (lf 8117396152626348228658) (lf 1007727) (lf 1007727))) (node (node (lf 48932092846101) (lf 9150422813661565763608) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550665770) (lf 1004411577950584844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564941984) (lf 6789167508031340363788) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522845) (lf 1098979471933636664) (lf 3522845) (lf 3522845))) (node (node (lf 221207) (lf 1116988373152940072) (lf 221207) (lf 221207)) (node (lf 98530627489893313900199942) (lf 1004403883919212594) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 7453250299084138692628) (lf 1957999) (lf 1957999)) (lf 3227987))))))
set_option maxRecDepth 524288 in
private def p32580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5e11e82d685b708f416d427f847609fa27fc57509fd14062ba85008a6715cc299452f8ae614ba296c5730a5914c62b985308af715c42bd45798ae215e22bfc5710afd44661b79118a1b708ec86d505b8aea416a0fac23d03e91dc64318770a253052c0cd47818f02081a3b4c8230ed204d2893c59b0ce11ede43187b6a24b014410e51238546028413d5121a192216288fc5c50d5944760de904685631c74158821ca23701642e3841c81cb03940708024a2331a0488bc167068915f62aa857ca22b443431651138d8615443785111837a036410e477f8fa21dfa887c6c50731443630486070b49442e0b38340a213013401b8082a20f0a8413c51058e161c44376510384620672880c5ef0b4943fe01d808ca1fb08241088198a1f7013404150f9846215f287bc20f0432066287ad0ed21dd43ce00d8082a1e31c3437950ef809a095a876c5c50b821c72875c6c5073541f6393907ca1d31cac1ef50e780de439641b874f90461d3a871c22d034143861a3816702de022281ac22f07860f7a3d2d0350f49437e069829ea1bb06cc0f850db8bde02a413e46158c2a18442d2451589ee14522c0c7330b0143662878ae0a1af14342858aeca1ab43540c0817d1aad43566d3817b1ac1434e6858dfb02fa3ad2868c7110e121aca867c1690a05433610482110335432e1048211034143264118768a18f08f40b2811d04ae166c16c476b8f9e1daa862c5990b361b4280bc5c7202d430e39b823707bd430639586f2a17f180c1e780d3053942f64388873108d42ee30185f70c4d42e6319810f026a42de16287ad0ec142d684b87250e3942ce2bb8575083942c639b90aaa15f05f409a47ad90d61eb2856c5f70bf22c4a855c571046e1602854c22d0347037c084419f833e082c0d150a7824a137a194c3cd0651429604f845ca14706d40d8845ca14315d480f8025035e087284fc87d0f491de64398778a13b08bc84dc1690341426681a87e8a12f1b0435f85a4819f179c30c40cb8196004c06742558472095284ac09f08bd405e11c9016a127080407a50918d861544379508f8c06091c14f449b8aee03a424d508d813e1182845c6c709ae14ba844c03b20260092843c167045e0dac0d050858d7a06ac1c050838d9a41f6303871ca0c715c42ab857ca0c315cc367871ca0b300fc1fa50398cc61bc20fac647024a0b620f9c1f3041207d27b3c5ad04851e562de804708051d2e036873b8f161ad6436874a81f73dc47b980fb1a421ad473980430b7609a401685970b260a148308eb520b209ec3c482970e761e5412646b59ee6165c2c9828520c240e475a46b18d6a1c2c3584f4383d20332400c7270dd91d0607680c881f73dcc83085b51eea169c2cb85931e8641f401c8f73004a03ec70e80331ece418c73985bb20b21e243c7873b0e82209c42b90811ede20041f185e10b1d20067a8847d10013d9e31886331ece049477e50818dae195a831cf7320c641aa400c80108c1418e7a185970b22418a07dcf430b2e00e40128f7318460a446d3828f01f63ce283fc2911b4d41f62cb82fd05d6387477e803720f704640125079806a040c0645077838604da836c225033903ee83781e5202603ec0624f439e8600c46d3907720da3ce283bc28f1ee541d606281d703be0872839c38b043920fe42e883e9e873d0c02690591ce541c630d82bca0db012c0248011184641b2837c1e102020312836c103018a07840ed821ca0b316d47ba85a70b2e164c7b9825f04860a1414782eb20b23ad27a1cf731e8641ae1428eb49e87164c2cb804f1e8616e40268e730f121cec3ca804104be093414b827aa0d31b6432b5067845e067282cc27d1e720e1477e48019002215c82c86570dae3dba832c68b02e60d12831c2a104a9418614282911d6a02746d3505f8322062c10e505d822204da82dc68b02e6140a82cc5190a423d9c82bc3e50c6204442665055826e414e3c7876790861d9a828c03d07e9413e0af8675030e4136351904b8ee6209443350498f6621f442f50478d8614ba046c09d0189022e0468011011541162b88580a08711a40015041a07e064c0ac503fa02608740c68158a07b17bc054845ea077027481cc2a104f540960ac801f202604140625013822e045410e449b8c2e126a37bc5770c2e127a37ac6f50e121bda3edc0570049001e11e830b2025000e003800320491e6e2bb849a8e8f1d1c3cd47998f32208c3ed503785420af281ac87d10891f7e43587de8fa71cec3e95033800240c62dd824ca05f1f543f0502d82d20872815c741100140a60038001106316e4200473d8e7a20c2813c5d90b1219423eac73d0fa940962f08442a0471f8c42e87fe90771f7c435883a8f2f21b43cb436186460d82810c86b0f291d6e426875aa03f05b40b88024a03b05bc0b58024a03705940b18024a0331b0c0da852ea02f016412b4205840a080435d83830dc61f1443e886ea02b0c0c08c82d881e302bc07842ab84720aac13b5013823218f416c5011841608440f8500d836206d42305009841a084c0f85007a01240348034fff9ffe0bbc1708f06a01f364c1758dbaa01b0bcc1708f10a0171a640c0898ea0130bbc8045007a00e402617c82e71e09401e77c82eb1e7d40162538af8a00712bc2508926a00312b42518ada9fff3bec1738f369ffb00b4019803119ad) (ReplayFast.packedGroup 6 0x14f458851f98c8a14ba8fbc037010947d60b58340a3e70d0434282daa3e306bc0a181eca10b0b0484251ef82320b528f6c1730a0947ae0b48504a3d30ca43de8706840b09bc10251e3a3c6479e26887110a5d413e2b0821102ca058c8a59171209d479633c8328a3c71344296850308a2407a8f0c451037a14c28efc01b02b1477622491d68e8b1d140c3476f8ede07328edc721044217dc05790aea3b306e410e51d78e121c348eac53123a7084c3cd48798efe07423b8c1a70d7621e40e847458ee21d128e8c03b0189473e1098530a39b134482d500983e640240f88109006e01dc8cf51cb806e1e0c01251c98f06020a8e3c5ef0f3547163948578a3871ccc2bc51c18e6e44ba54bd0b1152d46fe80b8436a28708dc39b9142a37b059c0ce51bb89e21bd28dcc23522fd45ae13d82770bde45aa8dbcdb105223e628dac2350af546ce204849ca3630a1476051af8d8209f28d6c28f1dc946ae39386f2a35309b41ce51a79a82097c67f51a585023e622bfc2891ba515662ac857ea2ef08dc8a1455b8456156c8bb51a38872126a8d0c22700f600940d7813b03d5428605f90a0a33f06bc0d88024a33b05740c3519b836a07c28ccc21d06720aca3adc75b0eed465e112814b219a07aa8cac1af028607ba8c9c70b0e221bca889d11309d207ba8c8c6830e39463e302848ca31b1b241cd918b8c821c7214ec6050539462611490dca30f17648c2c73d0f15460e0278084a30314bc3888502a2ff1ca42be517d81a6180c857517b81a603d28bcc26d217d0e0e0d386bb070545de399857ea05b15d48164147828e04ec012517589b200922aec7290ab945ce0a5819ea2e3030c0aa81ec8eaf427c3ab516fa03a0d1a8b6c6cf0a6544e6300913885a71b240db82d3073d45ae0df853090f31b8c3bfc77f10f145a61488d86a2cf36241488eeca223074488880f4a2cb19743765163841a085c0cd516182ce0d1a8afc04d04a9424e84981d0a2bb183431650ab8e6642aa8adc1b50a6145662e3841aa2af156c8aac22b0af5454e10981088a3b1ae428e515184d2350a8a7c5350af5453611585570af5452e112814b03d94526224849aa28f1aec435860304de44b6422909f0f8a44b414e42058d761b8c102886f213e0a728a2c2352287154c2bf5141837e1b3c298513f880a126289ec405093a18ae38b85048c4b18ac37d8624a2771b8c37f8626a25f08d4822455d8aba44ba89cc0d5091944de0248082a26b069c0e85133813e0332898c2350afd1dbe3bc876ea25f08ac2bf512d84020e0a895c783010d21463008628853f181414f40f781ee2144314512983a203e4888c75b0ef5441e85e86e2a1eb20b441450df842e0682863c231208942ee03080af01f11e0e024804b04391d0e3a18782a15f03d431388518ebe2142840c60b093941f601a80c520eb0064041506f844a44a2827c0bd004940ee305862ca0731014282502781aa03da812c1730d16416c2698349024a0b6a440c1250c8e0b6a43fc03b204921f601d907490f716ac8134873847243d2438c50d209d21b601590ae90d71c8485d48638b5e4202078c22101e115f62b8857c90bb15cc88848578d8241f2426c239220d212e1e790de9063059c863482587c220c2411c03520dd205e39290388fa308ec81d429d879e0a72223c3e3088d0ff61f083fc88070f84201432b879a0caa14fc3cf053d0a661e7829888870f8c2214327879a0c9a1bfc3cb06fd0a6e1e7829a89970f9426543ff87c20ffa200c3e10801131e1f284c6899f0f9426744c987ca132228ec56b0a3912362b7848c8f9b1f443e647bd8fa21ef23d0c7d10f411dd63e887748ebf1f443af4207904a081a3bec8250ef91f9e41287e68fdb20943f647cf904a205a3aec8250eb91dce4128772801f1f3c00747938f9e1e4a3a8c7cf0ea11d0e41187429043208c41047f990461fe23aac8230ea9200e41188029087213442547a9909a1ea23d1c84d0f451e7e426879e8f63218c3d8480790c6201a416c87310e1205643988148f8f21cc3e3482790fa209a3f4c87d0fd11f1643e87c48f6721f43d9482b9086215a40fc843103d204642188108f83210c3e041ad90ba06b240ec85d10391fd642e87f48fc721743f1475390ba1d4a406c86d10191fce43687f28f7f21b43df478590d61e1239cc86b0e711fee43587fa8e0f2204383482990fe1c1a413c87b0e0d163e415858e8f0f20a42c74785904e163a3c1c82d0b1d081e3c382068eef1e1410347458f06081a0d6c7770359003e3a2800e8e871d0c007473f8e7e003a39cc739001d0df61e5837c87030f2c1c0438387960e0a28fc56b0a3d13ee2b684fa891f15bc2475005895a4012220c3e3088111161f18444887f0f8c21f44cd87ca1332891c23b224544762b9911ca08f15cc82345818ae2160287cc57121f143c638990f0a1df08e487750cf8aea433a880c23b220140d61b89034a14f191c85350638456418a842c3cb21091e561f08794a11715cc84550198aa2406224fc577093d09de11d827684f708ec13d4279847609e2295c5730a55405611e9014893315dc24c44978aee125a24ec5770939095e11c825684a708e412942598472096213ec23b04f90aae05082aa85ab08f416a42d9847a0b62128c23904a1141e2ba85068a0b15d428245038aea140a16ec23d05b9)) (q (ReplayFast.packedGroup 6 0x33444ce86d7199926764ce8bc3198215c42b9898126464ca40f28b95263e4c746688577133e050c1758c0f2666329428d8c7926560b6c2cf846301522fda995ccc113024c7c98e8cd105d6303c4ce8bc30ae215cc991932903ca2e541c28bf785062fda994d31f263a334417c8c42a63f26745e18cc10ae215cc4c081572645267666085710ae62604991820f042a04a40f783c119a20bf498e4981a6562f0c98f932924764c741748c0f266632944c0932d18bd26062bb857522362f8c660932b17864c7c98e82e9181e4ccc65285730cc64cc420b932f009e31e45b5851b04ba26749858980a66715d42b990a6a6633334660923b0cc615c41f38cb5192211cc94e532f8aea15cc2bb8415082e166400c8462a65b13dc65a532b89e24ca638a870f0dd94c7e98f8c26a64f19b43785325821e18cc2d98033026a44868908656a63f1c5438786f3061e1bb2613cc270e2a1c3c376870f0e32309c3568cd10ae24c7c4d2896d0c9e268a98fccc10ae215cc98f9322a6430f040f74c27998215c42b98c27263a4c8433693239282266c29d89a4a643309c98e931f841e08541e0815703dd4c762b8896c984f309c91d82190aea1c642bb82f105c22f0c6078007196a13a41a3911b194a13dc62f429d81ae0a72987c5750ae615c4594857716322c04852930ea6371c5438793118cda1bb291dd31124754c5e2b88575125615c42ba857716321294580523ba62e48ec2b885750aee2c6458084a3192148ee2b8857516591af635e923b21094c6610d85710aea083c2bb8b19165a129c2558ae1125602040845317992215c42ba857716322cb4253931587ce2b82989c5710aea15cc59453118e361c3c316530f887631e2985c5710aea4c2c986c50914a14c2e65a8b630862322286cc68f0ae215d486c53098a1a2a42983c32105894c1617e824296ff2dfc88d8b76a607013c20b53018d9e06fc1ce515980b2456297fc72d0d654bf634c82610bb1454e1049152a52f4a5c49a52878b564a1a97dc23524814be61bd827c9007432440181350a1a132a97bc047049947a633b91e8a5eb0a0c68b52f38b3e09f2978c72d0d564bbe38b862ca5db1a4c28852eb8d8614aa974c6510bea174a973c27b25cb166412a52e38bde1182970c2a104f54b7e1c282daa5bb0cb412b52db8d8a1bba96cc5bb24014b5e2dc842b0bb14b56218861f0bad4b4e1fe929909914b4619682d8a59f05f469e52cd814e02a41ce522b8d1648aa3cbc7970f1514860898635099912062408520a597070c06652c9802a007c06452c780320322947c035251d4b1600a801f018d4b0e00a801f019941a63189068a5831c8c8be52bf8d2a195295ec4310b7201142eb806d0956100295dc5b90c3e108c2eb504380da43942eb502f8d321762814c489208640bc81452b98b72175a95bc11102694ad62cf827ea5670bcc121425984f2096413b52b182be48a4957d04b03054ab60878134a55700cc0bd826524a14aa62cf8670a30b46142ea52a78bde02a413f52a5805a0bac7b352a3a30a175a950d29d16014a7e00883f4a53b2c44286898aa52b16ac1769294a537100c2659299a0561f628c3c5ad230e3d9a94bc50d125549d608782e924e94a563199286904b1e243e98824a527400c56d84a512314a4601982f102f649d212cc59900320962947c085251b0064063528b8b720ff2290c52121194a26027841aa50f1a4c32a5285824a191c16e528380720fd23bbc7a90eed4a0609a91210ca949fe31e82d6a4fb1e6c20e527b8d262a5a93cc09d04ed49de0199275826a414c7b35273885616e40228402a4e300cc937c13520a6090a936c6350226132a935c17f026949a64158654a4cf1954932c82b0f1d0dd61ba81510339498e026825089f7143427d526187961aec41349cb95d62b6c2558918875b272c54383ad14fd462e322918a8dc71aec371525f9c360bf47b2525d8b6a414292dc65d0cd2185292cc70b0a091a6e33a85090d35495e1088532a31f035c8c7458fa056163a92ac1690335494e01682650b660bcc928c06f249f1cec12147db843a047c3ed524d837e1b3c297524b8e4a198c357524981b2036c012524780f601d401245598e521562922c6bb0701490e11b857aa4831cbc822523f8cf205841954383876a09bc1c144fb82be19d427d523d8f6e1f2291dc7c710511dc61d68770a473407401282cb0689422604e823b211148de692817d1c4548d633b832aa15b42b459f85fb161d48ce9198f7d0d2e3fea919c6930d323e02918c5cb14ad48be86c89a3130614244cc50d9a1ae4364597522d8392072c6b048518b9a2142915c1730a0d48a633a869ea44f06bc0f5411f8246047c10e49a98bf226a2912c4d109fd488e0ab81eaa443445c0b383070339487e49a84a5164548760d9821ca367039c30591b2a33b06cc1ce406380c6467290dc56122e247c4012521985d237ea8e3c27b0c1e471a90bcb3d126a12ac59152158c2e03a424e51e582c24792909c2df23de401a908c935164612a4576520da41a24d2907c1b321d5483659e84b11621482e8f081bf22d60e72849c2210eba1df4849520982c219e410387bb0651481e09f814f00491d6e3ad80f4a40b00d4062520389a2140a8fcd1f903720b52900c043049d47e60fa91f905ad47fe2f6827ca3fb1ae437151fb93de) (ReplayFast.packedGroup 6 0x2f42952c26925492dfe2ba857716fd4d168108748a687097c1348b4ca683027413d4ad999122b6462b533f8aea15dc981533d8206020a99cc7510fb949460219250a66f15c42ba9309a61225b291dc4f716552f1e2788b7497430654081910896eb2f1c99c800324762dd400185ad17662e849858bcb266e0f8c3c3873d0c3e174c3498bba975f15cc2bb809f08c52e862f085e3175e309c5d0523ba4762eea5bacb7509ca2eda99dc3d117492dd60148b7500061c6c38785710ae613ac5df8c43175e146c3168bb30c3e2cd299ccbaf184e0a145d053378aea15cc3188633176e429c5d15335905e174a998c577195232146368c530c3e2e062448adc96f32de46138b80a65b335466486dd18914c7e63e851b195117ce2f985d2a61f16ec2dc8cd0a5371b5c32850298c621952014c0291757309c5d54cb58aea15dc2dd85b919692fee00f815897570a441418bfa973f04640ac44c389122672126c5bb0086098c1264029898613b40144b95884640a2262c195010500a62618baf0052000c3878719098a13ac5e58bbb0d561a4c2708c7909ee2eda262c427177500a65d784c300062eac5ca8bc70aee15d488d8b9f082e2d2c0218263005213845db809307c64c2c2d485e1098a20bc96a8bb2898b1ce42628784972b000c38785710e3215cc5dd84eb17961aac3498b3689872e542618bbf25362eba985c5750aee16ec2dc8b9f22362eaa94dc46f1796000c38785710e322eec3558693253648ee21984271696105c5d54ad98ae615dc211848915b1130e5ca84c3261e4c2c23784e700061c3c38c86ab263e43ce273857121e6146c996923b21ad4cb6219842716be105c629531f8ae215cc64e851b166d4c2e2618b95261e11bc2738003263e1a4c64e851b000615c42ba85730aee2ca45848b1f07ce2b9c1fc85d118ae105c985531f8ae215d42b98cbd195a146c594931f16114ca699486950d26308a994ccbd0d3230b2987c00319024c4c987869318e14c4e38787190d554c3e0018c710ae231ac23a842d25372bb491dc3e7162144862ba85770b7616e45eb911b189543ce2b88573166d435e2b88aec99a315d42bb8bdd2236315a666c037032a33060268088996b2f9c88d8c62994b15d42bb8be92236319a62fc11905b5130e5ca800318ea33240498c5f000633242d5870f0e32139c65086ab19621a4c2618433084e32465b3841718b5130e5e183e30ae215d42b9857718f213dc62d911b082e2f7c5b3804304c61764417873909862cda63cc5750ae615dc5958ae5163a0f9c21d8b0498bf2f0c000800500522d9c2738417194232c462d863109ee109c94d4bc38aea15dc2dd85b917be446c62d4b9589e20a445e34b6b8a361482185c63d02320c2c16d499f802a43ca3a9c5710aea2b82001c753000613ac27284f11982329465a8bc302fa2dac20b8c5f09ee267c5ca847f18f2303e28d9312972b1d4c2728ca5196a000c2788bc302fa2dac20b8c5f09ee13ac66085710aea083c10a8b9503da071c4f3499f8ea613946528cb5000613c45e1817d16d6105c62f84f709d633042b8857519222c0498784751729267602385bd08011d96318912120b91d4e64887530eca2e5423b8ccc8ecb1d4c23285730aee429463c84671982138491d8cb5194a2dac20b8c5f09ee4c3a3a9ccb50ea6334438a870f0ae215d44ce87650906303a4cec7190e1e1aac00181770ae226723a9c00302ee1c3c2b88719196a1aac3a9899d933a0f9c86b475399a22e549948cb50e321c3c355899f0ea631e438a85710aea1d9423e8c0f9982333437686d716611d962b8857516011d4e20b8c5f00061d4c66084e1194a13dc3b2848919211d962ba857715ea2c741f390d88ea7024c20b8c5f07c200e400181770aea15cc28d8ca5214e139c6078bc305da043c01781c7026e1d843b287390ea6010405b80ed01054ca63878719196a1aac5b58b950006086c2b88575041e324408480ef252d48ee00184ed196a05f45e1499f80061c3c2b887190ae632d43558b370ae215d42b9850d165121c61af88708983013c8594003800632949948cd1199a267c63c87150e1e15c42b984c109da3304376851b0dae2ce2260c003194a130491d8219041e32d40cd84f7082e317a1fdc5e108da146c21f4003999a4ca466885af133e31e42f083e3098248ec10c8575041e15cc85384e7181e2f0c319810f05da1384660819b08da218c20b885310b2317c3ef878521920fec0018134882f15d42bb8416a657119c2448af8a653130491d82190aea083c2bb84e509e2329465a819b09ee317c20bc04f086a105a98fc3e70a122b9a22dc5750ae615dc22e845b003e4c762cf84de988715cc2bb8c42933f15cc2bb899f172a310e23f90a4984f15cc2bb8bf7815217bc231499f852233324c0c63d05b513062608cb48e87006406244c197ee260491d85750aee13b427584e1090611f41f38bc319a2267c6528b95199a31e426083e5098613dc01780930bc216bc62f8415082e16dc0208742898315d42b984c10c6632948538c0e97ef324438d870f0ae218b45fb898b094626825fbc5710aee26524cec70f0ae21c644ce499f8ae215cc4cd499d996a1aac94e4981933a26042b889a4933b267466085710ae626049918c27041e08544cf8c4303de0ec4188931c933f0f44613499d9982))) (q (q (ReplayFast.packedGroup 6 0x90a5bbc035009a4cf22c7c58f17b9275e2b883e713b1163e08984270b1e275c5bb4baf89ca1aaa5bbc5750aee00a45ba8b7709ce310c5ed8bd709ee2ebc56b4ae589ee2b8256fc01f002a03122f1c53b13cd163e2c78bd70226109c387871915be178c5ef4adf8b1e2f5c5e781128bc713ac3558bc309c22b7c63c458f82260f840488c27179a310c5bb802915ca2f9c2d485e309d613845f48bdb022213dc318858f09952b966218b77005204a45ef8571041e08546218b7703da071c5ec847507ce278a4ebc9d70226109c38785750e3213ac3558bc315ca138456fc4f717b5275e0898427025215d4107821517be2f4c5f48adf09ca2ddc0f68bdb038e13dc4eb4bd3884e1c3c38c864b0d261aac86b4adf98862f5c2ba857309d62f7c5e784e517b613dc28d8ade979f15c42bb8bd90912119c1f38af897872fa43498bdc975f12245ec4b7f87ce03224f5c3d1187513062518a4887cb0bec4f5411397862dd408984e726a5044e5e1802916fe2dd40898b4d005a16b404883e5185e32943188bcf17aa2ebc3c287890f5e0be4260859b26992ebe2ef8baf17a6312a5e7c5750aee446c6178ca50c620f945e1802916fe16b40488be718c61e144178bce98c7177c2f08baf17ad30be5e18bc6979f044c5a682690b5a02445f392d517b12f0e6688113169a00b413485ad0aea15dc219817d24ea2f3c9999353178604445e883d124de0bdc9a74bc384d216b4178929100164aaa089c41717aa30bc5bf81130b321f445e14c2f882e0a446314bed83ca47425e9c5e50fa22fb25e1cbed050a318a2c5c5d10ca9130617582f3179e2f4419690148227044c5e78bc317a213045ea8c2f0b160bcc5e98b74985f044c5e78bc317a21304387871921722fb48598b7509e232943568695152e0c1c1408c2ea173044c5e784c117aa013411c90b300522dd45bf80370232027401250b382262f3c999935317862f4401982670b5a090c3c890c919a232d6088926a822713045ea804d04321c6415f8113068a095a5d0c7ad0f0a0b1c2ef92f8822713045ea90ef22be044c5ea804d05422fb41418b7f16a700d408180868227044c5ea8b5316fe0a841418bec96a700d401982e906422f540268571189e040c041817706d242e46218ca5189613ac62d846716770f9c544411397aa00a45ba8ba116fd02462db85bb0b72044c0488b4d09822cec5ba8b53179e0bac5e9c4f119492d4e2db85bb0b7202445a684c116762dd40898bc317a243cc1778ca5185e0c2c1c28cb5050a2fb259dc5bb0b7202445a681130b6e2f542c5c2e905e22f3c59d8bd0812309a408985b90b7602445e782e90b6e16ec2dc858b17aa02445e7811300522dd45bf82e72691162e2dd85b901222f3c2c58bd1022615d42bb911b05ce4d2a2c5c2e102250246987805d0b7216ec10c870f0ae2083c38c809117a2068435981810d32268a048d30f00ba16e42dd82190e1e083c38c927b025205f40cd8091194a1aac349895a812349ec089863d05ee16ec2dc933326a649ec088930f02fa00ac08982df0b1616dc2ba857725ba446c8598b5322422f4c020801b0e922dfc39c82db01220e145e652dd97aa0cb416c801b25b944862dd85b926664d4c088930f02fa00ac08982df0b1616dc2ba8577223642cc5a98bd30082006c3a4873905b60e145e680971886448293dc5b90b7616dc0148b7516fe32d493d8ca5000e0cb45ea828f269149ee2dd85b9022616dc17c934c979f15d42bb8bcea1e70bcc089c5b90b76044c6684c03807233024f5c1c90db61d923d7c26904851336932824282271ebc2dc85bb02263294349927b0e321c3c35584cd16ea05449aa44cd8f5e16e42dd8113194a1a4c93d87190e1e1aac26685b702524d5410c820f03360da420b90ef17a91ebe26685b90b7616dc4f5817d0f5e2d345e1c41717aa2cee02692dc93d716ec2dc8c0326a61c6438781130d563294349927b099a1c542b9802916ea2dfc186815709da310c5e186f12242146c87989eb0a7a2cea601c5750ae6429c9ac87af8b7216ec0898ca50d26160c2c4865510a61eb42db817d169a105c5ea8c0321de043c98341138b7216ec08984e526a5044e26685b90b7616dc9858113178e05dc99b8a9702fa2d3420b8bd506da43ba089c1130b7616e45a684330b0600b413482430f2243243a7806f00164d6a089c4cd0b7216ec2c485b7082e2f54877804d25ba0c846018113058a1ebc864935b978e4d5e0198134a61713342dc85bb0b0616242db8311060a0c3c985803302224d5c09a87610ece1eb43c7824304d22d3420b8bd518064c1c877535782ee05f45a6841700722f54617804d051a020c0818b7ea69f30bc88d8bd290b720fc2fe44cd8b7616e49ad935317a24d5c1338b7500522dfc2c18589188644842788ca5269e214c42d87fb0f26090c00284cd0a3613b45e1535ba6ae4d662738b74979f300c88d8bcea6af08641078129033a16e42dd8cd117a205fc38c870f0d661a649aac57113454d4e2ba857717b6446c6295351806a02229a7c5830b124afa5a9c5750aee1054859841f008201ba5a6c5750aee2d4c88d8b4ca4f7192c2dc85bb0e1e1c64355927b19a14d365ba802916fe0bcc5e8934926970f446175349807615d42bb911b082a42cc5e9801903ca4d1e1f380cc97a315d42bb8c1b2236) (ReplayFast.packedGroup 6 0x3f4a77cce1705d23be29e0c2c927820e6a9f4c0350109016e208805aa7431c5c9d08c06a51b004494653e7874e27428b2c7130e1a45929f2c0311ac14f8e4c184a713294f8672882e91e554f7e28788e4a3f747ec5a053dd85ce3c7a9edcf0705d63e6a9eccb3d1342143459653d78b7e10729eac63d05b14f4e06f84989f6f128c4f24fb381b6016a69ccfb31f6e10c42118d389f6f35142128fb69f6734fc7d9842b1fa54f468f6922e85db3cfc70b82ed1df11dfe3bf898aa79f1f141be53cd8a7a14ec58453cb8cd22f729e4c09b013208729e3c03d018941ce38d92af272241ca9e2c5e904f54f0e052821ca78308441a2539b85a24e6a9dfc011003203329dec54b0a554eee1fc8dbca76704ac10f871f0c9e4eca957c5e904f11a8e95786a2951b17dc2fc8a8ca73f153c9cf53b98cda1bba9dbc71702e6185411c823d06914ed6304860b0e2e1a940b48505221a007420c42cd86d20b3230cc59b0b3e18629d9c15d0cee4e229d8c345068605bc12a52d587324b541cd53af89a6140a9d6c40509fd4eae01d8158a75303049d3c56103e54e9611c823d06854e8e2f4934090531c4c38686ee902b205441453a1880a4e52603c613180d4e7e26b9290a73b154c8da539b8e261c5c26986610c914e6628184ff02e210629cbc16706de438a166c2cd222d1be680f85048d4b134c86746a18d4a1be4350539589a613fa9c9c4d320b516061188580a723028413d477f95a2143c58841cf8d7206a4370877f039d1e061c181a70f0143d687a91fc8f031f1c3c0538f8d760dfa9c6c11117994e2e2b286f2a7134abc34f46e5870a09e235ec56b0d7906262fd853d03121dfc3725387803e006c07551e982ba47a29c2c17306914e0e38687170d551af61e686bca7030db435653398446242a939c04524e64ce4036537f876e4df616e831aa6f7374434a8dd4a6f304ac0c15377809e1262631c22718c54dd61088348a49f05741945135875244d23b7c12b043e1dbc0c14069a49e01a29b9c5b9230d439602290e525714dc61c7821ca09710c47634187830e412c34f536f82e60d1a9b6c01b01094dae6a18fdf08563ed29b4c3bf0de54bde2de92f6a6cb0b0478350458416411243cce4b05d23c920fcc12126c907de2b0914a83ab06a443c91fc83a70e1418d418983a607dc0ea4185831207e40c2535f80aa095a96fc30925bd41361bb808a95ab026c9af477391020d2239fc04b0a0d081e26a8024835b17dc2fc8ad4825b016412a40958bee17e452140638cee4134031405f8c9e1c7c06a856f04461a7c433885f0ee61fb41039261104e060c0c3848d021a025435c812b025a017c0d6873ea6cf06fc0da83c8a6cb0e1c16d536384f64d86009801901111d0e0088742a6bf076c062534f80764d3a9a5c01326954d761c5827ca6b707a40655359a02605629aac55f0ac6032a872d0e500d94d4e34a8ff4a69f07940ac801f01890ab61568618a69b027406453158f664c529a5c01901094d26197811d05b14cde9a2806ca663089c0f54a5f947e17ec52f532b809e106298ac85f0d3d4c3e00c827aa5ab029413d52b18a1a4ac2904c56d241142ee11090baa57f16ac95f529b8b5e4a6a834c5a925a90bee17d9068a4eb00cc93a52ab85e24aaa910c3692441018e1118062a4171b3c905504f8416413a8a3c3ab228d1ebe2d687aea617040c9024bc380662f0a95dc5a9257545c62b09170a11f0f3c84752d984c64b62983c0df210140d63959034a03315cc80c4be38b1e2f8a899c03d08fe44ca804c227201147b634591eca5f3153c97c43298cee0ca297cc4d1252149ee93d8ae6939749ac4e552dd9f8a3fbc28d8fe6a52306d4297527b926212a458f526f8422082c0f6526ba4d612a42598b20a4d7249c2538932a3b3179c23151258b7e1062890c0530439400e801892109522be2879d0f3126612b449050f3896612bc58750d785ee0b9c70750b9844e036c10e50b3821e2f3282ad0551e660bf4708505585d60ba472c4cd1a1da095c0b2912498f3462c16d4c638aee037c10e4c2f903a1ffa597c56d165d303e72082fd1fb9301e30785a497d317dc3908626891f03542558601091d2f9e04e827c97bb1c3438986ec97b71c943554b57845a21749238af78ae647624f0c22907bd275e33386b08ecb11a42448afa8ea700cc17e876488df044c10782150ae613943a98af7171a3274014812909d607b465881c713ae11bc6388c2717e20a2c65c446f8a3611bc4f049d7805232c40e38c890846275a57bc4eb0ea62bdc57fcb910522331257bc113084e1d4c2b88575041e08542b9853515ee13dc57f84f103da2d5c580853916512d5e2b8857513cd2bfe27b85710aea4c5257bc75309ca2b665c4829119511d4e27281130ae215dc62184eb15b21d4c92e8bdb15ee31b49958c8495ef139427584f124ba2f6c5ba8c430aea15cc27b8b5715ee31ac28d8aff08da32525abc4f1043215c42ba820f0336303c5ab817d13312f6e65084f707ee10dc6468af782064c5a3a9cc4307ce1c6c387862d084e0fdc99884f70ea52b662758cb1188631c42728c9d0a36044c1fb8ad915ee322256ccc4318e20f9c56c4af78ae615dc244846715ed2f6618282d897af04440878c0697ab0dac0ce4bd38aea15cc31d84de979f18f43384bcd806641541214bc385e2)) (q (ReplayFast.packedGroup 6 0xe42b6928b18ca10d4a6b8088a51715bc2b6928a899f133c6674c4784ce2f0a60ac09308812c2e81184c8960f15bc3fb84bb897603b404347338e6632ea565c56b2056207c2648cab09c2331c0e38540899315ac2b68111099114863ef8818801b333ca6d852118fe00343f884cf8ade32ec21694d4801b15bc2b5856d0fbe1fec21f84410b1a003426784e71955148627685208237046c0124733885a333a290ccd3160e139c290924d29b615ac3998b0923862c2a399c4e70a42493465d856b07ce333c2168ae723862ba2290ccd30a4211fc1488b9a8a4332ec66994db0ade1484667861f085a18be5698acb15a21ccc81d452189ce32ac66994db0ad615b460a87fd098e18bc2904c15883e536c2b787f3096a2c1e30f8cce8a4332ac6698cc70ad615b4264852129ba042c60a830705ba311c37a905b0dba2c1aa6ec56b0ada13242638521021618bc16d8c14a9b713b4a6cccc708e6334aa6bc1770a2632ea1ffc56f0ada010402783ff18c9535625a861f19a5438e03a90e2888b178422254d389562a3a949d29315a14a9e95792a70f355346340871c80c7143c03148718446018443852e381524b8aa66c059299908c6118857aa99f1c3424e4d9985d63662a66c5c70831532e41a85d2a9931a1c28251ff871a47fa321d18b05ad18fe321863f0e39531e341871d0c86141aa62c6390c6e1c720e8c221076a02bc0e854c382860554072429f81ae0a7a611cc230439530633e867b0b4952fe3988373295d52f630084ab0c4d52ee1b79160a97319fc35554b78cfe40e62029039296b085c24e54b3880a10daa58c0e90c2e527424d54af87822782a56c7250dd952ae01084609dfb3bf41758f7480e719fc282407180e6000403854a9877a4672a53c72f0af152962e1871ca94743340f654a18b962832a4fc2390565527686d82b2a937052c0f754998c7a0b72a4bc0870092013c24e5495809e021aa49c221076a02bc0ea549187820dc44f0548f8cc652362b186f4a9171c4c384862c8ee705cc8f6905b025a1dcaa44c5552485463e2b187ab8cda1bd2246c29d231e1fb43d5413988de000a099c2312481001609c800502650806100848ca90f2cd459f853b13d9521652d853b13751d4e2d9875285f716bc17d42ad8bd20ab29d7c683275d493e1ab924ea72b1a0c9ca457d846215f23d7c02d0f5d0b3634282cca73f1b1c9cf46a58d061a929b7c68b26dd04b62e3812ca41f0efc90748038222200a8d0c07523411cfe027873ea9074c3451754819ee2097c739547f8b9a1744575547d84ce096c74a547b88ee11a46d154798b7e1692738cf6104be39c273dc25f1cf539d673a825f1eed515600a801b011150266c09408a2d345a4a2a82831ba551de25188ea9b030a3c6c04ef59dea37a26c0c291050a3602a3ac61f281551ce743825f1f5951c600b801d011144960279124a8df063c10e546d94b229442868956a8d70ea44f754699b9a0a0c76f5467880a47b2a30cdb705063b1a740cfa104be3a02802d00528c22c3aa32c4ad14ad518e73f825f1f2d518680284a11641517e026943aa8bb1c4c38b8507042214baa2dc2831d8151661468281287e097c6c54e89936a0ea450e41379f5e097c74440b7838e04dc00680b6a88f295c260c4c1147950aea158a2ea2cf459ca235457845a066aa2ad1691dc9340e681826904ba3a622e0c5c104a50ab62e082aca2d30a148b45453851a3632a28c5ad085601143a5544f82a2067a683d44f04ca096c683544f9a4a097473c544d9b5a0a0c75d542585225092a25cd4504be340266dc29119b5509612e9424a8933a4412e8d42a88f3bb41418dde9b8711dc2348dc2a88b128c5915443a8863a6c12e8d4aa88709a412f8d06a8833d7469084311ee150fe14682811ad535266d982831d85340e681825f1a9150f612e8d76a66f08cc1e190e899cb010c99b4cd999b2097c6724e778dde13ac3794d058b5a3fea67dce7719f6099c12d8d0499f733ec6914e7784ca09a412e8e76a877170412a4cfb84be33eaa1cc5bb286f097c8c354359cf20a1472e542384ba508a68acd1504be33e2a19c6310cad33f6a198d3304be33f2a19c25d04d23a12a0ec25d283950c62538a48a0034004568542f91ce12b4478542d9a7e0974745530da61a29629dcc7130e1a4ee267fccff28594ee61e193b899ff099467f542d9ce2097468f54278c1e42349e951a7a84e469a67fc25b19fd50ae4ab850f14b150a6134825d1cc5509e134825d1d1d336e1428cdaa84b0a146b54ef585063bd297ad2f519cd508e021874aa2cf0a148b3541d80865072a10c5ad0e95507e7f88fd50862351aa0ec5b10e9700b43a58242a83712440675419a0360682a0bc2811f4550562d88242a82736b42358f56a8233e8c1488db2a81f0a447be540d8f961ea414e540b852236daa04cdb905063b22a03c01700420332800d00115d55016282922e853709bc14d47b986561ee414d54038416085c08454018b96188a3e6cb3d1646129c57647bd8d4a1692383c211042e02ac80d4381879619dc1a882c10e0e1ef43e681ff865207fc1c053ff8a9a1bb202fc35d0a1a19d40af805ea7fb220491553fb808e093a9fcc5f50dc51ee63d487b8a7ef1be491753f5806a031a9f9c4a516414fc617b8e46a7df3d843498f64a7db3d749f5cfd70d2a) (q (ReplayFast.packedGroup 6 0x111c25d8473101d12ee25d8b8b101e0034223803d0c3e16ac115856f0dae0ffc2c3881b18de1fcc23f84b5083e0fd225dc00d088e187c2b7858b16c200e4027843509c232bc1ff881b0fe612ea2c5c00d088e162c3fb881f07fe203e2708cae8b1715bc2c54447888e32da2c5c4310b15111e223842d08ca00342b7856b199e202c40787df0ff61fd440e84c7096e329c0768acd172e00f423f848318f6330c04b854117f2070c0464acd88ca15ac60a8c7b08fa330c2738541038e2f1241dc0e700491d0641d880b199e31543a08c9a90771f4c3fd928b098e3142409c7f5101d1fe66578c9f199e319426347f19016204c3fd8793098e1fc42708c7f17791fc663f8bb48a7f2d845b28ccf09c2202c29f8b5c8bcb1fd43eb458b81de12da223ccb70b1608ac006856d0d26144440587d3251631842238b6d086a4a0a223c00d0b1615b4349851110161fec2638ca710261e4c2738c7f1789025e2b7856b012e179422347e58ade15ac2b68b29080a2c7a3a0d28b0fb240ac263458b8456107c218842d0901151617a92be89034a0c5b0422b801a08ac2408ccb085a32da240c41f0b4e16442a28cb3085e10845b48c5d25120fbc659856b0902328c27084d1197e11cc36b8b09238a2c32240c6310902131c65f88050ff613b43b58853178200cc17e81110caa143c09a45878bc210fc41d85fc8a4310fc29083fe8a8b187c21684310846107c2a283f316c2315464d804f09c232bc23983ff103e2c1a2a2c5a70c6210b42638587100a1fec276879310a615145dc4587885a120465745458066162a240c47316dd08ae00685450456169c3f28acd0b0e187c317848104d21d043d7828f05fa1fc489981e703d22e9a3f8c4ed17591d06566861f0c5e1f9401e85a70ade1e443c587f90e7a12f42ee80ed0d2632ec63745878c3e18bc2c38481007a15bc639809f0fe21e443fc874109791fc63d7828f05fa30f45de87e183ca44ca317c56f08d210fc25a87f30fc1161e30f856f08e61b5c25a87f30ff220f441b85fd0b0e09a483444818c3e15bc232848308fe12d43f887f70fbe207c21f83ff18e508ae2a2800d159a187c2b78481045611941f4c4b50fee2044667422ba16200342a2848104561a4c574862f07d22bb2574c56f0ada2c645978ae38c161d4e396862c87d300342a2848104561a4c56687e50b2615bc1f484350c5e2c8c30590810c5a085c92c462f8e5a52e21f4c56f086e101484a8af908d22d52115c545001a1a4c566861f0fca16442b7856d07d218bc1158aeb165a52cc590422b807a15b43a9843715c64e0c97d92410e5e083411586ab018e4a3433f809f24f92b8e2b7856d164e52cc599475395c62bc439794b887d315bc2b583e9090611fc56e8aeb15d2475c2bc462f8a8a00343498acd0c3e15bc2b687530c5e2c0c57d8b15270652da3a9c00d0a8a1f94566847308d22e1c639810326b60a3c61844818b261f94566861f007a2d840818bc917ca11cc2348caf18de4d6c04f84811872031c64d86d90386079c3a98bb897cb15bc25a862f0fe210d43e9928b18a92f262b7846508fe12d463787f10fbe10fa5c3c09f20f12b3e027843501112b363f285950b4e32dc01e8693199e202c40988110fa61e4c41a928b18c22b3c5e28acd005a09a49528cd30bb2304461485bb202a0cb45f24acf807a0bf43d78acd96da040c5e4462f8ade18ba3f2c7e5172e15ac2b683eb07de31043fd84c7170e13845c78473159a13445674c418ada202c9768b8a985f16e4945869317271f4c99a47e58b260a445c9847508d6330c63d8c2f0fca0bf42768bc4985f0a445c9847519861e243fd84e1098e329a5c9c2910ade2e4c3c487910fa61fe494584b718c203b40778b6d17eb00e45e4c43529292e4e2d3829100620a346698bc88fcb00c47b3828304be2fe45f280a925c115162a287e5172520662768bc08fcb0a446654545999600342b7856b007a2064232848308fe32fc63b86d7087e1f943f0881f0fe6151425b81c301da0a140468bf4903300f46658593001a15ac66381c3253230bc65f86d725661514047809f103231dc3ef8444985f15ac0f48c2f18821b64586854916254ace2b7856b0dae151440d87f30e8212da94cc1c308e611a465f8c770902079c0f48ca31782310436c8752998f00f4665856f0ad60334047809f18ee178423484470fc21fcc66384b699a7099c9594ccf8ada4bb2663c0ed019532ee04f80c8995712d43fb881f07fd31fe17e87ae985f15ac2a8855d161130562b7856b18292f2662283d118512e6e14b82bc8b170bf42c58f66898f18c42b5856d098d2dbe2b5856d0c620ffc61784c687ff15ac1ff453f8c6215ac2b6853e8e67027c012453f8ff6131a080c09b2792417c08093e887ff1b5c29f400d8e662e6c5b7800d17920ffc6558cbb0a2715b40be8513099231963fd880a87ff31fc1ff4b9b999e0ffc232800d17922e6c9418c65195631fe27094d8973700e41ff84650b26334c23b847308d22e6c6638c7f013e42342a78103018d319621a8c6525164a642644acb90221f62267c099013e1e6a1ffc733001a2f241ff8b6f199e133c3f887f70fa61f7ca6a8acb173553569458c6519a610fc63f847f04d215bc2b68a27146e101451c443f8ade15ac2f0843e87ff333c39984cf0fe21f4c1ff87f71022) (ReplayFast.packedGroup 6 0x32cc5b48ca30a56144c40c453388b215bc475856d1632014c20f806307d208ac26883ed08821034205858b19662da46518513178213b429780a7037306e4012445980a6018c115856f11d615b458c8435007211062689395244a140438886870422407c2d284590a65014e031822b0ade15b40298b1911d62b6c220862f0fca4a0c2a584d1101f1a1c26ec58b09ba1694227852a8fcb1f94210842f16a11f9662a842516c118be2b78053088215b458c922500c5137626e880e888315bc0298adb11d615b458c87e5088218bc407c68327311f9603183e904561a1c659842f16d24a0c01c854b240608448f1462f8ade014c475856d1632018c11584190b161694008844107ea174e22793bc88831344031405380c61104268805289fb427c8bc44bb980e125c24e8453042e124ea6485a480a70fa46598063092611242b68ae1088210bc02984e10e81014e0318493089215b457088ed08820fa411584bb0836014c27e44bb8c26104c3cd8b6901c600e48ba44938ada2b841f4822b09762c042e984ad095e184c317444180c60fa4115856d08822b84249844909762c0424884ad095e18be596892b0ea632cc9179051250642a22e9c22b253e106a249c56d08822b84031822b092614cc10984fd8c5e1e6a249c0630d8e15b42208ae10e261e6c06f892b095e174a220c0630822110438b87130922495c28144418822103c031822b0926085c3cd844909fa11042c544fd80c6124c10b879b08920fa41158cb307ea4a0c00b8b69085e112456881691306204c828928325f2500c4ec891901622e2c5b9817d1689124e208840f00c608ac28187110d060ae43cd845308921694220c01707e90ae610984930a65018e1f4822b0ade15ac2b682b921622ca458f806308221f94573881f0882203c28180df0e1624c425984fc903f42c42b582b90ada2ca42b78b1f08221f941f487170e1a1aac40d480fa16215ac15c856d165215bc58f84110fca2b9c207806311de0fa4115879b0882140c38586830b4a112c58484ad09fb18b459a44418ad623bc2b68b290ade2c7c20787e515ce15a40b484fd216a266c4078b368823140427f82170e2e1272031c56b216223bc2b78b1f0ada2ca415c822b00c61f949d094b50a01018e006822b057242c42b58b390ada2ca482d8aad0ade2c7c1f48ae708822cdc3278a93082213cc0319283007211f43f9881b0f36037ca4a481b8ad62cdc573856d16521c5c867899b101f143c6594063801a08ac15c90b10ad62ce41f4856d1652416c5568ae708822cdc3278a93082213cc2b78b1f00c62c242b39051095e24c429fc2270345018e15c84f308fa018a208c56b025205444cd83570a7d018e858856b08822cdc57382b90ada2ca482d8aad0ade2c7c1f486fd09e6120c20885030e2e1e6c10680df033624c44cd835700c51046858856b15ce15b4594816928061042220d0b10ad615b459482b9045619fc2818441025213cc40d847d101d206e2b58ae71612414494184af280624c2220c2b90ad615b48588b290cfe140c57388ef0ade2c7c1158441085e203c40984f3169211f49414813a0b200fc226901e901f15ac2b690b1165215bc58f82b90cfe140c10b879b0e1a52e2220d0b10ad60ae42b68b290cfe140c477856f163e08ac0068c9b1772131c3ff87e30ade15ac82c83f108ca407c047844d088231ba405d4ab0b4914fe287853e88230fa4659842f08420fc45b4918318b90ae6858856f0ad615b45948b1f10162b9c40784110572037c0718931095e2c242b588ef0ada2ca41f882068573204c2b5880f0ade2c7c4058ae707d208ac3cd881b16124b8c25684af166a24c415c9051250629540968ccb284a2da240dc56f0ad62c7c409879b0ada2ca4407840f11de08ac22584d30b49204e2b5856d165223bc2b78b1f0456204a407c56b10162b9c477856f163e15b4594822b101e1274409c4d3180d203e2b588ef0ade2c7c2b68b290456085c06f94c90a0a24c438b8683095e125c2d2844b1611202e2b588ef0ade2c7c2b68b2904561f9426a93a1092e127405180e70ff30fb401247f7889616923f9c49709321c5c3f8c2170a0d1d0624b84990e26473a363c52b0a5a1c4c8e946a3837e45b2317c56d11da15bc58c856b16521c4c3058c07165a135c256852b0ba7152c580458b8d8e1b2c2d245878c161e6a29fc70303fa080c37e86a2897b037c24e44bb8ade15b45808b1915c212b42578b2d260e24aa25ac5692949120638b84910a0d111ea1788e4887f0a8409643e9801a111c30f83e9090210fc25d84e1096912ee240861f0ade11cc65544b58b5632bc6178c58887f0fa4240800d088e10fc25e84ba8903108c2168c54887f11cc5b78c9b085a1d021f4c00d088e187c2b7856d07d210fc25d847316de326c2168693096a204c288443f87d2111c115800d097a107c218842d0902326c232847d18de131c811843e897b111c30f800d0ade18bc29f8c9b18de11f42768bb9098e1ff43fd87f310a612d425e82fb08ee03b461c8b8b03d200f404f80c68a7f003434984470c3e16ac667880b102220343fd883510aa131c2e9858909da195417e8bb4897732bc21687f887d30034223861f0ade12ec21683e9088e11dc239853f09c22e3a29fc44708e6119400684bb085a08ac828843509ce14fc3f88cce8977))))) (q (q (q (ReplayFast.packedGroup 6 0xa441428c3f17222fcc04e838116ce115462d911b17be010c2788bbf2556133222ac37f198a0a445c8828517e602741c08c4318ea122422a84f1177d11565b384e5194232c409482190aea083c2bb817d09ee066c4c94381988631d42728ca10aea15dc20b907918b632c424484f707ce2b5a1bfc37f08aa2fca1bfcaff1992125417e837f0902309c63a83e3070216cc04e8491181a141c26e8ba08a0f027417e80330b661d843c482430a66141c3e88bde8a6716cc17e80330f12090c3b0809d06fe16642838bdf0542457c5b3886d1961141e019837f04ba2d9c83b930a8923027417e8033184e31d41f183810b664ccc1c28ca104fa09dc2ef82a117be13743c287610f12417412181c304ba124226ec091000513361e88c24896b16cc2669432892b33242408bbf070216cc6628291172202740f2930b07a22d9c612802d05e60994a0a8cb10f1e1a5c9344491a6162d9a240cc3f051e331222ac28519890dfe088810f06fd0e06319863106ff30349998ca0840711fc01e80c683ff0d4416086bb0e3e193c0ff886f0dbe080c3e4828506fd080e32786bb0e3e0b041a881ff10de1b7c37085350cee217c34e87b7064e0ca412f8203070217fc30e924314ae111e39a862c83ff1ecc3e281fe87ab0eec875422b8cfe13fa0c3c6650cb61692031c63b219d0036858800c80a715248aa400d8456014c2b7856b163e23ac2b68b1900c6061c205858b081a003426884eb07da0ae629781b9837a06e20fec0350e65061e029856f15b608ac475856d163215ac58f800d09a213ac0c3900325064144a0191532301061e26883f109ba478c34382112405018e115856f00a623ac2b68b190ad62c7c006806315b61f94272928309d6203c912406380a615bc11588eb0ada2c642b58b1f07da1102029c22b030e124403183d5057207f438680530902115422385a508a61e6c06f8459a1e61162240c18709020ae2248c22b03fa061c1ea856d0a0e23b415c91d708a616944098455165912062a591dc88ab1cd40c342b9830e1cdc15c43e98aa608c215cc56b030e0ae41f4856d16521c2c00684551336139486744558ad60d7c52a43e9830e15ac2b683d516520fa40318ae687d30f540c3856b07d21cac59c43e987d20f540c3856b0e6a17dc59a43e985720fa4432884307aa061c382856b0dfa1cd4a008b3487d3003432587030dfa1a7c216869c87ab1cdc0c342b9830e1cdc0c382b903fa1c342b588ef166e1cb4a5b8b3515ce08ac25684b3161224c406f83e90fee1e6a15cc56b0ada2ca43978b2a83fb061c39b82b9001a18ec2d181870e1a1c2c2b5856d165207f42028ae707aa140c82d90cf0422082c10b8aad13361e6c226901f0cc2197432d917115262ce459b89e906ba143c9d943d5857215ac0c3870b0e1a003431d856d165207f42028ae70b2a167c58484af1262037c3cd846100260fd215cc00d0c76061c386870905721124283924d0a5e4a4410482110af6003432e86610c7a1c2c2b693af16622c044f38a91157e14f41d98c0b187a0b0455583d506890ae624b82b90f3507f63f8849c830f141c25a90b1001a15ac2b4845511de061c0fe8405081e124457394c5045616942258b09095a12520fec4b5001a13942084187a16215ac22a88ef096a003411581870fe6125c31d8c06830f42c422a84810ad612d4006864b0e0615a40fe82030dfa101457385330cc2196c31d86370d4a2a4c59b899b0a1e0d740c3843110361c72299d0b108aa08ac2b588ef180e1154858856b096a1014573879b01be24c42598495a0762cd2240c4b5001a1c44389879b042e13942814455896a115426886c688ab12d485884490902084c24a91e708a912062248453096a00341f484810e2618e424e84050a6620640064481896a1204202849d09a25172240c569001a12d424083e908a616dc40cc5b50b4916de2248533802e165c1fa44818c7614bc1088481298912d6858800d0ad615b459488ed0a0e14cc598865d0d8619a460391d508a616942db84b5093916de2b690b1001a14cc598856b1652141c361821309ca14ba299c507216215b42b58b29001a16dc858856d0a0e15ac594800d0a6642c42b6850720762064596881311da15ac594800d0ad2114c24885b5298a169240cc56d165a2c04258892b01be17d42b58b29001a12743898cc309ca14f494889e6902715ac2b68b290c26204c2248b01095a12c4570892b080e12f2409c56b0ada2ca4299800c8e830db44f0462f8b16169422985308b6f1124299c4e50d8d14961b390c28a0f13ac00644d7837e1b3c1cd44bb86ee08bc1ef445995a224642588aea88ab037c10b85690e3a1164207840508aa08ac2c544598a0e149424b445591ce2394257888a87fb242c2588a5687d3184c207849c845716d400640638e1a1c2c81c40538b36167420784ba801b42c422c805300c608ac2b6800d07d2101420488ed09b2135c1f68025180e1154071879a87d315b426888ed09b2135c1f684e1180e1d0424e84551075003622c805300c60fa4115800d07fa107c2b68cb3086e2da46518513080a10242038bc111da162c276803f0d8e14bc22a81b887fb107c2b7856d086a485462e8ca3098e1ff43ea83fd0f2a16dc8af8be088b3014c03183e9045615bc2b68b1911d61164299841f09a20fb4220840b0b16) (ReplayFast.packedGroup 6 0x8f411c8ef0999308e411d88a59cbe227612f8ec68f9f33fc11d889d117a1f3c44e88e3047a33241d48367062a055c452489d99fe23dc11e85f71f9633241da83ab06ce0c540ab889c9f97137411c823b28123a1c764810304de34d412e88aa91ef33fc15d84dd047622e447b8fcb048e235481188df07561f3ea0481030f9d408e11e823904760e641cb871126e93f2e11e823904763f2c46f8c3911420ed47ffce5f050a3a1a7e5c4dd047208ec13783ab1cbd3f1e1d58fc184de3b227d5c20b07bd206e40d91fc9de708a48cd4ef186da0d0a762c23b1a1a0a1469a4b55847a08e45aa4ea791b20eac4674e95847208ec1408cf89c5b13746c483b5048e226a707c26f1155379e11c823b04ba397a6e1c23f1185363611c823b05020a3c12e8e6499ff363467f4d99847650226c6c4dd052e42ac15e4d89847a08ec1da83ab115630e444b4cff91ea33fc11e823b076a0eac46e8c39113d33fe45b80210476005c67f88f10e6a1fb426e823d047208ec61c88dd04de397c123823f11a632344644cff89ba0a5c8384cdb845e43a266cd47d2901333e447910b11511f3e11c87cf19f5235e11e837311ad332e66583a3075e2272665c8c307522262664ccc911860eac4664cc987620e8c47148bf8cc61ac226ec4dd216222da26ec8bf056e1372663cfdb050a3b8265fc7270c59235e333831689bb22fc6638cc9197e332c26e8ccf003a08e411d8017234e020c1b8837706d6235c2e68f9711c30a0477148d7847a235c54b88e107464d92667c23d003a008411c823b002e3ffc67f8083045e12ec88590e91ce2333c54b9169194e0312667c3550b9a236446783ab1f2d332e6638cc9199632fe858888b216222fc65f84ab11d5332e85880210476005c8b480c5078208fc4644cc9a16223c2663c2b5117d331673c825f1ef9137611e823b072e0e64109871309b92ef65de8cd89987096ca264cbf81d2185c26e4cb784be36da659d45b1b6132c67d582eb1e1532be2a781ee99570a0c6fd4ca7847a05241e0831499470a3c68b46e38e421b8a650c23d193f054418d48bfa16222fa62ec1bf18b908d611a914e993718441594c91a49202e40844c8d86ce52ba63fc26f0c0644b43114bb98e221c2c1db8bb9073531ee1dc930097b7198c3888bda98ef0e6c1cb85ed268131d6396911498e72bbc4ec853b15cd2d768ac8b5d22c131be33e85c898cb00e40434c619b623e540e38e2a98bb08f411d86cf073d23ee25884a311f5316e8358f7298b31cb435547bf8f7e1e2a62ac3b913c1314611f8a9698831fec9364c3f90a650ca194d22920920ca261eccdb25e930e61dc8bc498633a9c1758ef2985f0f4471b4c2987a25022612c35906be2a5a3f6c0c528111f3e1e88cfc8a3b1cd4a5742018fda1f3c251843b0402147260ac70907bd304611281eb181b08440ce4c0b8782488a5fcc15106e20c525f9cd9d17cb0a4479a4be19aaa0a447094bdf851a0a046c44bc9842a1c721a1c68106852f160d983969783097474a46af8e221c2435745bd8b7a4fea3f9c7110ddd08161d582048fe31fcc3f840f78e46035425586010b9a03da5dfc33504ad2ef6134943c8dc717dc3714bb984120f7a5dad4431a061b7467e4bad84520f1487448718e4617344384ba79b32379a394c1690a0115f6394857c9743084410581ee972f2e5c7d482851d892e5e140828f1de11bde07486f6972338a4718851b1c592e3e4c088810242411a5c5c22926412dce1b791bc83a7074c18f4b6d844a48725b4c9f506be25125b3cf6505de3e6a5b2ce3505fa3ec25b0ca830a1e25b25aec5c30d164a225aac36b22152d4650d81ff14692d263059124968b4c0452a49098962128c4844b339c9e0bac7074b2f86724dc2595c49b09992c360f39154960f164c9544125824a416a40fc16d103d2bfe38b870d0d65115e071845695f74d4c7f845698e6215a2578ca5d06ba2832574c67f0d160de256bc72b25b52b4613d8277159b17b41cd4abf88164e4c2d24aad894a2922555c0df01b2117a22bc4570f35264e97d8133010521b630593d6903f19fc281481ba17a188a40cc16726bd204e3459384901f101425e45df9f02177c6d747f7874e0b04842923d23c91f662dd92fc899b133488d45238bd6148c2304787815217bc13d45f389ee16e41f086930c621fdc00584030fb21f4c3ea882b105e1e1c2f986508fef18c42dc85af09ee1a4c26587fd0ff61cf442992e88fe70bac17c82fd1c151fc63f882e905ee3c423f8ce3705ce38523f2c6812975075629d81d489771cc425d47d1a7fa41923e4c72b078a4e2a3a0c27701c64a9a399c4eb03dd1c162ba91908e07462c16e46fd8c62044494046e1854e09520fdc22703dd046e01b811a81f30a8497287d081e703cc0fd80f88d8f26844c584a313291a7e36290c08c6f1c849fc455384ee09e400f85528c3b094c1288599261d177e1458ebc83ff0e9c0ff45b78e621d022c5c27701424f0a2b4c36d0d021aca2a9c5990b3e0b6c9d845498e2e517c1a3453385023632235cfdf08d63f2a283c5071b863f042388dcc8a0f3f546ef846b1f8d137611d949e899b416c80b4495a3da04b49b742cb85960d02248d19f03d5120612f927488ab16ec2eb43818206272a1bfc37f191a32c4217842119210dfe646837f0aea15dc662828f0b62)) (q (ReplayFast.packedGroup 6 0x234c4098b551de223b444a805f11e5330e1378cc29b0f007445b4d15803a2212685d01b033533fe02b912099f314eca494cd38162424a665c6630e4a2e6a664c72b2621330e75282e107a23aca653d1cb03d9328e11380c10ac2325e8cf81ec992711842f586f28aa308a439583c5036a40642a8911286d30da48de4c8f8abe1bd2646c0bf2661322e112821103d602e405f901a9037153c0da881a990f12ac485468389fe47b434182d8990706d42a781fb09ce4a42634c001001604d2473c6c30ddd080629b86010401237e39085f523f9177638b870d0d59176e05d81088b0717742c185da919f16fca5247998f324bda3dac3a721091df63dd87b50efa1f1c0e6828306f9230611f889ba6122a5a44cc25f1fbd222647288f30a1223b2125c23d04720da4885401d83560f4426e801d048e226426e8239113609bc444824b0206341c15d81ab076e0f0c46f85f711c5007600e823d0472442c12581ab09ba226c13783b7119d226e44482390476226c72e8265190e040c44c489b911208ec12e825b1a16040c63482911afd2226125801d09ba06ac010823b002e0edc1e888e716aa031446082471112233c44d826f015e096c6bf48c18042005c125801d11ce03140d583d1113308e411d8c69110f0a141488d6a8497007426e823d004208e411d80171866442c64188c1048e092c6e18c39018a08fc4438899015e35ac1428d7884970dec12548c1847e2302125c4dd047208ec123823f0496398c1338e5c803b06ac00e80171906020c6454c838356320c0818c8b87a208e411d8d07050a321c12e82652869321e11c823b1a16096c67c4c83847208ec6198c69050a0a446bf825b1ad531a611d8cc3047208ec626ce65050635e2623c3e70acd3116a148d1498670f440d54bef81024a0a5d8cd6f04be36aa0c4c3b503111b8e1d586e297371b0c9ff4b838b5a334a5acd00325251ee615287b88e5f1cbc8bb48e786e2329a46dc5ad188d23660b290e28407027c10142cb82d60b2a22bc60f08ad235e0068bb091ab00345ac48d1801a323a465c00d1915231e0068bee918b00345c148c3801a324a459c00d18d122960068c829147003464b48a1801a3132448c00d190d039614b84dd01c902de01780b6839f14ec0e74189816a0622446d0052001202ea1384bc8f7317a48394745885649ca2d0c3cd24110c9613494508497137413788c28357137400e82390476005c19287b903562364125872704de397c2d0888d1bce091c11f8ec50e8a020a2d0c7b911220c92125c7ed01da23640d584dd047a08e411d85a1101609bc72f8ea3048e092c16088a711ae22ec76385ad0b961d2c468480b91b21374137880b16aa08f411c8813035608ec66488a3111e22cc2868ec2901723640d584dd047208ec454826f1149168646c81ab09ba22e41378cc8835706ac3dc88a101820c94462855d047a08ec88784dd0b46165c01085a10472167415d872b11ba41e4848826f0746202c46493b9113a511c45a9429118e3a52450c23b1b021ee4192855d047a443c26e88a111b9231e192872b0f7208f411d910f09ba237c45c83a3048e232c64688d4918b137411d88e703561ee446380c11189231e463823d04760c9488788db0bf208ec1408ee4918f08f411d8325221e231c26e823b11be239e13791ac918f0aec0d548c5847615fe146857f1b0d22d6a3b88e6913b037c3cd4893847a08e40ae815f1152204c459448d887612320d5c8d9064a1fb439387b909ba007400b81ab110a0e8c4439491191a020c44482471b1a3a520d5c3250f7206ac448c55d116d06ae3dc83250fda1c9c8488bad11b2137411c823b113a06ac123826f116906ae1d181ab0e8b52445aa88c083570e8c26e826f003a08ec00b8083035632344498061194506ae26e80d306960f3c11e823906f2231c54b8891102615ac0d5822300c22314286815f0e8922763dc88d9003a005c25d88d70b6e020c44e83a31181227626e826f0746227444848d98f7208f411d8325221e157446e48a38f7222ec2db88a8914309bc61947b9a1621ee244ec4dd047208ec123806119f11fb65cd84dc8f731ee411d8021002e0a0414287ed047a08ec192910f1f951ee611e823b064a443c3dc88dc911b08ec46c47b9847608e43dc83a91cbe311419284dd046643a44468247116d223611d82391cbe227411d823d1d46008c00b88a916aa0d9c453815905d237f23dccc45047a08ec192910f09ba0aec450860319fe332c81a88d7266e0d9c44688a30696225c44d824702ba19dc3dc4cff9992225a622c23b0042005c0628d811b3230ce11d945291ef227c29d88ee91b3379c468cd0d02065022413c00d1865206e112949a8f9f1c8440d43258f9e23dc67f84dd047208ec19288d10bee3f2c6c48247104d234619287cf09ba08e411d88bd11c6091c1378e5f116b0a3c73243258f9e23dc26e823904760c9445e82471ffe13743e78cff11ee0c9445e8247047608e4a1f81031d2a510c1449428864b08f411d83990d6e30e462e832109ba180c11c87210bee0c94716882785023992192c4dd079e08f411c8c451d0e3c3c1238325116a225c413853b10de47f23e7c4dd11ee180c11e823904761f3c62e8c392046234444d88a911b214ec1da87210bee3a1c12f881a8f9f23dc67f87cf11b23a9c2fb8fca9de3) (q (ReplayFast.packedGroup 6 0x1c3c2b885750e320f9c359922f186d23b605b8219041e04a40cc857312a923ae9ab810b17ae0c2416c43e5a6ae001408888ea8227086c10c820f042a2e2205bc3e5016e0914089800287cb22ac1f383e48b4323bc62482e7182d0f961f280b70a6a1c5410c870f0ae215d438c88ed199a2e6400186ab16f623d45d5922f20de16825d5c129005202dc5cc85350e2a1c3c62e8b8d03ca168247ac571150523b61f280b7048a14d42b8813909e623d425f88ed150523d65e6800287cb02dc11c88ab07ca1b4c47a8b7917320fc40018bab176e01346328ca315ca2f36211842719112ede10c85710aea083c0cd922f197a1b5c65c4bab87ca2de405b86d30006055c6668b7b15c92e66122813891eb199c98943e58a6a1c5438788f5061e1bb41f24b7b884e10ac5b148f58a6a23d41f24b5ba63a118a515c59922bd218e29a87150e1e16863768ae4816f000c5bc80b708de10b4213843316b64cfc627446f991210c42118b7a816f02dc5cc8b790ae215cc2378ae702ee139409488ab0a6a1c6c38785710aea083c10a85770de248bc3318ae503da11fc060862d1396321428d8c6a88df02dc5bc8b99025211bc12f8219041e218c2d084170336253a431c5731459168605b8b7909ca1bc45158c530b42218c6424a2b8a3602dc5bc84e508de097c51584f70b42312a515c57514552e665e380b696f72e645b14b7987ce22aa5a3c4f70f292306460946c95cb15c42b98c7291df0bac17c8c0091db15cc2ba88ed214e23bc5db48638ae215d4431848918e22b9463648638ae215dc56d46f1986e16866218b7887cb15c42ba8b31115615c436785710aee0fe459240b78a6a1c54387800317c616b412f80b700661bb42d088630de20f9414789b88b4322ac1f385a08de322ac1f3803304be119417e82430f1e1e34415883f10c61bc42c6863113721b5c32c85fd0b96187c5438c35060230124dcc5750ae6304c8538ca88de34a1c37848638066097c17e82430f1e20ac31992950de3218c65c40b797c602dc37889b907a231224dcc00317c602dc37888ab0e361c3c2b887190aee0f441f3862d186a1aac61d86930f991bc65ba83a10a6a2eac38a870f0a6a0e8437888ab0ae215cc23f84e7051e4c7c59c4755851e335205bc0030b5a000c29a8575041e08542bb825f016e2e7401481c7025207b45a3875516e2105c63389b707f226e25a3c8ab07ce26ca3aac4311931168638785710aea1c643559483197902de001825f11560f9c1a5870f0ae215d438c80b70b422dd43558b8d245e1a4c0ca8aed08662d1a2d0c12905fa00cc121878f105604349998b7b252a2e32086c53509e502de001825f012222ac23285350ae215d410782150052071c018812905fa07b45e682430016043c08687890f22408486487552062093c00280b701a6088c2d089e69703108c5c04c7d8b96173c4df4bab8db64cb25ccd33f18ad2e266118b6302f62eea47bc17d02fe2d3a40ac2452685147e06a86010bee42ba27cc033286d122e27b848909f2122c40a851e91eb1c543879326915723d42b888ab11ee31f454448f58ae222ac47b8a890a6a08545dc88f496f32de45d58291263d2de65cc8b89050a146c5bc48f7915623da63ec5352635317661d82f9197930de638851b19392ee60ab8b8a9747040c5aac035258e021a571c019010d23de2b8823f147923d645585710ae62c4c584853b13c523be17e8cac91db23b45e582eb174523b617e82e9182d23ae0e48c3691c715d42b9851b2475237602180450225234e02f8a98917b296c3278a589177004496348ab915622ec239846d18d522ee63e8467192922ae2b98577214a22ac5cc8475192922ae2398479170922a6a1f8e5f050635c2453c36717724f041a287091f55227e6f682831ded224e1b99336911f004c00c80a50106065ca37488b806a4722442c12d23d91fb62af92a08f03078404646cf87ce2bba351c5b909ee1224969468381c6039c90343438d0605b4280424b837e1b3c980839b0f0e07d43514133951214dc549405f939a14ec5494017803a1e0445e813300be229c0d5834300be229c12588a9110a06ac26e823d004208e411d8017038602bc06283b706e222ac1378d7d1ad60c8c6bf478180be229c1e181aa8267223c02f88a7035604cc1a1c3c1112d04ce442822311261374069805f114e0f3c0d58021002e070c05780c5118a0edc3c088aa80bf017c1a5801d047a08e4099835d069e22ec1a188a88267017c00e834b111e227c1a888bb0266361a02fc8d3003a1fb402f81ab09ba1cd41e88c551c1e222a469c021002e031400e805f035608f44428897015e0f44466cdaf05d63642458c2fd1c1122be00e889f847a08e4667488b847a08ec75082eb1d791d5e112914b02963032302cefb05d2386a02fc7ed0c0a2b8c02f4605803a0b7c0d585a30b2e19c445b86eb2485017e3028d1500be12940e891431b0d074600e88ae80bf34543ab805f216206ac26e88dd113e02bc62e83bb044245ec47788f50eb206a447b877903a11d5e3ab8d14910709bca0683828eaf017c85884dd11d6227c1378221015e0a743ab917a8c0b0074458405f8356137411e823b07720f141e0805f11c6330c466405f83560f041dc90b109ba0e841e7823d0472222c475888311ba2324302826f053a1e9c3e3938f0582) (ReplayFast.packedGroup 6 0x215a22dc00321d9110e0018872882f000c84143c7800641021c0c003207d0dfe0019012858b000c43f421d80061c7210cc0030439083e112926f033906fe1e3918e822700dc262410d806a4cf2077c00303ae4d62048c49b238d01ae0018cff083100be00190db0f0e17bc054823b007a11fc8469133269a40f4555924d037e089c3ed9214801316342c4844300121002015c63d25bd00a690f8b10800700a41bf806b090618cc015802f00d60b1438d870f0ae21c642bb80030c5a1aac34983e70f9900ae048802f00520dfc035847d0056105c162871b0e1e15d42bb8c6719aa320427b8489000618b430f8b1a812300a41bf84e100520dfc035848315b100be03582c51932325464485af005e03bc642402f858a3264318802906fe120c5c2802b082e313c27b84ed176604440178573099501ae0158417058a1c3c2ba871900061aac03580911932313c64a80ef190a02de21386930b5613dc2f98b04812301ac38782c50e321aac00185710aee024430f8cd50d265114588409180d600ac38782c50e321aac38d862d0006105c2b885750aee4f6459e869318ce33543b28c811886116c98c84f7195901ae01580030e361c3c31684170aee315c65c8c890c3e1d946388c2718862fc41458b8c805700a41bf84eb00d62d8c015809116e100ae20f806b00560d2c10c870f0ae215d41078719034223ba035c02b0696086410781a100520dfc2b88575016e0604035810d09da0e044cc410d8056494c46e8002816f0b140158265005a0d2c05b802906fe32f423785b304861e4427690c902262eec6349252805700ac08685a08c672e341488cb88b4332e414789ea88df107c2378002821b04342d0864b0c6602462d980b700520dfc27684e116962d7c0198631022215cc26584f7169a000c0488693102a461a2b9c1110c6202dc014837f0ae215cc40287fb0ed6214c09a905d0caa50cc0e190d90da6311a319c02906fe086438785710aea083c38c841f09da066c355922e8b4300a41bf84eb16e10e0605b802906fe13842758cad1796044427b802d02fa04d465287630d6a163a10dcc410ec104361c08571021a15d410c820f033651b41348002821b01ac38787190d562f1c0be810c842b00b48c3419989064142035c433000500ae10d82190e1e15c42ba820f042a1c642d08129033201ac20f802a80d7083c10c85a1169e086c10a806b11ee308a035c02d016e01ac3a6876701de4adc61040ef805213841bf406b805a00a41bf821b0432083c10a858f17a2011403580ed1846307c0778b7d09064c5c27084f7184116861c08ba4827300b412e9250821b02dc0018139021a1eba089c1810225043639d858e816f04341e880b6821b0b1408687551891043617c810c8b1f00b4021825d00dd043617e8381175102de08682c5185a02dc17c8c18816f0434615810d016e0a145f540b7821a0b1461682fd174a02dc5ff82df04321c641c291ef18be0d1c2cf884c8a8b007c13e42c5805213ac1bf40b785ce0ba415f810d016e0b1499d43e58022477a162c02906fe13bc08683d105d630b205bc5a1016e2ea2086c10d058a0e0601484ed06fd043609c802906fe043427582c585e20bcc5e5410d86961c6410c8245068e02dc17082df05e60bbc60b8c4923de0e145fe828519a902de01484ef06fd00a608684f1016e000c99488ed005205dc00188ab0ae215d41f3922f08de2bb2086c02902ee000c05b88ab16ea0e040bf83e5021a4ccc65e811307ce30241f882f5021e18cc2a288530f5a0b141918cc10b1d0f9605b802916ea0e040bf8719043204e412283470006098404888ab0ae616b45e1878b0e7a0f9c272846f0de217641ab8aa0870322ac1f3802902ee02dc10d82190e1e15c42ba820f042a1c64015c6b3070100a605b88ab0436086438785710aea083c10a8719005600a409483e70d6606741c0d22f184500a65e38028805700a45e380b70e3208640148139048a0d1c001825f0b5a2f0c17892710f22042c8648bd317ae0f9431e88ea805302dc4558535041e08541f3802b082e00a43568c1b10c602dc45583e70e361c3c2b88577183e18b41c046ad80522dd445583e70056105c00185ad04ce0bc446d927524e21e443c78111219220ac00281c30e2a1a5432c86d7137100a645583e70056105c38c80b70e1e1ab400185710aea4ca40148a9702a248bc237898680531c6405b870f0d5a139c094802900064ca447182f305de1c545ce81e51891238e05b88ab04360864107821518362df46108c2308fe238c60e402b8e3202dc38786ad0056000c5a78b7105e61a5454b88f502a243da47ac0b70e1e15c42ba871911df1acc9178b628e2b22ac1f380030a6a1c543878c6719321bb42118ae490c707b460f80030846218a015c02b00062dd427888ed00ba02dc10c8571041e068499489a291db02dc38787190d6500ae05b870f0e322de4359812911da23bc999820f0432017405b81990056000c10d85710aea08549178c091846043c1718135219221642728cbd0c664afa477c20f0432017405b819911561c3c2b885750e320f9c359922f193923b6107821900ba02dc094819900061c3c38c84bf021a04e413188ed11de2de4359820f0432017405b819900061c6c38785710aea4cbc9178c57085632e43168c890c3e2612477c0b71156)))) (q (q (ReplayFast.packedGroup 6 0x18cc6685043a30a3d9a820ca550a7226ea81fd09b2905335e21b93d08e3714f44dd44938e36124a567c039159d05b60b68cd688171a1c205503984b63a72818c60d28bd40ae33194ac9d8f0a3c1428ec6a0471c9c73bc62d0e2639da034c02d00d1406602b81690839397e142828f1cbd3c5e2d68bd29a2f3c5c68b4ec1850a0a3c8258ec09d5b3ab41428f3ca02716b4a1150058e164bba6e3c4691b8d400e14282911b153cfe2d68f3e9a1b0a141478d0ca0030a147714f3f805a3cfa5e9c26317a53ffe1848bce8a67502414685329f97374c1468f98969f2d3c6d94cb7996e35c27ddc28f1b613eae3c391669aff35fc1448d9e9e7f09a48724d3ba6d63cfc7dd84311a753cfe21184251a953af675e84271709335666a94189e2f0a0469a4d279a4e10846974eeda82e3bb2772d1a51dc93c3e1f392a09de300f49a344b98986122425c4ebb9d760a0479e4eef9cca0a047434ecd850a3aca456c01d11593b1680d802506fe067275ec2911b793a9e82c84ed09093a8e2f682789d43500ca2b4e95808a010c73e4e639b8239761328c3c9c5b17b410e4b4d969a3e8a707d47b282538261468dac9c070a3c1488d9e9bcf36946efc2911ec532f61c78cbc851709dc61a858a850f0a2c14982871d750a2e79e828b1d592576507895d06ba29826e1c25304a2164494f4dc1a89a0a441428d7e9b3341fc7b94d9199fa0a3ca214d8d82d21a326c4c70f0be60c726c1c2f105e6391a675c17f030233aa6bec38b068935ae1c5911698bb085c106819c98af317462b4d15814a4d7267fc38505ae167c5f34cf5803e09da66ec5f10b49335e26a850099ab00ec0cf445f870a07d422f85f099a3036490d4125824a4192661c711198530ae615858a999f53043554ccd81724282652c5ed1949330e2f8838a997b086408e8b7a997300d456a876a995b321435a4ca98e2a0332653c607188530d600c8c34994b0e3413c4ca3889a1e6a633cab91546319c5414c9d9bba1a546f04c998e62213235ec6770d793256001841a9913233c1284c858e220e241a24c818e6e431a61dcc3b1c4531e696193aa98e3116c12b4c6d866a0872635c37f0aed0d0e0fa83428e0b1c1434385a48817102c2e4406fa68a01ba633c1ff15d90b4e169839f0d9a169261bc599186d306e60d8cf502fe351a57dd23315f5317686a8cd702fe338a62bd0d519b9314e6d386931b5526a62fd89a8989f1d9420c438b8d121a142d24271852e1374138838b20360862625d29711f931260dc853096ff00f45bf4c478b3e0b72621c187270517ae2f5821c988313ac3584c3b85d23c0a61bc59f0d191aa635386a9043930d600f81748d7b180435e4c2d8be64052615c38b043130866108c2b1f5e1a5c7d04c2b8d2a1a647d24c27844a07aa611d37b1b49308679f8f3b0d263ce260fc09d18ee09da60ec09b01892efe2e28bbe983706040bd8e4c9833344c0bd8e02982f133c88d47258e4a1bba609c6951ddd302612b919f203a0862602d19f03f51796109820d03dd078e0f181dd043100263e987df00121e1225cc5e509713006178927097ff3cfc17e8e1697fb198418f4b8997123e6a5f8d01b0e752fae0cb818f0e292f8e0cb818f04312f5e17e8dba97a7010c2dd904297a31c540644bcda33e08625e5c10501fa08625e3c04926ed2eee2d685b11bd12ede84b86ec9767406c8364b6196c22a5a231c2b908c52eae08e81748dbb1b7436d8fe2975316cc0199304974b407c2804b9d8c62499a565cacb0a212d2e5a58a969733029c05186ac971b422c2314b8985fa38aa5c2cdcd16fb0a447ea4b7b8be60b625bcc4a713c92dd65418a8f094e2a525b8cb711b820a0c7664b71850a0a446c14b6d851e3f521cac39504f91b3e3678b25095224da13fc39504fd2d8e36181c096bf22048a090a696972d2c5414b4f851e2d361468dde969714245484b33a492009426f80bb037211440554b2f847e520a579cb3305fa0ba479446058c0a0bc41708e0c95cb11442964ad99c7e0ba478b4aab847e2a0a550c1bb036e00924f5c90b09522922326c5890c9a1752476c03b0316064438a88ed018e075c2b849b9814e11824ccc57b0af2082c92c4985a492042247bc16704310a6e301829a829b04f40a680e481bb08b406e821891eb12f4a4b48a794ae28bc253890b097a2922164c2c9076e229a2e9c4d10ba5152e268854b249923be138930091db005c38a803b028e031a475c1690339238e07282b291bb0a843c348cf80aa014410c48ab8426428c806860f0939223e025807711170124262487f820e086243ec38f043121ce01b874c90c71c8c1aa85cd23ca412434e4857814a0862426c6812701205611481b3077207aa0d6c1ad15a617ec579445f88be11742f5852e900b0eec54047db8e2e170c44e84188007000c67f4783800647223b5c00311151d9600188ce8ec7000c44747558006329a321c0030c851d3600193588e77000c5b6471d80062cba2c5c0030b151c0e00187028203000c080471b8006531a38cc00318f11c5600193c88c7f000c31f470f80065312378c00322551ad600194d08d5b000c82f465580063342319c003217117ce001918a8b43000c90e458d8006422208fc003023d15de00191ca8aeb000c8cc4573800646322b8c0030f050ac600182b0898b000c43e446f8006) (ReplayFast.packedGroup 6 0x87c61083bb14420b040d3877d249d252e8c7895b06a2252a8c7c35d231d4a961f38a3ca4fb295c45e8a5b0bee3e0272ecaff0ea6397450592a51cba49f2952d2a50d6239744c38663254e3dca952ce5d254a282a63ac2bb002e31d2952d0891cba1ac4331927d25494a9e1f38094a54b39744ab86b11cba296c52b85f71a4a05f42788e22a53f0b841798f28a53317dc7b95295813a49b615293c4a3370f9ca234e5d8e62466c4c390d10ad21acc33e8cfb252a31c4129801905422dfc72e526792da497e1a98a7aa4af13a482d519b930e466c11f896d0d6208fc3318a95153217dc94a891500c234928cdd2ff0d022d868df8cfa926314ec498497189c64a5a1a6d25724ce0d341ac8970930f497c4c38b611a8a49b24c3c98724be2d84a204987a4be4a644b5d19b184a261c1ad896aa533497c5b09085145d4a5e82d901709fe14042e2935ea4bf497c5558a2ea4bf497ca20925f252e10cc2178f60a52f348c2168d1e9d9b3b347b1525fa526351492f8aab2525497e94992970e6215a4359867f24bd4a5e2b492589a8b09941338d44a52b33ec86887310ad20ad483f5293a4fa282a940c5f70c4949f64ab834f0ad2285a939c23f12d9466e8cd8a32a4db282c934c95706ba2962933c94f069e284292fc96d0a160d4c53c525986b20d344ba525794ee25ac1a98a04a4a31cd44f04f759e720be47ba524182420b6a6cfc73113c1297e6cf82911e79025604a8a5ea47b08cc39883de96bf2d7c3c3930092f330941ad897896c350ac11f8b60a47712c448a41cfa172073a91ccc07092d3c8e79182e91c9148a686d849aa43f502c7d64f1b85d23c6a5a7d18302562de25a6cb4d05222d3a90ec25f1ae1486e146828f1bd1480e7d192031f41482672682e91e4d3c1e78382e91c55480e30f8f929133226474851f585f24fc28f3c4b127e543de87b8c4a89f313e473f51e3967e24dc2558b24a3bf097c74f51dd9bba0a447f851d79ba20a447ef4fcb89462a3a7ddcfcb05223eea8eac5b31ff536060ab84908a6736042994af595fa2bd42868988a3a7097c7d351cf865e0e1c10c51cba5c6126a14ac0b50529223e108888e85a706dc16951c9819a133ca2351c583c2076c10c4b2b965604b2893c12123e9330e38b8cc2940316448934967952e259c54b8a0106ae25228d6c2db0c321c628d2c1210049102e2059096a34318242e44b5194222d4451941cf9416255c52b8a5b13762954390821f039d259e1af8966a33728141ae894e9e0338841748f00a3334f54090c121023a0862542ca97233228142e68a84a3331744a5051918bd611824bcc34d12f1463e612834f14312c0e4c68b030a1a2c528c6c6190e1d17ae2f385eaa317179c3098c42a3074f8c4d04185825606128c0ca37147e12ac483517b952a534c48a45dd830e17728bcc6150a9145de35a8c70a2eb126c8964dc58bda17a4354496786aa259a0e7c12b039d18ae23b84691b89124e3158492a29f453c3c344ad989612c49ec44a1895a128452551719f2a373c0e28e409bb7376c0e28e48a2df0e3c95a82dc8d131a248af516da0ea1be28a7d215207945064908af909562c3a89cc7110e121aaa71fce3f1b9a07147c946498e2e1c4c3248c0696f327645bc89ec98fb31f44f985d1137944b652b8c87149144ae603849ca18b431422d491f91f2248c286891e957f2afc8f64e11a2560bdc1738e10a2573c341748e32911f082c0f5464d8b561932431c019111d19e633c8862842b09a410a410181320402248c1ab09213cfe2158f3e91bf14dc46f4c8b8356322a2e9c6cb0ba52f6631e8bd895cb06f45725125895644e26a4c6451a91225644a93f68203006408048518e462142578cc2515e11dce3458772a2430894a5150098356402288ad3a52471444e0d591a089f316ec27c50f7894a487c4ca850d163143ce17b82f91c4941d6009907499bb0aec00b8cdc8ec702843b150ed814202943564d839b06497a571c01315c543ae5cd854d09d214aa6becd7d04720d02872c59900320952479d3a522dd225647993df1129081ea3686f90a061034103413d827a06720ffca1714b6282c52c81ff14410b3e1678396a1c7435c86cce2f05d23c2286ac71f0c9e1a72633cc6715dd42e65058a5b076626ea4f3c9410a16279a85ad01f0a0533768868cdc91cf239c0e047058e0a087206ec819045a233c06e8254a15f39fc12e8d2aa15318342e0445d814e1172851c8cf04a92e365c685a4a14302e405f80248c5f075c8a94153880e18ba0a0c14102a600925e0d44b04d22f0284ad48b0ddd3e16436862c9a5f34bc7d084311f25347668e826704ca34ca68ecf3b04d23472736ce6d04ce096c7424d27885a10847c44429836e491a212c4291a4e10bc2128f84885334ac7c984291f05424e8029160a12323dc0fc910aa1131cb457f862ca10b3dc41348d20a10704b421b4d0184ca096c6805077a79641da83fc45b04a541de8b2910ca0e7036406d9206882f16642cf868d082d41c63b28c94910b22144094ca78e5a18b43048ca69cdb39b412f8f3aa0db06ac0f881f3006e467a835c211015640721a4c0b9017e0d2282fc4cf19a935261c9812105b90d2680e8025043204841a44bdf97be352282ec25f28c126e60dc89b8a097055c248504994aa14ec52d4cd18182089ca0191530212)) (q (ReplayFast.packedGroup 6 0x313e388867b19b9306e11d803b013a406c2624c13942e0d4452c4b8587b2329410e4a11946628441a88a0496c3083486f47b18f6201ac865822f210e1cc4868865519f5240690a89ca8f631ec4035909d033e315c0a8823f169509ce13982b28f6301ac8438b608f2f185c37b80e92939160e30f858280d71ec40354415a42a44b21fbc69528710c5e05a80b3120106266098eea81f7015c80f8baa80d70c5c0c4806b22ce2d3407d82b504660edca01858a862f06240358b4d01f6459c62b83f7057a0edc86d9175170901ae0c48c5701f61e5c0358659082a0ad40968437145d01ae07d818907ee315c3cb80ed05be0ad499b806b076e49e420a8a2f07ce025418b4415882a0a14a0f44159a263bac2188ede862f3fc46a390131d2d01ae3cb80fb266e0ad40c483f718ae313c08280fd10da0f7c04e82772682306c38591c70b3201ac04a94471fa901ae04e81ab007a315c1f3894f1a7201ac20a838f216a139418b47978312315c1fb80fb057a1e5c32c886d078244cc24d912d15511e5e1fb82bd052e03ec0c48c5705be338c62985b108fe126c8968d3f1d163f4c01687970485338e7f88d471d2e1ebc3cbc7970499314e0658bad0129313e62b82df1a423dc47b98c5b0f5e314c3c58e730e7a16ec8348f5c96ff3f541478f92947f185c5bf494f947e253a1fbc18901f60fdc32c8c4f22cd315e6a29084989f03ec1fb82bb0e6a0adca5787432876111a554cfd5050a3b7a436ceed051e0a1476143f7831203ec1fb8aa905be1cd4a578bc110da1cd460bc2bb182e2e12436cbc10576186c48289b3015e37746ba886d19c5305e81d89ea96ff03a41594aa987ee0aec0c480fb0e6a52bc3a18bc1291640ec6278a5f9a7228ba51fca1106ae28ca4c8c2811f250fde51f818907ee34044c84a3f857603ec39a8a3e932306248b382b70f0e141c952486d8b5a1ebc2dd92a287ef0aec1fb42c586a62aa20c4c7b101f60b14a368cfb0312398c32cc2a10c3a0b2413c90e504ed06260c482c50f6248bca368cfb05762dfc00c843710da305a162c2c513224a5c52f8e6309ce196252fc2a1092a18724c8c7b119f603ec1628189132250ac1f58a5e8cb3255c62b82910cb1297e15d80170e6a0adc316910d27364aba4c8cdc114be30f2162c7b10312264494b84e703121ec44c89297058a03ec2728c79863e0c6c1db928493230aec07d8cfb26de50ac1f38b7f0196026c0ab8c79063e0c6c1de935b132131e60ab84eb1715314e150861d18370b2493c492180c2248259dd0f72541297e0c08956947f0f9ca5780ca8a1728bc4ab850b14a1264694284f292e3343468b461d85421872346c21d0eca1a324add215057925064c685f713210a1e1438d7f1b591fbe24b849b0b811fb61478f368557380c7048a5e84b30f641eb8ca504b24abc155821d067e30aa3f5c12105b906260c480fb0f621fac3f689a1134617341aa8975059225ec3f7895b04ca352a3f7c3c312811fb61af818106a62cf455882c9158628fc5a085f704ce352a3f5c18901f61fac3f6895b051e0f0c68e47ed83121fac67d80fb0fda0a3c14882851a3a315c869809d05420edc13b47ed81f61fbc33687ec8fdf06243f58cfb0f6242b427383e7252e48ba3f6c1890fd633ec3d887ef0dea25c43f64941975a34741d48940947f0f0c5d6946b1a39261e030822301ed256e4d085f713491fe65a0850d16611fb69ec85f90fd91fbe1e180fa8fd73df41348d248cb3306c91b46538cb2161432941898f6251b452c895703121a5c34c8357030205fc6798a1724ae35320c4c7b114b250ac07d81890cda0f9c51e9337121602cc5d680cb0edd062652b87b114b21c8c4ab942b01f6296c2fb83e7147a48cc692864b02fa0624711815713751fa6336855f07861bd23d8c9d701f51df62fb872119f11dbe6298dae8ebf3d841348d1e81f703ec2a5d27312ad05b617c8f3681f7397407d8c2502da123e1ae8a0a82db03ec72e8c2514b103ee0b680fb0576261c1fbcf73050a0a4475a8da7013a2dfa0b6c0fb1cba05b4612946d1416252c162c2b7092905b607d89870576397446082c507ee08fc48a816d151e129459d43f781f60b1472e82bb1182261c485816d14921294952416d8576005c8d9860b080a12740b680e30ff10bfe39a8c54858b0b141478f62858b0aec68f8f3702fa386c7b1934f0522369207dc2c512da0b1454a8e5d058a2a5c07d85cd184a3dc467d8d2311364a5c0be84e71c410b1611f80fa839f03f416240fb9416397493481cf1cba03ea0c1c3e7147d04961dd927e81f703ec5058a5912ae295c39182ff0e562eb44dd83af0256087c79c83bb14420fdc0c18a510ee641940929393276e1c620c1c1a7043e04ac1d7815f2562060c3b782eb0eda0a0c9e743f79c3a282c50b867702ba4e2432591ef1df90bfe52b929914b5073e72e8a0b24d23974505946d130e073ca33849523da0fdca369065057e0ad452c895714ae2924300872312164ce4896848f01aa1fac3f787e90f621d7c422902701ea52f4314817d05261a4c17f41cf8efa3974505898712ae295c0e78bad137604ac1f38a3d0bf202d47118c791b59073e52b8a590e46255c3258a0b28da296c0ff83b10bee3cf469283b902fa073c4dd81890a9628f23bece5d141629644ab8a1724fa2eb44dd83af0256) (q (ReplayFast.packedGroup 6 0xd2c57d49ef9a4627ba8bac409219545c68cf81f0a28302bc4e64bfb80262fea879c1550286009282ecadf2755072e0e591709967516482e4391872208725ffd1cb147d280e4d783a9140515fe2bf8cb2855f0abc9c842ed85da43cc5ff4fe180fe2d9e03c802482db05b41798b66966f27bc29c8b369ef74fb47a893ee82db05b45b34f518d2e1a647f042ed85e20bbc1798e3685cb2a5c17282ec99bb33747a84f6f9ef63dbc3498f76a1ef1c1c0d050eb82420b5259cd3cd16712bf68758d2e91f712ac57e48f991f623e2875c42d085e34ca873c1b1015543963cd84990c26106a851d0a3150541160268c649a9b3e4c7cb86931f3531867ee86931fb11fbe80b87ee9637126c0968d4c925b07e40f64925924a1434494c9290962129459349299272128c4944925924a12c42528b1a924b24b425189249487290c2708998948713fc280870b208928ee01980311ab9072e0e58c6094731a0c24e4a13802a4db23fbca43147628e45098a1d0fee281a86fc22920d9432e41d849ca18b133c29150a3952a12cc48a4ca3804a20ec65150958b7e4a22842c83b03fa1262839c017258a07f2692c1df1a492ce6589853916713c1e16a86450739072e0e481cb1ab9383678382f705ce3832691cd231681353624c849701ce50ea493c92722813426109820d03d50e4e197833107262f2410c4abb9a1235321d6c3ad15764f9c4ef4abb87660e9455d4d4d85f2353412e8e9c9a130be4134825f1a1133a612f8ce8926723f44ca84ab1341249e8f38927094624ca835d1e30c9e485a36dc3fd147912d636d84b49077038c41d505fa4ca194a81fd403045a0424839819aa02b1a4c329501382421c0a7b8c6030c0227ea7a6cf4d19f93ad675a85029dd73bac9ed4f5d8c8a46721c9c219072649020e2c1c51bc5102e389840a9eb3431412a4f4d85ce0be468d82691e653c261348d2a9ddb1c2c75a46258b9a1892099c13315313b0e80a82d902c6066a658cec3196135261298c891a92116a73ecf8904be39f2775c2f927b93b0e17c82e71e5d3aee75d82f905ce3ca275dcfa505d63c224f2c9ed120612ac4f24eb58e221c5c3824eb3a42a405c51f46f7947e405c37b4e979d2e2a225c4d1f517113ab69c18b7b0fe13a5e91d8a949ce7077c5e84b6384a6116c362825304a2322422d801900362d8a731c3a9076a2aea2a2c1d921f90e560528394872317b41c885450e05397639390949a27010c2dd8d129c1712bc51e44538d2e1a646f5438b88a60e2a172ce5d05ea0b947054e5d9c6e0b8c7884e2d8bf6195a70dd0970ddd215e050885690b70a14700478d90b61e32704c0c3017a406a701c71523a136be08c87189b4f0e1c1a049b5803603ac09047b187221ec218bc317136a02bc483405b82e2039c02d47998f3226726bfce2d17cd12be257890a9a8f085c8354d1f936e0ed45274a0f9a3e283a6a2c9bb076a296a43ecbab10f934e638885c89a4b050c0eb8003004925e61d48ac892cf0ed41d589d49297252c4bc8966955b2ab451e4d238a762cda68fc3b5135d345e75d828f1d59344e87385d69a034b149d54cf98cba19a42d24ce38e2a031a051c0a301d5252e4a5896693cf279c4ec4aad955a242a66ecf550d263d6260dc4711e992f7627591c296c313ac92147bf86ca1efc1214989931a23e647c84ab1311297e48280af136525ce1aa89728f6317b436846bd946217dc51a465588b6428a249d40f1b5501ae858806a8313048416c406382d21c14249871700c651e2035c06b22e61954035819f03121ac49cb800711b2434486584bb0e620c4c359867d0d7a0e7c66e46bd8976198c18983c90476061c13a92068cab297c15e81890d62198c035818915fe2d84865908721a21cc411786550566067c68084ba831301ac1178b6118360424035908719f240d435e909d0f622964035819f031201ac0cf803b14be1ec4a418a0b07ce338c27884ed24662f7414291c91d6533e603586bd213a1ec452c806b033e33e40c4c4f1031133e652f87b100d6067ca4183e7012a13c49194c1b8d7a01ac1178cf907b242748438a5f0f620af468990351836304c6e04c1b802e01ac0d0816516c233e43d880cb1836345c52c818998b62bec14281889a2f1b9c92d8c710565344e3d88a5914be1af4035909d0f62344c8b38dc118361a6404a8ef49a27297c15e801700d608bc689861720bd344e03587b1213a297c0658c1b0f6244b403593ed09e2067a60dc3e729051af6035823b18362d84117819f0f62297c67c90870342059408483d9045e0af435e8d01077648a235ec22f0d7a2962680c151029e09c41e446bd84760e840a8814f240e282c13880a90792340452b8a171492288452a87230d79340636190ea99f333e403590cb045e421c1ef8709073a1ec4035819f02a2282c278921299f301ac84381ab18361ec40cf82ab02a2304e6098a0a99c70d4450b4c1b96c2067c60d809d045a335266ec6630791313e117873507bd305e39a903a94bf4224035822f0342059439a909d14be1ec47c28437207e305c5174a5f80d6067c5b082bb1836297c8b992ff0cfa1ac415d91d1013e19946274a5f80d6067c0a58a5e98a705a48f694c904ad297e15d806b0e861ec4117909d0e6a3e1421b903f14bd30c61418c30891b27f451e8a49091a29524f5c9eb145d) (ReplayFast.packedGroup 6 0x17ec14a42c1848650548ea421ba0023f7a0fdc6930ca1033e1b880ce81bb0864090862a819f0f4415d8081019e13840c78063045a05dc1b5837703f64a0c2ca821b0da645fc395867901ba1bbc3f88711219e2d2a10dc1ab01fe2d5c858856683f70f440d580cf031e08b424182b501fe08640dd90ae819f0dc403184f3010201ec0c7822d02ee0aec1bb83d103560dac92180cf03ea1fc4542805f169613549249247205a026c0fd86f511a507ee7d3828d1bc5017e2ce805f01bb2bcc5428ff31c964c9479240cf845a136442e924680c716d427884eb00c6067c5f780cf0182083a067c5b509e2018c0cf8bef09d6139406781fb01ba198418a85b5033e2fbc03d822d033a06ac80d80bb02ce058c16e83df0e124b3424240dd99b603720fdc0cf0b6a13c4031819f01022fbc9ce822d033a059c0b4807b11b213ac272817703f60c2433682b504a2086c21481031f56121210dc21b0582099c163c25b1d3107ee06782bb0b6a13c4031819f01022fbc9ce822d033a059c0b48163042201ec46c84eb09ca05dc9ea80dd0cba0f5437486e702061214638907121b6112c0fd8a851696232416341fb861e18148b38b71290610841ad8aec81bb08b40ce816302ce4f540cf939d02d20844040807b02ee0aec500867101ba422c225842903f5112e2ce821b05822d2c13393e0885305a444485db15ca406a10dd48304350c3e15d8f011876181430f8b2d0a710b0677f8f771c3e39d493a40cf8b6a13c4031819f17de08b40ce816702c613ac33386630cb64f5491e90d104221cc408186b3079219f41cf91010909018e27584f10582033c22580cf00c60b0427584f10b6a08b4941807500f603049d38c97061e479a067c377019d06ee0dd8428819f0dc406745a3a19e1ca43b08eb4819f018c2da86710d4a0b0427584e509e22d8415d85b50ce218e42d18bcf019e01d403d82b903f6178e5978b4a8bb731cc240c9ef0a122cc42f18b2883f7167463989ef11a621e4a3f9230819f16d433885a3045a458c067406389d613c40fd806288974484060925c83f707ec1e281b1219a040c889421b9c923f947f78f23022249da067c109045a497401e80bb1a15018e06782bb0cc60b04116917f0cba19b427584e509e216d40bb872b0c6a16742ed928304364f843d690cf0e524a5c38887170d0e4cac44e8481089610b445680628f5b520c59685cd0f59086e5428b4b1ca23fa479584f50222086c9ab45db857613c427582c10cc619b4067865d0c6a16741b5822d22fe495444494830bb6340c15a8dc28b3b3c8c5428fee8a730aec43c853915d6295c2e88b3c8a73482443c861f15b1033e27584e5157a16d427884e50582198c336822d22fe033c39582bb09d6197431a859d165e14e2596caeb165a142459e47ad8b9e2bb22edc4f1045a458c1f885da8a7308b446489cd15262d2c29c90cf0e5205a492a8eb515121d86343932b009e112c3ed459da1ae2a144e68a931c96071c96e91331bb9033e116917f0cc60b0427584e509e216d415d80ed0d86411c2958211042643345ab92830476167426e844908fe0a5c99580cf0e52007444488a728d118d61b5822d0cf23b0a163c1771c963f9c08893570ec21eb43fd8e530cf23c9431a82c716d60dec7e2847f21b6459a729c22d1a1602ec8ee4abda19e0f448c94679845a03fc0c445db8bb6342a160c4eb09e208b404090cd0336058c0b282310582452c6c390a0858313ac16084f10102433433c908b06e216d486c467986e20b041f384eb046227a4278808122c608b486688f70336058c5ec82bb06ee280406e8d031416474c72942c189e2020411690cd07ce13ac27286630cda411c8bf81fb0102458c11690cd11ee066c0b18bd924aa192c15d83d505823cb433c8a95139a2a042fc83a907a23ea233cce530bf208fc52b42c195122c3c51e8b11154e2c0455e82c10cf13cb6820823f23e9394e72982e91e5947d64e685391525479e2d190d986ee19c286bd0d707a243620fdc3c503f5474e52b8a3d0bea296a093c217024e20ea857c58b0a6528960f28d0087470e8c1d88a249b1f1e1c2994c45850a363a5afd0a716be22024bcc979215d09c6151827093eb418419884d692f30a3ca24496792ce25e44fa4289a88631141448cfc9a731bbc69c8e1a868747b41a14e739baa0bf46ae4cb3819600ec73941d983b20562454ccb31151474604c80eaa3970ebc1d889c09e3302bc4fa49b1875e0e8c4d84e8d894a2a3a720c0791a1512067208fd91d1a120478c4b398c1a50ea38dc71b14b527a659c89e313e214dc4f44ce3832600ec0c6814919c52afe55f946ca3933dec0b68a96a1db43b4903518f99de09a47194e83a3a63a0a0a6c20d042e05340ce51898e461c844fa475f8ebe09941338d409e17101c8954d939e16071c6c9516f9ece16b49514d9385d2364a785c2e91e15147e390851e8f7b3bb43de4f519ea24faa888d21305d941ce94690728c5702948b742d388e618aa011c02305a509ce1dc918881c303841394ad787762b5a157c5e9055d41ee11e907a91e3005c15d88f091d3005c15d88e89173005c15d88b888bf0e1c22f4207840e50aa604c2391811122e2b7848a8693089c1a446cf8d9e2d62787c22122211a8e21186a281df0824077451f8956147a649c09f1925348e787922e95f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b348ba880b0e26320a0a2c03f014a045427683d12486282c517805b04660dfc3a681ab056a0aec80490a1159a03bca23863309e23bac0b7865c814b055c18681ab06e613b401f805b2486051492480a5081a50ac188880f080a44fc38b85e727721be4912844d211a1632188c30d06e6055c02d84ed24861034a15831105761bd41f39447012a35147cc458d93760aec51e80b5012a35146dc440d814a00fc18681ab028a49242769243056a0c0c08a8233145e2d34081886d0cb2307c2c68211081a3eca052c4ed24860dcc02d946d056a0c0c1b3830d169a21b41ee8c1f27464d0461b80a48b2f1cac2cb4b4f8576295a599c1e7039d15fe02d84e320b60de4398867f09de1aaa08ac41f09da13c4921857f022a040c597411589e213b401f82bb022a050c2f181e5018202e40d586f5012a349469d45e3846630cc4c2457f80b650ac2858731297104562769243083e00fc02d811502b20c341b9942b1a5e0a3ca0f411584660dfc08a81170232051415a823307a203f429483970bc62bf42bf4b3187a20ad46c74b2f87a22d32596cdc116530f442994af3820614ca572cd53050a359a56cd05f17512b3601d805b0182056255ecc2f1c492a16045806a93bb08741988642923b247405789dc9457005400d8086941f0dc404540eb809203aa093c213024d280e110851e8f7b103c3de49df866a094a4edcadb01ae29aa156c3350559073e02d81ce93a3159437a49b1835643ca4d4c5ed04f5250680890dd0b1523a65eb8d5891cf239c9168dda91cf38bc6d981c71f3d23667d5850691a7016c15d8b4e8d933a44a118d428cbb43ac0c481b30d9219741ce48c9813a471a456cc611fa107ae06081ea8f6310343d841eb844e454c0f547b9994a1ee410e45bf8b7e506a447cfe305223752444c05702e921e6196818890bb223c2c5888f0b412066197838f04311f6e02d82bb1352016c15d89408f63407c7d947ad8be61ec410e438b8716330a3b0c8291a711ca61488e908d13051c0ce413d82c604f229cc3410d12445a294d391159a162a13fc5391479029e0538529179102960528bc90bda09fa372cc7d136627742e689da8d973704352c267085119e69148eb28cbb4d0460f859f031119469bf831e8c8308e402c80248c6b3adc1428f788bc726c450145d39f6a350c1928fde8b473b047d684311f3114a629484608b2f2b5c4734557855231b21c7c0a5071e4bcc920407b824201ea293c10907a23422156c2ad043912467db89ec88a33c247cb441b86d6442c8b0870b0c8242441ef43bd87a201aa1b4c8b511d108b673189df07562742040c29d13f101ee0c4861916f501d6517947f15d9018e8e58a0e80bf048c053852716b5016e02f814b00b6018c081819e80c708b402d805f22e602040a5807b00ea12440318757033a15842ab816302ce4a0c2c885950b2e2ecc1b483bd26f90da6116819d042e020403a82bb0b4506ee80d92070339017e20d81030836020402f81bb00b6018c0a8831f06364a0c2ca822d06d206740b183b705b906ee20d80ff2162016c116841b00ea01ec040805f2506165c76285950b26164415d80630b46139c35681bb1372317c22890cf0fb61ca2228d0e508a1168e00f86b1033a08440b48167192a0b6422890e5229e19442e942d1a21628ac6be405f8576106c040807b00ea016c031822d07d2017c276847d033a085c0b1816902ce4394168831f19420c6c38382b503f50b460b3816902c61ac4228823d05aa1c1c1c282ed16ea472202fc41b01020fa41f7805f0316139c16890cf0e16361c2d142d18836017c0c5805b00c6020435883e907de01d411680ff05a20862228c6b10bc61ac42288a8516ea3f4a228d29f1df90b4675380a7240e08ec444916680bf0fa415d841b010201ec03a805b00c608b40ce84f302c605a40b3805f19420c6c94282d103a62cca02fc16702d21ac40fa8635003a406c02f84510909017e0b381f502d21ac40bb865d1696017a32ec6b10ca32bcc3d690548c6b520c5798a0a858f0b1c73a45d3950a10a22d5d30326561a1c867441b80b601aa1eac429187a10ac5b841fb870a311c372405b83f6040c0fd807b00b601d4116814b07a212420fdc05b029608b40cd83d1191503762d581fa819f0f54544405b819e06541e881ab029e016c1f3903f031a08b4654405b80c6033c27683d1032a06ac81f86f5029e04fc92491b502a20634116805b0c6a32a406e836b06ee0ad41ee8ec30836352435285db1a06520a06ec22d06d60ad406e886c80b7033c0ca83d1035640fc899806309da1bd40a7813f249246d40a884e7031a08b415d87151952481c1f7865106ee0f7454b8b4b252e016c75a8b750ba6234c630465190da02445ba8b7e8c6b033c0ca83d1035640fc03184ed0dea053c8da84e7031a08b415d8eeb1d7632c438a8ca9240e0fbc1bb83dd165e4a5c02d8eb51e9a2de42e9904884fb493486d827d0d9614aa2cecc31174d14e6a328a2e8837482c8fc43d59f962a52067c3d100c608b406790cd22c623dc0cd816307aa06ac01e8d0b013a0dc421287f1083610dc8e090170512282a212cf071d85106e11681ab007a342c04e80bb033605948b190cd11ee49541fa85910b2a206420d81890fe20e5c1448a0514061092225c5330c3a3642214d0031de90f560678ea0861f) (ReplayFast.packedGroup 6 0x94450c8a9f0bee0ed41db8fad04c23a1a4b3c2c921622b0a3efc7410fbd0b2e00f82cb02d62bdc88a870b1eb11f7e0128ca3089a351c2a447d9958e0b2455a47458e8a0d2c3ec8c2506a6259c4e783c121861f7a4b3c74506961f64612801d05921d244ea485195920b2455b47df95620b2456147d9944626fc1dc8767a18629623a2c2b506960aec3a28a5d13fe26fc5d68a610e42081429a924314b11d1603b807d0696309499b801d056a040c08387450ecd081630185f704091d9e1bd805b057627cc4e3896716d2462435d85f70ea3099c63f474980fa01dc08181070e8b467c60546218d761c8c930884510de188c34a86de8a2f169430a80e0888b30d442b443b8e221c2c22d89de88571c2c1988b7a882b10ec892909910a10fde62782bc8653434457f917680ab0a8407c805100aa0f5c6154325842e32cc5e8803522c506f682c84f282c33bb427f408f857a42c420a406d864a3b5c75881611bfe0bc4019806d1cc2016c2d6826711b61e443c590c90e7a0ca4687808f037a3b6a194c04d00722b3c0438ecb083e16e48178ed2837b13947698cb51da1023e46d808f0f1d058675881611d623b5c01f806d1cc208e402d8b77009a041c07f837f010e009487380ab037a13b47698bfb1daa46d434c83e713ae18ba0b0cd0f02c23b4a036c3291a1e3b3c76b825d005a010c02d80ed0b7616b4218942300da0b7c3a48751204220e496c85d906421a3c1a883791d610ca6122805b1dae097c7678acf02063b2c6c28423006210ac76d832907a23ac417983f688573b5c767805b159e3b2c21193d3020e0aec275857b288e10061f38a2e8653398476b8ebf05f23b3c194842d1da50ca60818d8500623b5ca1c86931da50c961e88ebf051e3b620b0c4f11db61a5c2738ed10c6213b476a81811d9e10bc28b880d10aa4a6c76c4139869601aa047ced30ece05ec17a8c6924a610bc767400597e600140bb81391c2a3ccc0b08d1b011e1112002cf1f1e660014735825f0b76058468d84310b1e1d4441c90691e6904e678f8f33000a39ac0b08d1b0862010c2d6812925563c142158431008616b495585bb04be1ebc09c82150f121e2c0be90210e7a48042eb924f0cee188498a41619e663c7c0b0842d1e51058679a8325006236740198e150002009c0b08017000a39ac79985bb04be16b478f861f0bae20bc3e9902120660a5c19480851e26130c2008f15090e027c23f820301d622ac0ef8c6a810b013c21a808486530c947998f1f06523c140188d9d006638540b088ed1e521ac423f84830d323c541188b9515da10d47894329806236740198e1502c2044e0ca811310c6022a192c161000a39ac79985bb04be16b478f8be51b3a3cd430f85d710721e4c7b3828f16fe0c920b0cba71e663c7c3ef8f1308460014735804701da16ec12f85ad1a361f64016806d28462f4c3a287490ea21884810883924024b5c0b0835106512e9e0818bf28fbf016c78f8f330fbe10c45678d1a8fbf016c7948acf0fb3016c07680051cd63ccc2dd825f0b5a346c016804300da508c3a4875105be408441c92010bb21f64190868f06f23c12222cf11051e3cd2215c3d10fe10c9601a82df1e0a401c46d8ad51c2a4d3c5f682d181321ab20e7c04d16a505261ed8218800b001415087de800b2fcc0a48b771a363ccc1688005039e1ebc3c5873d0f221d3c3c487d304d200b42d68f1f257a2f5a0e7c2df0fe205e60e7905c800b0b4411c8005200e1fc40ef81d71912233c199871521e500160e182d11e2200140eb8c1f088900160a48b771a363ccc3d7878b0e7a1e443a787890fa609a401682d11e2202b42d68e15063a00140bc812d13ee3c4c147842b064a4af495c92c125ad05261688f3302ee016c0a48e150fe22e9c0e180051a36498c15e836b189d001600287ae974f016c01e808d0fbf2f2479a414980b60b44788814921fe11161408eaa8293111401d8f33047208940eb8149119e31dc01280990e2a23dc0c68f290d6244447828699152d111602d813b15bd023e0f28bef05be1ebc3c487910fbe1d3c89984ed09ce2e9c78a8f2f1e422fb4065851b011e11942228f3497df07940e7934e85a30f44168806a97af04b478942d1a2be2ddc93183d10b22059c1684ba784d2079407681cf1e3e0c342188f05174e01c25e4c2851d55021e043805b01112e9e0c08f2896ff0f447884b6b97d641d2002d05300090f961f28049002203bc0ef857090ff03fc43f4b5b88fe41425abc03515aa2b8c41186f0966f064c0c68e028fa34dbc09687d08fe71c2c3f94b119d5e0a147a44acd802e005400d92c9192d24b649692c905b526c63629368925b24b40f9494183e206c44d8445da14a11740f6477386d608bc0c442c79cea099c163476b80b600fc3a6462f966e2c421c9c3930311179e0fa924d23f11636081876a8aff13bc921440d86960512188c7351f09051602e806a82870f4415a823309da2504299407382ae01ca08ac28f28e901ce0a1810307a208cc039857f20d901ce0a182b5046615c4025804f036601cc08a4143807e0f440d581430466324401f83d10356050c9248233203e18bc10c411580b61dcc1bc40a5807e0ad41e880a50426036406d80fd20f62b4429940a5814a00fc08a84ed07a2490c51781ab0466016c1bf874d028a402485080b91a4a)) (q (ReplayFast.packedGroup 6 0x61a0ecc22502962dcc1bb86b121a2067410b81d9033e2054143c05b002e00d4704934c83b306cca5481d884b3296c29b8a3c8457125c157849883b346641cf4143842230aa08bc11703b102a618c82e480fb4ee46c4407784be024a007c0a9001e040c15a88d880e7040c08380ff02861daa007c00f056a01dc115836704a2096402d80ff020e040c00783d1056a01f403b822b06ce0a2c0398acf0f0e4f4c054846521620f7415d8fbb05860a1a039c07310b90b0e27581ab07d611043b08566850f437c1698491016a37242338de48457016c00790b1159e08ac1b691ed118108ae02d807d00ee03fc083800f07a20ad408183dd159e0de4115828b0a6508ae33f8baf0455047e2f98392815302a4007810307a2045690d921e8153016c00790b102062b3c15a83d1020e03fc03b807d057602a408f811504b20a1c16191ed04a23eec049825f2335024e0498291051e35c2161c05b2162040c1e88d2316990a2e0d5828b088a2a8443e8ad0850f0f440d583dd06e60db49c191390d560e4c574828b15420e6a08ac05b159e04549e94259801e060e0818b28823f02a402d800f2162040c56783d103560f7415a807700fa0aec2cf8595199e04549e986190c7e0584691811f04f22f7a08fc1ab154215ca08ac00f02062cc2054c05b001e040c56783dd056a0f4415d80a90b3e18f48c6863925aa4f4c86d85328153016c00783d1035603fc2da8acf225642c408183e705763eec299944704be08fc06786590126045458740939d0e0a346bc400f85960a1c12c805b0206041c07f807700fa107c56781831e063d241f08e79008e3d8c6d68f7d1b820aac66285ad006202a47ab809309861f743a38793001e16f41618242815308ec05485ef0f0e453c01291ff242a11f408f846283070a1c12c810305760a446d58da51762187c19f81828597016c56782590206041c07f807700fa0b2c1c1829b05960a1c12c8103020e03fc03b807d01da107c247837d1b49123e07f8107070603b41488f491ec639e47ab84c309121f5c3fa84b6870708f405491a486fb08f46d58da11b5a35bc30f8121097200940548da286af0bb454b433f88ee11cc5d88dab1b52187c27586b10ede2972165c2590206370214dce0f05950a1e083807705360a1c150865925ce215c30e83df22be0ce419f87090b324b542a942878536040c12c828685973d8c60d8da48537096408182b507b2457c22d8ca51b8109865598aaf14d20c3c54e425984c20d2c12c807d00ee264c4eb85690536497c1a5825900ee016c4eb807d132625b414dc05b04b215a403b807d04c2264c92c42618696096403e80771326016c4eb929284b3016c08182b50696041c07f807700fa0aec13082cb266e2eb4874894b0e9a0e841dd8321115e09644a38959129224f44a681a704de0d5c3d3829b053a09144a991270e821f7c4a880b505e2354a1abc7c705c20df212cc2b500b60aec628835b12be25bc4b486030e461734137825b0536427c42286230522362c12c8d768597098402d82b506960aec24782cb134e25944d5830f12fe0d5c4a583b72186268a1abc05b0576269c15a896513560c3c4bf82c918a10c3e39085f707561aec3a842cb80b6098416591c113490b2e02d834b06ae430c247835504c225d41ab848f05960ed41d5830f00b6041c1a583df0e12430c1ad801d01fe01dc03e838315420e74164839b0e3a226ca3e438380b600741308103056a041c03b807d0c42412c49f42cb86ae123c00e8261056a0d2c08380ff00ee01f41c186210e920b2a1c1c3df0e122a841ce839b0e3a39b21abc48f06b6016c1308357076e47044b643578742123c13082b50c420f04165430f856a0d2c24a42cb86aa016c00e8103056a0d2c08380ff00ee01f415d835712c6250c4be897704de0e0c44182cb0f96265c3d187df061e26321abc05b0b9a0d5c8e0897a86af234402d82b506ae47044b0462186b6016c15d895f12de25a42e688d106ad123e130805b2382255a1abc5f70e46180c1d586bb0c421a4463f426184c20d7c1ab8675091e1d9c1db91c114411d9e1a590c314420d2c86182c9142d19d6130835d06be0d2c33a8767266e2eb44d747678cea09841ae835f056a0aec3b886bb0e3e0eac3b38af113ee17dc301914718fe00343ec47678e3e0d7c3d488970ecd1f6634886208f53040c083807700fa0f046c047718696016c4ae89c10782430c52d4767856a0d2c081810700ee01f415d87672486430c29a83c1137a08144d647679376295c4fe83c122e214d4102467587520aec130834b091e4cdc8e082b50cea12543a2c35706be285a33ac35f14b60d7c52b835f0bee27f452886030ada19d4310448fa38209841af848e84c31d9c1308745043e0ad41a582bb266e1ea452e8a610ee2450c52c47a986964cdc3d491c116811ea615d807d00ee03fc083810306960ad43a28261266e00741a987a906a6007410f834b0ee21f648a18ab08fb31dc41bd82cb0fb11dc62fb8721038621441028771016a29ba428c535248647ea3ecc37b0fbe1f64441914314e11f668a18b228f530dec53a8b43156a0ea41c1826f05961f2c3d187a9061e0a7458a87df164d098615d826115e229741a987d884c309843b3cc2523822962130c34b04c20d4c51183b70ecd09861a593370e8a0ad403b885112ce) (ReplayFast.packedGroup 6 0x2d3c25386208c4742c452446219d823b92251c4a30bf23b9230cc85b1c891846228918f11a62a0a2f9cbdb0cc61c922e1d147144116be9578b848ae72fa42fb8721220d146680e8bca859b166c1668256899700e425b40dd8d2603742c485d488e316e421385d8887b425c37943e589064d6a1f1c32d17b109266e884731bc616bc6e884731bc6170c1248d6500da119428b851925c610a2124cdd108e613b46f1406d80da0f8c2f084710b620f942b985fb085213b427084eb1bba35946eb8deb0066145c0888631019a132c17e843d0cae2ea46df8853087e1ce43c282491aed170e2758dea8b5f13846eb458f861226022b9c06d08d20f9401e8465051e40047cb8555813a3d0a265c4f705fa16c4088863109961fec2fd8c3e87cb01b4234846d1fb1002e938800b00d10e4e40f905b05b101b60368fc2849f47dc947815707c901b61c9806d049d145e17e85af0c62415c3fd88531c59093e01e846908e63f242328285051e4d6c9a68ebe819b1e3c415879100660bf43188803205101b6081846908e63f242768e3b1f8a01b469e817d08ca1f6a036c46908e63f24232824f0576016c036889d09da38ec2aa8fc500e64b3c363406d89d600f441481e9019a0274142806c849f11a42398fc909d61194127935b1051093e01e8465197e145c2ae824e8a2f00f423280c7099e15544934393872611dc6e3439387263742010c0210a2d050e10981428a8f0dc43b9441b845e106a077c21301dd140e4d4916a88571c5c215408580720212280c0510dc10b3e1dd869e836f06dc16740e18c22038222fc2df1d59108e366845e883300d48424359807634921a9c22719990c3e0768e0a85a706ac70d426190ae09ea102c14b176506165a88a0482e3016c15a936281533084054411797d21e9414e4089a3722232040c721040901ce00780730072016c04080730112016c5678504811301cc3458687011243bc007932b0e2e0aec01c805b01da08cca2a936128e2021c57488a7056a040c1e88571022e05c42738ba482e30c7431588a8822f00e42728ba48113003c039868726560aec33f87cd0e2e016c8c180ed01120d7c4534089801e01cc385803900b608cc1ef82b5020603fc9b09471203e30ac6e0408182e2022203dc5030a02170c20c407380e60d2c00793030576016c8c180ed00f62dd41ac835d114e2bfc3e6407b856a003c15d805b23060204039834b260603b403d87cd0e8a0d7c45380390e2e517c870407b86964cdc15a805b0576460c91e83b7022e01ec1a98260822f199c64c4081801e016c15d918300e60d2c040835906be2dd43e682b5112648f457783b715d62ae41878a6a8103003c517407ba862295a039c1030576003c0398b7500b601ec6cc89d7245d01ee15d800f00e62dd402d837307a248bc5a640738576003c446807b018201cc094808107a24e9a040c07b0576003c44680c100e604a440a805b26c20ad413b8dc080e7016c007807b26c20aec44682b5018201cc04088151aae09dc655408180b6003ca38936128aa030416f8233006e15dc08b923d05a648bc7ba407385be01cc03d82bb001e22341e893a880f70b7c119800f2606016c15d8b7911a6040c07f88730a8e01ec11f850a80f703fc08182b5001e016c15d918300ba06143b6909f00f60f4470c8d570102108c7104081847e0a0c0408a2880f71cc416f8233057648f41b6807b21c5151e9178b2f1c3912e61128c9688c714d424289e8882700b40198cf0881f126c3098497081e104c44e83110579110e2b085e484c72a5c1aa8a7a80ab0c6c0e992848013098c02a8cf70072396472d8e470c3e110c0438e3d1c8e00240278bc7170238e2221ce59097235a41318e5b08fe2d6c2c98e4f211a187c004842d15a611cc72a854715d5098e02a846319ed015672d80550885093e06484cf124d015672c824f00aa396a004c00904c6396a004c2bb1cb215cc0268df704be00222b9c46307c100260048e468aa7027c00b803520e60df480d81e284c7098c0354055850a0a3c70380551c6d12de026808687c300e404340099cb216b425b846517ea38e41f085b9084612e46b4847f1cb638f42f092bb0912002441744b98522396a25bce5b08c60a445aa8d6888c7393c72c84631c4a1ac4254c267092b1a64247d0b114b1118e72384350072003c72c848f011e097c1ed8df708c643ea247c34b0072003c15b8abd091e37dc02684a90105123e247882f0fa610d471c8e47083e130c71e87870502381a247ce59086a391c01c800f091e099c12f8e251bee013404181970952118e15e8463242a1252254c2b706d6498a24ad0b106e245ea247ce59086a38e4723841f001e16b495c84678c36023a231c2df057a0a9c15483d107ba111608f87f088870a446b44263851e30ba127ce47086237dc13185bb0086396c834882f106e20e4810874f0f26093c2c787af069e0a3c55e444185c200121c9c4711f850e0e2dd916e86fb4fa494780490096078a19fc91509522a3a18cc735056e3d62172c16f06810b4e277822721ba003c9b082b5059709dc29942c3844a06740cf828718210a2e112805b002e309c9138fe12199061e1bb8186835f089402d801703de07cc866809b035e00d45b34187844a2dcc02d8017033a067c57f86b121a201fc80d82bd0e621acc221867d01c2))) (q (q (ReplayFast.packedGroup 6 0x2fd41a580e3124e401497f916100520d6c1aa925107822a24746890e81c7038c84082bc8ee704e45fa808b25063194112914d0b2601242b8900d0d2212643184139869604e415a80ff001e040c1138773010e012c2d0858b0d951dce02d800f26c200dc40a82770d951dc65468a8b0bf62a6a3b6d48b100104ee112805b02762b323b5c6991b811d9e0d983b903dd1d8634a918517051d4600880191c810a2e0a581ae8363309c0d8828a8d1300d40ee86f081c7089402d8017042e012407186888e9b14d49214749806a33523a3c1a91e1d1d1602790ca8283089c0a08c8d234a0c7239cc8cf18e117261de923c887b464c2e4843c8e3b0a4457242c19ece0b02372ce4d05223582175c2eb00120ba400242eb85d622c2370c3af025600ba366cc2323ae223c34a8dde8d6b1a44738469f8cfe2ec2348c25b04ce3a3a343c25b04ce3a6a33fc25b04ce35da33ac2a928bd199e01b8cc1001e4422237c2bb002e20042378cf88caf013c5a9463f85e6002231cd1ad003e26d22a2ca2f121612cc52b437580b60af21b7c4bb06ea0dbc340863f0c72151492583c88c7308bc398816722320dbc389863916e5151611787310fca0dbc35a845b0552457c2a286548c7f08bc39881670fca44641b78387190a086422d85008c7332b46d7437582ce08bc1ba4631911a0aec5ac462b96d64fd2313d01b0c39188e42b8ec48c3b08945e645fd9b0649fc3024089807202222a0d19f0e650f1e08c803b06060f1a115d2150f0e08aa017c02f1c6510be4908a3c81bb11fc65d402f9c5618747188e350b6210bc30f829108e6356401e82851bfa00bc0468e290386178406e88371066208441f85fd0dae00242728b910a81037606e8cef231e38d41488d59050a37f404e926d0c3a00bc01e842f011a17943cd934d0862187c2d892bb08aa389c6f783e72999187630e8e35085e0a441428d591bfa00f49a6461d8c4638d206ece350c3a0374311c4830c4d037606e83e70c39037621786230c3a119471a85b11c6218ac6ac847f1c521784715861f0c62002436b85fd107a1cf4420882b01ba38ba318c61d0c56356423f8e2b007210bc71a84e51c5e2e4421682851bfa023404e827d22ae2b9a315c2911c69188e12f90451bdd187671a8623007210bc71a8291269a3562217ce2b085e003c677802d083e03b471a8e330c3e3c5c79f8def1c4e0a1430e442f9c6a10bc081862785223562217ccef057638d4717842f1c66187c8c78a308c470a146fe46218f7a439230ec43f1bf918661508ca507ae0f640a186548c23184414682911f6118466f6828f1b75045e37280af14be045c48e45e38422369a2acc6950011129e580892b094a2c62251c49d13c910061478630879f272c1f38926839320ec24c41c5838a07240e38db6838b07147d342ad93223b7a14fd079053b040c5b541ad801e020a08bc5cd1235035e1ed81a3001902260278435010d003602b83d1001a3644033c3d102063eec8588072801b08cc15a83dd07a206ac06b800d00ae016c15d8533020625c48588067230606b4772400d87ba02248a2800c81af0aec08b861d13520ab2006c057001a0d9c555400d8112015c1e881ab07ba0ad4119805b09461004108800d025a10ec931861d0a0a454c668886d245e279c5b1837315de05e41da8610801b06ac02d82bb053a0034039918319a22de410f80d713b62a8c53583cd211e05743bb40d795ba29b455283cf01ae091c0ae8777053d128e0d28401856a0f4402b823319120a740398d90853b3eec08189788113015c1e8829d080202240d6c10307a20a3c2284089853a0aec04481ac88030aec200429d80ae0ad4119805b053a004c00f93610bc6026c251429d853a015c1e882b504660aec251840188023eea251c1031796510c246c33319110a761e882b5053a14cc8a9827b0b264a0a14ec29d00ae0ad408193bf091a4b9ca21448d87a20aec7728401a162223214ec21304220f441ee82b5046616842c582bb0a663b940ee91311119015e8588056822f016c009801f26c202744c24057822e12345a7805704da0ad47b88a4913fa296c14e85f70e42427c4228627094e100208bc48d056a2d3c7b8805704da0aeca238a4913fa045c52d448d856a015c13682bb0ab215342af94470919015e594862107ba44bc02b83d102060294436897107ce128a2acc3d103560f7415a805b0dea1eac37982cf0cd2198c1bc86c11d4621b455f86208947016c15d9447147a1864251817d12b1128650e8e891f81015e2ac8057149e157452440578ab20ad44fd83cf0576292c7b8805b12a60f441a585f70e42230c02b83b10756282450f837306ce46745e28a4d142a1adc15f91e880af0aec52585f70ab20ad47b889fb014a0f440d583dd046603b47648f9904de287c40a930103662f1407e8103018202e405f8a47179607bc090832f17b2352469a8a37004a015c29a8b651d2a1284a1087ce8ab30ad44fd83cf0576292c7b8805b12a602941e889b70ab2347c52788270bee1c847648e3504de04ac50f8a0926020dcc1b38a47149a285429d86b90cee43d22acc2b513f6016c4a980a507a218ac2ac8ec91c6a09bc09586228ab30aec52582330bf229242ac8a368c630a04702462b87520ebc311ca1f14122b5c182910e8c43188c1e88b29020625c41ee912f145e) (ReplayFast.packedGroup 6 0x430c02d811b15c6481409e949522b200dca3e8545022d04f615e921513963e4c1468dcc822f38fc63e8fd2815302a40a68c4f0976016c0358fa115c6045c9028db28153053411783df0e16430c25d811b290604f45a5806b029a08bc1ef870b015208b401b81850fb21fea116c7d705d904f6117813d02a2067c3798e6d17f22ff493182a107660b720a6c39b289e016c57184bb189e0e6c11790c319b60af41169205029a0ecc32c83ad205a116c5a694830d3e0a4c34343b3845e0f7c384839d075b054439f439ba186336c1cd41858976430c66d818507372a0c57783b313b106166108aec823705a408d8504815312ec05490c315da13c461040a9845e0f7c38591170976336c02d819f0e7e2b8c1cd87fd075a061473690ef140202a23fec19f0356304401a8bb28ff7016c00393d51456067a3fac68318b91f9679b86991f2d1f8e0bf8c008fbf016c47641ad835a021a0e5c4f103951f7602d890106e91f6e5cc92068fb3421c25b91608faf08bc3798c5d23311f5603c807f15411f360c6819304c11446941806a840b2ffc1508eb2828b36647b981451a4200e43e68c5b011a4d3404e81451a4200e400b83e7040a14441478f388f9f19d422347cd828a34840818d988f971634035476982221da238ec71d15ca0a0c70247c788ee0922295d44308e6340a101c52b2522080a3dec0b9203a47123d7d1cf2481096612c8a548f57182ca4b471985aa3d7416c4389843a0e2438c444585be111417647a985ee0be400447a7a506164494444af895e28ba25cd26f0072013c25c919f10fe0212220c2f30881118e5fb84628f4b0dc40cf44a5894a24945818af50956247a3c6d34d10d912964c488f9132e129447f40dd807a03723c2cadf011a238a180c30100d51e064438c4c8c4f1e146ab87811bf6027411d8e23051e385c0a28ced006a040c985882315aa15c43c18c5d0c4d1e161488e228f030a14711476784521d9a16dcb170eda2c520b5c38517ce027467f859f0b320b6c0fc9241002a05ac5e587808b8f42c41e740598b8e0164604466f8b3e084410b901f0fd609d41ce46618576005c330866f22191b667ed86d91fb914660ee80bf017214623bbc227232a06ac850894103e5054e845843707d6054a3b9c21f06ba4de23add0b113c51cfe1048c0c8e0b39ec7bf42d1806e2fbc0818bed15aa0b421cdc70907b20e6a379c22f02ce2f522c4c69300660bf45d491870f1e162441592868237016c00b81692136433c0ce804f15c6046a374ca070bf22832348c6f30cd2425a335c81b2321197e0458b57189d195602891d08c7f339c1478cde893f012424f4639a696131c44591f68a1f4c8c28789ee8c3b16c45d486d70f19185615d801719450bee01d82fb1a01093e476824e8be312143c391688b5f240c49889368a234d2c01a93e915aa208c2b844ad85e218fa19fc33f1505124639f93e8854b0a9438c801f0b32048222dc2ab1a2e0cf604e920486631e5c15e42d7860a20648cc42558922278a11ece5f1ddd04961848125047a144419e83310c7a0c240fc82d710fe01aa11ec6e90c7a0c24373823d07761c5c16d801b023a09541e88346847b08f492d430b895a348a16bc6e90c7a0c241dd86e705ae277416d811d0616419c31e830907760b6c16b86e90dce277400a81f907ae0f4e3c1806a85af1bac22d85b50c7a0c241dd82db002a16bc11e8c07171e007c8ec85f10c2a1ba431c82d71102416c00d93d7023a10dc1e991788be312141fa45af8c7a16d411e910d200a144222dc3bb0c7a0c242b78adf05b5095622d82548adf0f142b74599854609da2b7c5630c7a08a439583df059e0c148ca82da8adb052c917435381fa0d4a0d7c05b029607cc5d081af11762d4c837456b8576005c88642a5854a4aba2aac18d031601aa2a1c9b11afd145e2f88704812f025c3ad45118dd21b9c10e44c98cbe19ac60344c7809647da158c2b10ca90fee0b3861c812f2244264809711410d7e1179254812f0d7c04b83fb083e10d428843fb812e145c27588cb0b6a15bc5ad84c7118622cc58583fa8a4307940d58358898f131c04b44c9812e131c04b85b509921ff43ea87ff0fc6145c2908b5b083e4a2c4684521812e13ac465856f11660fec46144c989920d7e1af88d68a2f1664462451389d61212288c8d50a26131e27288a486bf13c404b42fb818e06340c98714812f0d7c2cc88c51186228c01e84830a22229426387ff0ff61f8c42984ed11ae0bec413855503d2231c04b913311651446270835e87ff040c839435f9196230c4518599118a150c46b85210dae15ac2b685910b260fac46882fd07fe11b428b88b3114a4234268889106be1444450928911a90ffe36b83ff1042216480a88908a43119423f85208adb4144468856d086a22441af88a08adb235446886d70a2222422a1c599118a00f446588c311461b5c2b584e7114a2dbc263846508da1ffc459881d013e4b2c2a145218a4222ca288c6930ada10cc13485111022203441a885510f5166614888c286bf15b4213869315964a2a066c5b301990b168a680ca84f309e42d7858b0b32167c0b38d8c828f01fc03c8147176504e609c835f12e504e6162898e81c742c43b9947d0d2200e409c8bf50696038c04190750eee46cc15e4777802e249c80286f925fe2cea071c6910272)) (q (ReplayFast.packedGroup 6 0x7ac8288593201a32bc8464113825a170424e408387a2060c85882b506da0dac0418289016f50ac436408386d60db41998335025a5014436407b80b60fda033c039027e01ec04185b509e213ac01780b703e6019c044811307ea41140e4941102c227ac6938e8313b207140e3921c82c302dc7dd4113810613ac27880b703e60f9c0898f99039636c47ca84790eb5044e03d808309d642c409f80b700ce13c40f984e5079e522c8d585330ec609f42318fa9052236d205bc103010613ac27284f100f604fc01c81ab01ba0a7c0448b6b07ce2e949e39045011642c4221881b17e22f8c0d280b72046044c4f5927b0d9e51cc73e8e811d061ae436a842115b62b8455c83cb0915044e7c88f951f263e5c7c18f8f28c6109c28d8a2c816f42c404487dd09763e4ca319482810701ec04180b7022605820ccc3e7053d058603d80b7027e3eec299876324da0f7431685c6816f01ec09f8066810701ec09f8067011204fc05b904502c242c431883cf13d6323c97894731cfa04dc74086cf08421b5c7418aed0906020a0b0c02f1f263e5c5c48d4d1f06109c11640b787ce01ec09f829f21623eec1e792f1169a184401480838d26487a03dc13f00f61ac427594a7010601cc84483ce810701ec09f86b109d6529c278802f0cc61394868803903563e4c79b8f9502fe020c21a804f0b56021415c87772645020e03d86b109e20584017407b827e01ec27884e709da30840cc800f07ce10d416d8083200a470c27f80291f063e6c7cc8f91016e3e5a041c13f00f613c42768199001e0d5c61083e705b610d427380390356020c83a82dd174a12947ca435782a208c41cd42dd827e01ec27884ed184206641f382db086a003c37a84e7007206ac00c804d00f22e9473684a514c23e6c36b8f9885b73e8c7cf8fa524063e4c23986d705b5066603d84ed09e21bd409f8c2109ce00e40d583e10032013c0268ba51cda29345308a5314660fe47c68f8b0dae3e1a03dc08900f600e40cc83f50b6a0b720ccc40f005e04fc20f800f06ae504416e84e509d6066452191c3046212920ccc00f027e249c6278198881f00bc09f8039081e107c007835705ba13ac2088927155a39b46278b768823003c8a68231251a020a207d25d05b906664938b3b200a13fa03dc02f00f605841f3813f0206073c0e48e6d13d501ee01c813f05ba16d427284eb07ce01ec043804b009a39b40cc9483273a440c0454199805e3e8c0a28f9d11ce16c40cc407b83562e9400c807a82c33e0c7cb8f93084e0d5a03dc1ab245601ec27f816104161c448c98b070cde0c520e4c3e9273a022a0b8c213041a1fd43c1413f82e210d490a83e7001e107c01c81ab027e00bc0e48079081e420424c849d0e1a183ca2f90c713722f8c1ab8e6d0db5103e0b881c9086a48540d587f5001e0af41ee903a839305c421a800f007206ac0e49137076712648c5849c839342c40b88039039246cc0d641c982e207240d58039086a0fac1d9800f0616020ca36804d28c50ece20893a109aa432a0e4c3e7001e00e43c69410827f05c41f5843507ce003c01c81ab09e2139c09f81c9081e20ec865912b0c1e0ecc0ac939f20ea11821d9c171086a06ac01c84f107d6139c0e483e7001e055c83983b2881f06ac01c8171086a04fc007899e8393125c0e481190c9104fe03c813f0fb607220ccc2f1271905c601c81ab02e215b420787170e1a1c4c0cc83ef0832021c00c8049178e46440818553040510660d581710ada103c0cc83ef0e1a1c5c01c84e705ba021c0818b6b0c562f1c335808a833300e45ad8199180e2f1c20c84f309b6134c41d90e488332d6c5e390510e2e00e427386490922046484a8418881f05c42b680390356103c9418593011206ac24b84bd21964234839881b1425103e01c848308fe2f1c22d8497194613cc26a840f251115b60b885b516b62f1c5a94491a19e42d405d8490893f0834a674171893e164c1f7856d216246dc0b884588adb00e4282c2bb0f55127e01c83f5093e112423e81ab0112021c47a804b009a1c3430590f1180e462c9d785790c7614149d3856d282118ee7cf8e8329051416a4385db2405127e01c849e89f31fd4383879b21ca4ebc603449f978e021a22dcbc7113a1e6c34191f688af01cc4e541cb89d6072a1d9d14f0a65049e91c84990c7618f409343579f261f941ab42dd863e0b721abcf971f063cdc1ab82f100664dca1d6c47f11550e6e610921723910d5e7cb82671e6d0b7661086b106ad0ab657f8c6e845b13e47cb4171820605c4299416d973a2ea209ec02f05e23be208bc04f093d02a611783df0e1a1c2c62790c3097606ac08b822d015204f415640a982da06ac117811701520ab411680190ae2075c5d942ad82da2d4c08b416d845e0f7c0d58117045a1c3462790c300b6506404e84cf13960ab402d90c3189e08bc1ef870d022e06ac1169419099e272c0cf909d097605445a584f102d908b60098748830b016c0cf873f0de1045e08b814d807e00e40cf411780b6430c627814d045e0f7c386870b097606ac08b813d1699053622c8fba827b016c00c9419009a046ca41949713961ad208bc22f189e430c02d81ab022e06ec22b89cb1f75045e11783df0e1a313c861805b03563eec29989cb22461e6c2268ec4815312ec627806b028a02a411783df0e16) (q (ReplayFast.packedGroup 6 0x49241ac8655086e0ecc8d38a0b1dd60d241a1850a876727ac19f89cb17823d3439a83b308561aaa1d9c37927a247b41f38b3a86933f5c17c8f92866f13c40ef81d7029616340ab8b0d03ca06ac01d821907660de40b9901d06660cdc0b7832f069202f404f846308f23d34a368eba88f3226c74b8bc10b0e2ab2231d1a71dd6282a1d9c1df03ae0864278814b0b1a07940f3919502ae2c340d585b70e62139c9c191390d5652e45bd88170e72222421b83b30016401423191a71dd6142ca168f931a7e3f447eb8fcf005a12d2231d1e3176a44b2230c05b002e089422f8461233e2e2a230c07f0f49117e02d80170ea10f867bd848e868f47cc8b042af84260abc5bd83e08327064c1a3445da4662bec0a2445b851e502a22bc60b0c29108e108848c864b016c19240a78bd6029a210c10320f90e3e2c8838e883b10d43d340a18142166220cc1251ffd050e10481428823002c507434f84260d3a077c03b01dd103e005904c816f0aec05b43f9a33a06cc322839687ef213422f43f58d624722008c0110f610f862948218879b32f4809439b8d0e3312192c20d06490e4e0b38538871f166c7854389820632e21abc10316ad0d5602d8ce2869f08241c7433b847643b219acb7b06760e22188c70504ce40e212dc62704ce096c6f942e38012001417182ea85bb002c04542578b5e31cc2599486847308e42cd82dd04ad0c3e13392a311b50b762cf863d1ad50b6e7058a2e85731fac18e428d98523702138c3d108822332116c05b002e1f5403f8271073d082e361854d199107f6170921882a7003c0a941a98ae206b20b8d0b1131503ee05c80bf01be08cc63d85a11872202c80e80fa82731cac56b91af0ddd039e62f892c81af111c06b80e70ebe039c06b860d0c12457c35a40e781ae00845208f7b09e219840b08605140d035e06b81710272039a06bd0ab03520aec01080d70272067c3bf8c5683530aec48390b102720c3c513417189da470a09cc1390576058e06b843681cf18c43058139093a039c15d8c6500d504e615d822c81af00e406b84590f5618c206bcbf50072005c06b86db155a05c484040d797ea00e400b8021051a401409c807923d60b6c16e802916020c441a783350416058c0b3901b154e0f3406b81a909d607f427b8f690d263db20fecf470d263d2a0d4caf929160ae458481fd0eb6083c0d48b1313d21c7c35c848b1e89083e83b8cbe83fb083c22e809d162213dc2448f4e81af522c01c84e509c2035c919876d1ede312458986d7207a07f42ef434fa91613c427384ed02963dbc15c876d13d10cd680280390e6a0adc627822f0f722f44365431180520d6c1aa8c4f045e2a249108aa685bb1fd484042db8f9e336209cc01720ea06b437c804b009a4a841a3813902890a364938bf512b500864eb802082f730f46e0817b0e390086010828d0d622bfc278875300d6003c21a803909d6005ca5389271d2e0ecc865820d18ba262c16d834f0ad22a9a16dc4eb09e2189c0958acd0eb50086398828d00d6003c21a80390d661ac457f856909d619ec33e90050b6a13c400b85a521de0af435a8021242a281c06485fd0c0a108c7dd429f89ca3d6a146c6b10b6a1442116cbf500d507d601c81ac83d702749e341cb8c7e0a441468d34838f3b9414791b0838b040c0654193a2161a1462f41658e2232141a283071b5d048e0c681930431009e0c584c680030714019803102461ac40008ffd09d6358c32d866309ca357c01385b507ea189c6b289d721a228ec397842d1506239417782e100ce35540fc83930a5e2b8463984f70972356a000c1230066189c0188ffd00021a3c20f84351ab61ac46b285b904ce16b42ec882f0fa6100c27b84e51abd048e7fe80010d1e048c0b2841f086a28ec0e280330062357c6b28d5b1ace2eec27b861f0b722e4c20141c580664f920b2c123027e3ff40138a3b02ca42c422b416582ca13ac9c1800b292d059627985b50cb60fd4242844d0016005c5158c070e8a0092091cffd011213840b28ffd1476529c0918183897a01ca091c4e1294e28ec0c18ffd06e60594272836d03ea04fc0138017079e125c865849d02461364515820d03da0f9c74b92e313d216720c1c4e522721384815416589ca4e0a0b0c5b50c7a15aa09fc7530c0e04fc15d8017188504fe2c8859b18e904ee00781a2826750ec31641138d0223ca06bc05b124e18c406b911b022601e418840d780b6249c31884370f9e016c493863109ca13843b68aad214e035c64f82c7047e04ca089c05b0c62139c0cf80d7924e1394270876d200a3164a4590a7155a035c14f87350c5a457430383d125aa4abc29940d79782340c06b8b3b13d2166c09d84de81af10dc5e08d03083a2cec4f4816520dd02de306860b270d020e00c80111046040c56a8570801b1584941400b80b6002c15a800d0f0e037c464809126c2035a005c3d115e60ad400680df0106044c1e88289027e035c00680df07ba0f4405280b7113a10048998971046603b40f58b5b24ba21b42d3844502fa002a05bc0a501ae0f4402d816103d602da0b0c13f07a2035c1ee805b016e120c89890f11a8904fe06b82b5001a037c041811307ba0f4409f8cfd00b625c405b84832262168c51740b7a4ba4e0c85880b6827f0f4415a800d01be020c0898cfd014a035c119889d2266) (ReplayFast.packedGroup 6 0xdc448782b7121a091c117834b10be21a43d987a1247e09ac489805d24a903c654b864b00ca092c078826b0f3e219434e867704c103c61258a970c96091407881bd14ca45344e1814f015e0ed465b40f180ca034c123826110ce1d7407889c9229a29ea130c05b0d361a7453c867306be52548f5424b952e1c7c12581bd048e29f42be8a7a84971c7c37d806504d61e7484f884b037b299c2be8a64835f06bc2c0815507a20dac1bb822f049608bc1bb836b06e20f440aa81af056e1cd402d818f15c628ac0de8b4c84972d3492a844b290506be2c0837100c6055415b83d106d60ddc117805b04962e8c0658325269a495432e87f1035d092e2c0837100c6055415b83d10e6a0dac1bb822f00b6092c1a08adf0e863074046925508ae094421287f11696282c19f942c8497016c00b8e0920de1bc4a4a8213036619742c587f1017a005c4368b4b0df21c4438b80dd07de145a031c03900c507ce303862c837b14cc308926d055e111454b8693022906be5a5886c80c700f4031414f80b6450c162406387a21cd473b83f1056e0dac1e8837100c6465c85880130ace092c165406387a2055400a82b706d6053c1f881af07e608bc92a873506e243e40f981bd16be018a0d7c37106d613ac5ec8b61232e018a0aac155056e0f441178261031e1cd43168607035d09860aa82b707a21cd41178c1704c1018e22589bb1416018c6c9802e84c310dca45862d0eca181c80c81af84c214ca0aac3710b020f441b5822f00b6005c1f383ed01ba032c45d92c9064a4d340f28587035e1c642a08155122a2a2474681c687a718648b3435d86ba05121d9c22f21ed039e39880e6874f040c01a91eb22d90cf6081833c874b1fd489543958426083462e878287270f445c4438b87a23eea1c1c271201d0d6645c8ca7068902de05b86428693079487f4345a162295a0f6c14b0de5036e113821301b2036c87981ec816f0b5405b90ea86830a7490242eb8bda0e52171c8fd0966268212ccb4d17ce21b20ddc06b00fe01ac39880790652005c57f88e30566007c10681ba830f052c0c3424f818e011a0e4c29709ba188c15941178726498a063c2911889017e3c393c5022d011e02f80470072021c7fd804d23bd017e7fd8ff5018e092402f8ded008e0b7402d8905039202cc51341c98072011c16e8fe300b6072407cc5450f5627aa02fc0470206017c07c865716a6289c024847f09323f8c0e489ea81f33fec7fa80c7885a3f8a02fc047020608d47fa8465049e0024019805f1f021174178817f0f7d017e2328103008e022c0cb81c501621a247fc4047818e3e0402380791fc6017c74f825901f23bdc140829587a2019a063c34b1ff6117435880a384ce123a023c00f002e011c0128e9e808f011c0048039001e41d412c81e507ce031a023cffb04be003c0428fbf008e3f8c20f803307a242c47d882f707063d9c643882480bf063c0cb80791fea003c20f84351f7e3fec11a825f00be20bc233845480bf1f4c810899d0f2a130c5a392f7090e13d47e68fed052e017c051821884b30f44308424988ba1ac424742358b623412040ca5b13fa02045104211849237a2105c76703ca09ca0fec53d19a5068e1e88cb682ab4d6c3f8415385d60bcc17140e7a9821aca05ac5b90b5a0c3a058c535016202d407383c52375039e29a80b1016a0f148c981ab04521cac2ae8465174207cc38a86f521e2198c2a1803d10da06bc10340b58a6a490c058822902a602d4232853504b24e7c0da81a30696039c0a5815507a5039e1a58bb9141608a4232876703da039c2fd820b056e07f2105c34b07fa18120feca2113fa49e413781fd1d51068e0da8bb914164e7c114846503461d9c0f780e70bf60f4461d41a388ca068c0a58229036a05543c18bb908ca082c1de8ef28417052c0f28a2524a2474c79e41a3836a2ee4505822907420e9c77981ef144205549a68c7a82bf055c23041538162453452d40fb87a208a40da8ef303ca07ba05ac23514b6119411a8259016214d423282bb016a09fc07d848f0576295c0058731056a31542e189fc81f7119415d80b504fe28bc52b91d30b963f7a05ac2bb14ae1c8402d895708ca474c45b81b5044e003c5dc8a0b076202d424788bd02a6057c26082b501be318c0d188c9017202fc07d901d03fd057e15d8a5710d60eca0a9c849108e201c41683590dbe1adc29740b5836a003c0a980570b9102c6058874d0e3502c629a834929124104058872b09ca2e6a058c465016a242c058815f12ae08bc1058a0b0d8622dc88e92eb249a14bc510821119960e94065827d052a2e3c334828d1852304c1a28341068647341c5911b145e12bc52893bb1491057e1058a0b02ee057c9268a21074a082c505817702be332c247835d223a032c13e828c852b1cac5cd415f8416057c50540b580b6255c1058a0b02560ebc05a815f9996255c2688a5102be123c1ac946d10121dd43b940b58576295c2fc80b500b6255c10f86c3249a14bc51081a5039a1dec3d1829504de0ece15a89fc86b312fc26884fb14a10d26a4489ba868706840ce80790fb500964cf907500720134012413b8466002c09d80568413016c10482111c0643f219bc05b166d0b4e1ab831e83cf0b4c0f48bb683cb07940ef81e7232a055c58681ab03ae052c01d858d09e20cdc04c94c31076))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c6c141018296009c08092048393072411dc09d067507260428291003502160208085003a072409f848e83933f546a1843329160aec00b86931fc613ac10784eb1fb6470c6a18fd5003a0aec00b84f109ca39140c2820302fa0c9c4ab8e0920dd02167ea801d200a0aec00b8089074e04fc24786931fc613ac8e18fdb2906013e1f3818480830e2c035838b056e0aec00b861b0036010420f801d066600e4822916923ae377c39487870b7616b40e4804f010a08ec2ea8695111e13942da82750b5508ee00d8ddf10721e4c148823a8393475c2d6801b1bbe07242dd801b1bbe186c2ea88390f263af411dcbc31c8907268eb801b0d322df20bfcb49088d033634c85068083006c8b48fbb23ae377c30c87290b76094430d85ad05220c3c722402b806e021c24781ad001e2bfc39883290322062c0dd82a30391006e6e6801b1baa00ac3498dd08057374c0bf8d5d0036375400e8ba91ce637343c7882b019a372c32986d709c2373a00dc17f1aba00ac0bf8d5d05d20bdc6ca8db109d6049400d9168805700ac020417f84a23eea020c033003a100c0bb842319c237340bf8da50476374c6e88bbb1b7a505421393730f1214343e9804088470074201817d1b99100e93885ad1ba101066e8801d007237343f18da5047636f42dc8427080601040d6423b810a10d4005402b822213946e5401b847600ac1c28309002a006c08c83c90452325a181c6170a910b8e827819c830b02c451e414d8b5a410a09ec2e31305039e09e82ef05ee189a070c37700b6005c0a6830308be067c62e80391d8a1ac42da80170e62039c15e832901c105360a686b109e206120b6c5b302d908d62d9823488033c6c72143fd86ee31020d4c03903510fd61979198871b17dc52d41fb8636074c67a81fa863b1b443d6838d06390fce1348de887c31fe44d243998b96173c247433384a200741994341851e3f7a199d0b1066613c427686f506822db4a15814b02a242e21a0cd4d091d0cce85884f125e244e439284ed0666019c07886bd1f310cce52d86dd0db1094600e84f107a20942193c9e907ce31ca181c4f10d61094635883e0803b0074128421389da1bd200ec01d042606541e882dd001e00fc0d680190092012c2628fba8427007410983d108a1094e08c8303065a4b442cd825305520f745bd4213803a469c1d081c71f7619640b441b9813a0cca00ec75f0d6a199c00e84f102a20fd200ec75f007e1ad402680870cce052c0c8801d042614041538c890b3617141a0922118be139c27884ed0d620f9c9268f7b04620c9a00ec75f007e1ad402680870cce052c00e86ad037242c427884ed0d620f9c7bd83278c5e0fca128c25107320c9a14ec29d26150e661fe83d100ce0e64147889887fb1ad4150821b04ce3b321f9cfd904ce3d7a1ccc2a107a2071a193c251234e0a841938285072345447ef42db87ba0f6c1c882a306ce2062128c251073200e416d83d10d690e661de8250864f3b8c1348d1084a30c9c0e3875f234e10ec1288fbb06674a544d483dd043909463af91a70032094419983db10ad0d7e19683db07ba3522193c327038d0d0635a8117009a06b20b0c75302c24bc2193c01d064e0aec1a092630de600921a0c2bb0d6a1d8c19dc73524da18b2193c3250d6a0c9c1ba82dc864f003c15e432580720b6e931804d0de606b213ac4f90fea471c3a082750c410b2e2bc849f0af50b16162847708ea3de2162cdad08e636a215ccc3b05e20b84709427d806e021c026819100b62b8c515814b002e0b141dd872b0572153436182bd0dda13a492d827d11c50b160c8819521d10ae651586f115c60702157c05b029606440c58e03032a02a403c833b0a650a660f293aa850317bc64d427f8032004c0d6426d9ec63b34148809d1b4909ae6758c18830330f48b381811b8109860568fba849706ac01e8540848f100401742458c021c8c314420186ce0ae20f9c063011506f6100884f297906c63008572835f052c0d840f195fa03c20c6c74327d22fac902416983ca0cdc0bc415585b60aec13f40f19a563e5c2198d2e80c7018c0a5822f00b6063470183d101e214ca0a7cabb19f903c603182b70e6a07cc3e6406382aa0adc1e8873506e20dac11781af048a018c316948b0c0e4b54957406382aa0adc1e8822f00c6066c0a7886c80c71604117836b06e205540d7824501e2018c1e8873506ee016c378862d200a522c4368533038e18241cc834103ba10b42378c66829f14cc1bb822f02d2063c2118289029e520a078c0f1047e06f2122c05b17b246645159162837b16040aa8a2f06d6160450b858106ee123c33b81bd10be1ecc07881af02aa0f441b5822f0696016c1228247057e2f648f28a2b24aa2942123d0d701e1091602d930d24aa28ac5ec8e10837b0ddc24780f1035e192c1b8815507a21cd41b5822f0696016c86a86a10a1216045288a5b0cd249549da8a2b16f63842078c37101e242c450540f186ee0dc454b81af0c96055415b83d106d60d2c02d80f1122229dc531867701a6091c0de869d10be218484f87b3105a212c14c83270dfe09b4140826f050a0afc53f86df221e2a1a0dec37102aa03c41bb8a970e3e2a1c2be8a8281e30ddc1b88a97035e192c0318155056e0f441b5834b00b603c44878677037a1a7438f89170afa24520dec36b00b6) (ReplayFast.packedGroup 6 0xbdc7cc82fd1fc60ba478e863d03f20f8c08e8bca805b015408382df022e39141748f1d05fa3f8c7ef800f1a8600b41c880ed01c603f419081052331045e0b4805e80ab3f54083805f022e39140f2800f01da174c7ef85ad1a8610cc02a913309ce2caa08bc00f1a8600b41c88fdf0b5a090c3c8874f01da3f540be843300e1044e2198fd4820f3eec081c3d100bd03fe02f80b7883e002a02fc06b001f003c005805b01fe003ca388103016e017c60180891882041c332865b15fe0ab494185a50306121414085f0820f1ac402f40b7a5f6017a039c0892429017e85882b5020e003c02d805f016e00741cc942b1fa5017e02d8039035a022413f8107020601cc02f81d6820f041c01c800f00ba016c089827f180602240d6804b216201cc0c187170606225466c894e820f040c02e90b1020e02dc7b083990225041e0448107242a01ca089c01d01d5041e02d8039035a09fc039805f1b8103ae08b800f0016040c083803900b609fca2a8c03035a06a47dd8de701d6044c17285e3091e163c366411780d6350c1e8828f1a5503ae05b805b069a253c15a8893076e27e450d91471469038e67292d8816f0aec00e834480ab03b4364404580ce3eb405b8cfd00aa3e5c022845b007a3b1c15e80dd269a07ac24d9157225902de02a8045206e3b1a02acfad1d8e08ec08a40518f8e0374036404580ce01547d685b100ce3e5c763805115fa019c69980ed0e96508c0228e85087e3e2203fc0370206040443181ad0296062c0c88e0280a3116c04e82df00fe00ec0b48f3b05c20bcc7868faf20f60d3c003816f179643fc262856f224601440898b0680ff0b7c22d802f1c220bc417e834f1e763ebc31e807f26922f2a03fc2f11e760bf47d782df00fe448c6e28b070ade07aa03fc3db05ad015668e8cfd1f5a04547638031854210ec0dc4027804e089415d8031036615c463282bb002e009c03f8225006206cc2b8814b18ba051c1fd88150062009ca4581b3044a147404e8055073d00c605b803108ca009c11290b105761cd415b8c4f0742003403c908904f201040998c17155a0e6c146847326b60b1a05bd08905fe009c112814b0a3a02dc15b81171062067205bc2b7175a00c42328027044a052c28e90b101c646f40ff40558e6a315405b403181ae009c112814b0576005c17140278576009c39a82b724a208a462a907507420e2413b828c804f009c85882bb00821cd415b8c170c5a2ab433a80e2804f0f9c0ef400d83be07dc02a830f0852050c396802700620a94006814d05e21f3c0bb813523b9009e02a830f0852050c396903b03ee077c15d802703220adc075414382fe077c02a82bb14562b8c0fb830f002e0adc1178429028615dc62e81c880ab077c0fb8055049e0aec571816d02fe074a127c2bb006e064437882b70285074e62e873f03931cd415b822f04f209ec816841680ab05b4006830f00aa1a54365848e80ab0154187824e82db015435840eb90ae03ac615405583be0aec2788c650e7e08bc2b8403183ee0c3c02a816d062600c4372416d801a05b4133805502fe0c3c15d825b00121c7418d81c903a61a543068a2b091e1cb4381425b82a2077a0b6c055061e077c0a8814d9aca0a4472b40558f9e04a40a682910736015412480311fe101563e7814d05220e6c1418033025205fc16f800d0c3616b412d80470d2a1d840b685bb1d260154732425b801a236c3c787c10f9e0534148839b02520b7c0fb81df02ee0c24018825b06c23c9a12dc291073605dc93a8e68829b04a40bf830f0f9e003433f814d1aee1e0412d80311ae9096e09482df1af6015434a816d1ae505361878bbb001a1f3c33f8bc30f161cf401981f703be186c0a685bb0baa1d8434c825b0612378212dc17705be2f0c3c787c10f161cf430d85bb0baa0d8434c8d96829b0c3c5dd800d0f9e19fc5e18791219200cc0bf82df03ee077c0bb8429029a4ab46cd414d82520b7c18480551bae32d46ee403183ee0c2416f830f0f9e00340ef8177026a186c12d8031177635446aa8d650b760c8c34c83630baa1f0441a40318c360a440188df5029a395a09ac03308060a441cd841d24ea043c74d87e3026a0c8c2c290b6883b186c734814d1e61100e019861b0cfe2eec938810f1ada366c0a6c5bb0d3205321c2c2b7045e09e2152c22f04370e1415241f7989e077a0bfc7cf2126077a006c30f1b820aec571800d24da1d4a006c2bb05561864249817f001a42c4020822b242227ac34f85d113b202bc48c400d83be052c112800d043623ac20e400d9b82077c15581f70b2600343ab41f783be34540fb421ba162083c1158dc0841f18c402041fb808240ec31841df8576022a0ebc42922ce109c5b841c983f60c7a08dc191023502161ee837106d62dea020c085008208ec10d416196ee01aa042c1c9010a45a209fc7df03be075c2c64101820218e2042c403039202142d6801d038e0a141288e01027e070c0b0938d09ca3b720b0c1c704a202141428e010b6a0ba47528161083104fe5ee84eb05760374a45803d0856005c065820f09d6331c802832709ca0f9c554813f0a1e433c2ed442b802e31248ad874288470aec00b820e8807072404282bb01ba0a140e3801d010a0aec30d825107ca38047738ee11d9e1784236861c871707cc187c2bb0cbd07ce15d81f284eb)) (q (ReplayFast.packedGroup 6 0xc1e7425b8006129a12ac00307c9093e00193c68497000c1be408f8006023a11dc003145508ce0018a84844f000c659421f80062cea10ec0031251081e00190a283ff000c22c41f9801628e20fbc00327e907a60018e9683cf000c49941df800641aa0eec0030a89075e0018ade83ab000c52f41d38006380a0e8c0031175072600189ea8053000c01441c180062ab20d5c0030e85061600191808307000c8f1416f8006249a0aac003133d051e00582068283000c36d413b80062b8a09ac00b171904260018c4a8207000c89640fd80162eca071c0031839037e001903681b7000c9a640d980161d52067c00b1a15032e00189088193000c96440c580161be205fc00324d502ee005925a8173000c4e540a58006483204ac00321fd0236001808c8103000c064407d80060312038c003019501a600182bc80bf000c48a405b800624d202bc00312090156001892e805b000c491401f8006242a00bc00311f90046001893a801f000c49c400b802e000e008846501c60fb4005914d044e003c15d8437003e158c27084eb005a02e40f481dd0356000c07e90a10282016403487712886282a016c0e3001e10dc005914d0022119401682bb0a7e511c266816e803f002c113800f003e14fc084805501b5007e071800f086e0fb400f800b229a0044232822701fa02e4016800f0576511c02c852a80ab002c8a6801108ca00b445a88f0803f002c071840902061dda008c00b229a038c1f3800b044e017c016800f0022500c8a9853f021218cc1b480d921e6149a008c00b044e02fc05c80fd003e004402c80548023002c02f801f00ae0f44071802d06d2016c00782bb00222c04038929d291e0252038c00f1781007e005822700be0794071800f086e10241f5801f07a2092a00fc0e3080a101c204800b044e03f402f80b903ca02fc1a5800f0576074402c919f2142051c15a83dd07a207bc090801f03ce05042a787f10fee1dc4a21406980be016c09a81210fe1002e02f8071001602ec034400ba3820aec040805f0016003c15a80a500f9025685694428103017c1e8872b0102033c04a86f4819f017c03883d10e5613ac41486ef218a2272040c05f04660f4403892c301020ad409d80cf01be19b438a8597179504ee1679279172d037e038805f07a2002c00782b5277e420ca0392c30e56016c06783670cda0fac0ba840b0ddd033e8e0805b057600b4363825500e22ccc37080ce8103020429a82b500e2470402f82bb07a2037c05d813b138a27b44f885f702aa482c2818fc713a505568e0805f0016107c193413b80e2037c05d805f0016107c03e91c1064e017c00783d10a6a0ad4905850312e205541da813a82ab2b1453983a904de3b241348ec681bf01f402f800f00160ad48e082bb014b42b48419442810314d4038800f056a017c1679279001601f41e89083051101f68e08183030a040c01682bb2382060ca2380df00e2017c15a88c907ba2e5c02f80a5238200b40c181550576511c040807100b6255c4dd8a5b0dc2282c9dc880f00be4ee41b3837300fa227426784bd0a461a320c1c05f07ce002a04ac05f0016037c0d5838f0d2102068e086d30102030438d82bb00e2017c15a800b0306037c46483d126020f9c04a84a113f9060e02b805e810301c402f8081013a0ad43c393c5113a015a040c2b505760d1439086d300e202b48e0805f00b6255c4dd838d043e0ed404081d507a22d1209dc00f02fd01c6038800f00be040c6c8813a82ff045c134804482df00b400781428047221491740118172003c0088352803f007c8e3802282db2f9c2f48d7e8183521452a4055818201520a6cf550c3e3d5a0a3c0fd017e14643de8c0480ef01dc08a4143977a11dca21413586fe0a6208ec60f0c261772045c00f0115045e0e58d2b12e20474802806b022e011469a861f0b5a00f49a6929503d6044c06e834908ca120c3a981c31a5200bc69885e1026a33f415081b8826b187469b85b509ca34b49c682df05d22f3c68c411d80d6045c6958971039600f404e934d03d603741a484830bca02448aa83e71395045e69582bb008a34d430f811d022e33f41a2411d857634741a24117839600c468640ffa046401439381170dce1bac15d801701fd031e063889e822f045c0318c4f07422b5c08986b1070a0a348b386cb092a10a208bce5d0e4e2e6c56b82bb07ae0f441e2806b133e41d40e081a88227108c15d9354820f1084035410580c60de207fd077043903b690783bf0ade1bd2075d0b115d5038e007800b00d502de1f98ce680ab00b400784370c6100b615a805f0016015416f802d00be003c076841f016e04b48d380eb283a0f441478e7e816f003c21b405580aa01c6007805f056a420c0054055820e045c02f80550726003c02f91a7005a041c15d86e901760304034cef10015015600791a700aa3a3c0078d410086041c08b8e43005a16c402f80ed01fa0414038806902fa3f4a038ce4305ee1004071804480ab003c8d3805f00aa02dc0754055820e003c8d3805f005a041407e8117082616c407680551be203fc08982430f221d3c038817d1d15044e17b82e91cfe399c071c63d0f5e466202ac107020a03f40078117082600b407680ff283a038c1909199077a3832016c00f1a863f7c02a8e91022600b202ac05f00aa041c16f81171c8a) (q (ReplayFast.packedGroup 6 0xa240a3886c80f70adc39a861b06da0d6483f828880db00f4038808d2916120c89980e3067e06aca45806b0226490c1e8839d06322e5c14480c080ab018c035404f818e1a4c8b3404780da11ac108402d809a0a8430c92e700f609fa010c06b008e0154010802d009e020c858803908fe0f9c0438bc70171020e016804f090611fc044868f028a00e4858948b200a009c0898083062e023431a80c50a62080c273873e818b1204193404f805a1a3c0a280c501f2035c01681450d1e031404490b1009d03e623984691ea613ac66e404f83fe05040b78163163611a402740c580720ffc04f8027027e03f4191810d0116012c1be80c4805b049c01680d7058a11dc275827c805b1a3c016811d024e0f9c23e8089200a47ac01390b1028a00e4265813b01f24684163842307de14142ed8331089e1b5c09a831109e21cfa093c68f005a0474858808904de0bfc90a849d28be049c23e83e707de11243ab81dd06160b1c8b28256824f07fc0a0816308ee1a7a08ec145011607d40258049010642c4062c2ad227a09ba041c27f011200e48589005182e04740628465043d00b63478145053600b404181272162401408e412783ea2f1c13781f5178e02240a284eb090a266417d4083853600b40938083011213ac242816303fd020e28980d6805b0a4413e4021808e01ac0108083005a0a446d1402d805a305c80292ff216204c618183e700510476044803904fe0314691402d814a00b404583e7216205ba016c11d08fa0ff410e802c823b08c413740a581120b92041c0890072020c1c9847f07fe027c07e82290351020e010814d014a0d1402780df0105029601c8027011a020e1428eb08043020c010402d81ae2c5447d802c810711a4148828f00ce029404181f506ae022412a823107ce058a052cdc10c321a7a010c14505220a3c03380210926370421685830c3220bc6b787d3098602246d04021851e019c1428469028a029430f842d091e422401083e701d5029601c8eb901b60f9c1ab4055803a029402a81c3052209b4985801a80ab05140b282910036189c7b081311eca162402a841f0dae0472098c2910036189c0198f610b5204c4121828f1d9a0b7c302816b00cd05963138f610b521a3c7bd85b5051e019c20c8efb0c0a42ca098c13102220a7a098cf610f221e2c864873d026211c40bb8acf1e81029612887ec80ab192c3138d8315b1013e737825f1ea9011e0358f63011205940238025073609242758f7901620f9c51e80d705960612023c06b1ec605947be80891e9216e40a2842d008e3d5c2d6817700f2013c358845d04920e6c62980a508fa13847b584f70a2a2c1402a88110962532a052cf6304620f9c0528c170051013e7b1816500f202242758231009e0e6c629823907ce16d47a481451ec613941858f6b09ee096a027cf790462013a0b2c0390116132c1cd824901f2049e2758230808f01ac7b18f7d028a10e40448f490912049c1cd84cb004a2c6c0b28627008e13947b581110d4613ac28d8f78808f00cc0bb8f631efa16b402386b108ba0bf437e8f6b07ce1384118802882cb0224026802518a63d240a284f10d62117458e84f709ce3daa093c24909e209242da8f6301123d242448f7d028a10b421c8039024e059473c804d004a314c52284f709ca3daa0b2c4890b7216b426187990fa60a5c41781650bad068601e80da82cb186c034411b82361bcc119411b83421a2c0b9906526de046408d8737046e430c0b2830705620da41c387d0823708cc0d08173044e1a2c0a5811b06aa07fc00d875f04f106861d390b1041e182c11981a103f10e9e85883a687531a0439886b2874f07fc19941a1845e059c5ae81a086ab1cd40fd42bd86aa0af21d2c0af00350e7e2fa853708f50e56038801a832f065c070434782ce0d1a135c26b21a50e4e1d6913282cb1c240b2439183ca0f1a143c28706790b0e0a582c281fb052c07e438f808201a219bc14b066d0af60f282bc808f011c6a7438980c6313a11cc595047105963898164870b498c8df437da29a44ca18cc0ff06310b8e255841484ef0b8ca438277030612ac29d8b1e86d30f64154833486c702a411942d39d6602e213ec76f08a6327213dc27d0115092e45e8a0a844b4854081411d8c96007409482d3023a303c5d4878f0f1620ac39e8fd91fb6192c4568fd1250e194c2fb864c823b120c08e824b044a09ea169c64b1ef604a46c186b105a62a5a1b0c5590c4d0d4e8e281aa8213133c98540b782124a84a3683e1016617ec05b42c5858a035a0d6c03703590d3e2fa88df217a1892146d0f105190d362ab8c70869307fca59816e83ef05bc0e3411da77e07dc5f593508017002c08e434380163f82001c00326a901460018050827b000c09e433f800610aa198c0030d9d0c8e0018394862f002c1d3418d80060632187c00b07650c2e00583a484af000c12b40f9800603e2184c00b06850096001800b004906ee00181ba8607000c90841278016049a0b1c00302c50bfe00587f483d7000c0f540dd8006037217dc00309490bce00587d48407000c10142e980061e12172c00312b50b8e00185ae85af000c19842bd80060bea080c00302010aee001842e856b000c19f42ad80060c2a152c0030b8d0a36005843c8503002c264427b80061a2213cc003062d09de00184a284df) (ReplayFast.packedGroup 6 0x152a056c05f0a4a0812037c46501660e5200bd0b1002d018e11481b50a9e03ec035858d02aa09fc06c405fa16203dc1a5806300de017c0688a99015a034c532810b141612ec6cf896d139a03d485d40d3815a034454c80f70696018c037805f0c06034c435914723b6211454089cd213e27840d990bf0e1246a2085ca97015a018c0688a990bee03dc1a5806f00be282c1318c250c4a25b4422822f02ce1f141ef870b22c2445c15382a1057e08640d2810b15021cec98089cd0efa2a4a085c3ab248902b607b80ad0216282c1318c2503da25b2085c0ad07ae018c0688a990bee1c8407b806f00be27340ec82210efa45f428f8a9314ca2a3c9b380e9141608641318c2502ce25b2056c06301a22a6407b806f00be02b454083b903b2282c085810e815b018c03780d11532451c5328a0b06f60f2435d83a101ee0d2c05683a924cd02b602f806300de03dc0688a991416042c08780ad06960dbc3ab81c10a6a06c4547410f81ea03ca085c40d01ed03d63ae884f04ce4a02068c0f7069601bc02f8bad0e5627340ec822102160e8440281a701a2198c03586af0dda017429a912881a3042c40283d70742282c02f80f706962eb44e6822103b201bc1318c2512da043c07a80f301a2017447b82090035043e0d387590ef2073409486f28217282c07b834b19b617cc612896c81ef01bc50580f7016a0f440e380cd234d03de07b896d016a0f44505805d0216018c02f810f151e044454b837910e2519c5484111816a017450583d101ee25b4031806f00be0db42f98a7b15320574088875d04c203ca088c7bb109e2fa4940870104be0caa087c05f0446018c0378601130e409c54b875d0be6213c5f48a9881ef02d41e88a0b02160174031806f00be0ddc1b58069152e17340878a8f048a03dc42782210eba273407980ad035d043e0748be305e619e2085c0b502162a0c0318a0b0b9e0f44022810f051e352a087ca8300c6282c2e783d1008a017c037840f05ba063c90d8a97015a2d4c32b818d039e03cc024873b0eba05344278245151d042e541805f00ca282a05ac02900d501be858812d07ce0472003c007270630b2021c24d008601ba028d10b22c2049488240338ba206e2004c21707e900161f3802903e61174004841f1ea2001421a8033016a014421a8163229a01c205ac029083e117421a8f5100661f1c858816280671a5430f80b51f71001601481f30d3210d434b8fbd1ea200240198235095a07d43f182c10216044408787891fd60014810864703063a742de832118f20b620c1c025064a059490a818301960fa407f41f5805207cc34b845d1ea210d41888325242a0a441f38141229a071422941f38d6210d4247801d00d242c490a813080530174010400f805202bc00740098c4e00241b086971c9507a66e082f10e39079e3b390da814b0f14a4680a507ce0f148c990f10aa21cac1148c93014e07c20efc3d1071e464c8788e0d05b6071a02ac9450bee01520eec1c90bee03aa0ecd14100bd07268588aee8383076433c405b8966016a0dcc39902c902962af854d0ac64b8c03886eb0a65003600680a48353003413b4197801a065a0c3c00d03ed0616006834883070034112416f801a0b4a075c00d01d504f6006813c81c30034070416b801a09ea0b2c00d0689053600682d6828f00341ba4145801a0ab20a1c00d054901d60068074828300341374135801a061a099c00d290d023e006808e825b00341034127801a16fa08ec00d03d1044e00681e6820b00340ef4103801a077207fc00d030903f6006818281f300340b740df801a050206bc00d0205033600680de817f003405f40b9801a02e2034c00d00d103160068b20816f003459a4089801a2682031c00d152901560068942801f00340074047801a2b02020c00d167900a600689f2804f003459f40119e320042011c2e70009003600683e70051003602a83d1008e00341e880270822018c01180892156112ca15402386ce0036011800d00d6008e1e88c17004642ac013804103920e240459443177a0a4c67e4023818a305c06b84472156010415a808920462c1c50080b70052009c30690311672033400c859509d613c4242813521c6433401140d7808202dc04490ab004e0cb4062863d01ae0c0c15a81c906b60aaa06bc0890c1632fc066c5b50ce1031602090ab018a305c15a40c59cba010460b80892156009c18183310c9e184205bc089020a0034044810500d50226020805507a21cb481d840f06da42ac013844b039100a6014802701120f4429980b701ae072a05bd0b1011202dc15d8170816f42c439a81fb00520f44044802701f202dc60b82b700820e1406240b7982e0adc07f8089019a00a4013836d016e47b4020812d018b03140e040f98a66035e13f833a819b00a41e880468113018c0144047804e2d32014c089004e010460b90b101ae383c8448029019a011a062c0270285015602a806a8113009c60b903d0a660f4460b8041004e42c436581c080ab07cc006402780aa0e2c02a8089004e03061f380708113066402a40839b12080203dc34d056501b6186829880ab0adc39a806b0082401481d83d1037201540e890b102660a240e04055a00a01ac15b81b907a21cd4316948b00da08a40f2803d00aa120c05e855b0bca2e8403d80832152016466b886c8107)))) (q (q (ReplayFast.packedGroup 6 0x103c1cd4057945e077402640538762017a026c001288500b602f823f091d002e0ea8056800303340168b2d0002459c34c84288003020c1e8806b0002020c1e8800b0996139400240018002033401686a51659000601680cd00161c74596804d05be000402983650f861f043c78769282a3ba41418dd88003002c0168001091d014e04183d1001603340168177004a05ea026c08307a2017c00580cd005a07a2005c08307a2002c01b806a801713c4005802d019a020c0268b2d07a2017c02984410cea04640c0830f00b20562026c083060e0c4c186806b009a327c0d64083819a00b4299408181f23eea03fc28505c20bc46fc407b860a21e2018c31501ce017a016c03102c2020401890c300fe01ec275800b033e02a466d873f0de6317433a802d086a1394145852d0fde2e5c0d481c68063020403f807b0b6a13ac00583dd00d20aa4387803106d612ec1b887ef0ce2017c0a181de806301ec2758081006221b403f824724862ddc4b8817d00fa0f9c09e81c681030f44040807103c201ec0e880c900fe16d401e84eb00aa00545d6858f00be0ae4041823901c219c2041c1a100fe2ddc03e828504d5020603583e7039d01fe278807b80d2033401d805505520a9c01f83d107b20f5c02781210e060ce42ba81db0e2a093a027c31b02a6017a01fc0ad07ba0f6c01f4015810201c404d8b8a8017002c23f8014807f1114041805e80172374596834b00d62374005801500d245a401290b10de60f9c0b7400b802a01ec22688dd007614cc1eb807f06fe002c0268037035a0d0c043400b80fe2374858807b00762cb41a5803f0552002a01fc8dd00f60054226803b0a660f5c1bf849d007e1902005c089085230f42188127001610dc57684f1009d01ee00a88dd00f602248a180b8811345a43f081c680a700ec29983d9165a017c0298119088101ee1f38015802a237403d83d100d62e1c1e98b2d095210a203dc069054e0aa446e8533013e2e1c03881d1007601ac1148bbf07ba01ec053852303dd005603482a70552005446e873101120d2c1e886a907b60dcc3538b2d02d2029c04f80710432148c5d0408980d60134194401581ba237400a853307b20f5c0638b2d08521a541a5806905520a9c1bf805305be028c64c911f0852405c8778b7107aa30f42dc821480a72cb4299805f066a110200ac8dd018e1c7459682f500be0d2c0298005096e022c0268015059a046c328405391ba10a4596834b187a05ec8b386b1033e014c805407f854e01a203ec05302e100ee01d816900fa03bc0bc82290f9501f60a5822f0aaa074a01dc15700e201fc1b3803b00fa027c858808d00d21bdc1f38141066501fe03f806a80db059406580fe80af26cc0b28a29146a280c02b405580aa06cc04d824e80ab0154035806d011208a462a858d0e120b0c1ce408980da01540358107067a08bc60a839c80db015403583b901820d5a02ac3d100aa029403480e90112083410b81d3053a066c858886d048e071c4b8817d0225015604481d7017a015404a806d07220e5a02ac0bd011201c4858846500aa030c1e883db043202cc164832f02e6017c69190e28167075c5ec80b281870f4402a80bd0186017c1b390b100d203441ce87130566405c24e8141038d034604481ea81870b7c3f88379065e052205ec089053a075c1b8822f06d60cdc02f80bd07a21fc42129295010902f61b8836b045e46641e88089016707ac1cb40a5854601a2044c20b0ac20684114808906e20ee41b3919d0e1201a410590630b1a2f140db919d0e2602940f182b3119e2eac2b08185038d029607480e50186061a044c0550772467438482290e262f1408f808920c601a407482a700be0794052827501ae041407e83b1026d02960f282290e650156858873101660db41bb837302d2015411483b9041602945e283f9017a062422180c8814b01a42c6816900be4a5415183cd03c6158406481d102ea0614706405581660dcc0b4805f06ee0db439890b103ae0a7405e806907b60f4494a80cd054617cc1e684d700aa1b8411f89ba80ab01bc0528055288624f205ec37300be0db439883d1072e2f641fb40b38e62315403581ab020e0cf45a981bb00d101560528054815b0bb418f805e814b005c4d2877d133502261dd86c50006430202cc05302e2450c02c8113003a255a02cc05302e20fc42b08229011202f4034921501d2126c02c852103ce28fa044c05302e2450c2b0822907ce09cc8f8813d06664e9c1e883c100be360c2c7860480a7014c037d0b10111019625887210a7a0ed40fe884f10ee44ea029c017096201bc8a6806900a626942a8899b01a217e400b80b30962255c31282e3109e26543ae80f300ca260c052849a80a703442fc8017016612c405681b500a6034c4b089570c4a212442788470f6e1d7441680f301b225ec1d58637047e14d45dc805e81b301744ab8229077223bc63d926d05460a842d0826504ba056c683923507ba27d44ba40d3802e451c435897b108a13f463d40ad802e02b406c80d3229a265206cd14d133502b606885f9002e12c405689550b9a3f7a056c46501a2005c2588069015a255c1a783ab076225ec02f82c9040902b60348017016612c405688df10ee1f9c8d1839e815b01a423283a1076202b2068c0d1229a268a069c7210bf206f2068d0b1297e) (ReplayFast.packedGroup 6 0x6a007c003001b005c007800d00be0dc40008012801b005c11780e1003232041e8801d00ba00841ad800d02610066000800f00ed005e007802500ee009400783d100270e6c148869e801f003c00581990169003e0078b530092012c1a9808b069602a2007c2670696003c0868b77009601241cd8353051e0112007c34b006a0f9c0e2813f01b6453404880050de601a40648b870062163c37b83c10282181402f4003a162003c4dd822902ca000c1c680170e42006400994bf00c6017c52a8569076247f450b886f0f8a1ed451081b30772015402984ed03e1004e00c90b1001e26ec1148003002628840d983b900aa014c91181f109de092c3084013891e42c4034800b00020594001838d001e26ec00f80170e42004c1bd83ab0dc6022443a946d108652f452484050f2d006685880b1002228f200bd0b10006296a007d0b1001e007a001d4890006037c00b8bad00320f142f983792912009ca368001204a158c167402780d208a402f886d169a0a8c40c81e521c500660df80032912037c00bc2790729000e3f4948900062eb41e2856513a21f2407685f30ade1b04000837910260062001d489003e000c4dd4013802e42c402c8012803351b412c4013927a003e0e1800b0006003c06080af000208845de801902c9003e0078013015e006c013801300ba000c05782210386015401a930b01c602640148ac5164a0f2c0d380d5012e056c10c822f084100a605780f30eba213c00081c317d201a42ff82e8804f0174057801301e61d643bc8003000208840e180c501aa025400d807100aa00d49858047226a01a429a82e90e264782009c00f028100461f3800a801f003c1bd803300d1003e00180af000208840e1801300d2185c084801900221a7c1da921b001e17345a040198082296a009c027008e0ed400983b700cd004e02f823f02c900460d1869e801f0dcc00882948007003c00580af03861cac56b8003002620a43778029007614cc09c80a105d6006435681ac805302b401f80a5053a14ca009cad707a200141e1805f07a20f5c395803b006e09c410d91ef009a2e7a001c3bd001e2b5c395800b03861fcc37a806b07b600a40178013000614ca009c3db0e561bbc35f86c110521fcc56b813901420bac03980130702048c043402f8e561bbc3608ad704b21afc37a88290fe617cc0bb806102fa00bc2998139014201cc5fd84e328da1fa49d68080805f00ec0b682468053072c0b68970801f00bc1e8800b000201ac01480af00861a7c01781250dd6198c16783c307ae003c05083e700de0144609406f80be070c439807d02560b846aa400fa2ce003c2474043805e0ef40e18001006a01a405d82e8805f002c0e1809300de40d402f802f053a336a017c3af008a05dc0e1841f000201ac67e8117028e0cdc14b802f025e010c0f5823c80df070c049800b00de07ac0e3406f8cc6070c051811300de026c02f83af2406019c04f40a38386050404d805f02f21b8204dc281099e3bc2049c00b015e14cc1d28093013608ac0a0409b8cc6026c5a6409f886e026e0a284050281024e5dd80010126045420f8177206a017c1d78db9196e187c12080671a26072a04ac027076a02bc0e181330e8e02da048c14b00a5013602f80012216059c1a38193024a075c026408981123e8a046c4f1042502261e083d106ba017a043c7e900f9020e6f9825d19e501ce01f844515ae418418e805e80cb179c027832680b7064c8f74031806202b2027c41f001500c6a4c8030809b031c38e82f51b8101062fb8069003e02bc032877d0a3e28f452a91491491002e005806880670004a58400f8ed610a2005c05b0016003c019804d07a2045402280dd2162010404e8091017e013a02dc04d0016003c01983d1008a02948588040809b42c4005806b009a01cc05f404d86c601ac1ab800f001600cc8eb4041801e002c0198001147e02fc470400b8106021c00590c30082336c1194041801e1a3c0ee80751fbd002e041804d00020f640208a3f00b60f0ca57800a80b7020c04380411d9a0134007868f12d6284408d808903ba016c7ef40898002157c0284041810e020c026800f0d1e000415190b10082022403a8f6080830f0c0ee8040811325ac20d8a10810f01340434083809a020c043d0b10205020e1e8800f0d1e013c02dd0b100e9013e1a08044809b003c07585cd009e0f440228341009e0134a44800f01d617341e88045000202e451f849b21b6015490d404d83ba01340e4404f86c603ac00785cd0002013c1ab839b092607741ad83c300bd013e0008cfa808300041cd8a2e80671a3c019402d8002072c7fe8043012500461d7805e801f00b400883d7001e0384045402d877a0046008802d0202003c207803115fe1cc425d80550ad25154381402d8022003c2f9804f01e201ac06e90b100aa0dcc034805f09360e8c05f801c80233eec0278b4d085a0452007c00f0022003c1e880011b22123a008c4110059003e0278001091e003c02086b4801f45340089489001e01aa008c04f0022010602d80408023020c247400f891e000409d839b26161a7c00785f70021020e00086b480a7015440a404fa162013a026c3d100020134a39841100a5015e178802e809f2bb402b85f307a20f0c3318ad700d6198c045823b02d60dbc16a804e80af00040ee8a2f00ae)) (q (ReplayFast.packedGroup 4 0x2742124007802e017c002800709e20ef4009800d0fae189c00182f7002900360028017000e0ef431e84f100be0f6c004c0090336000c007835f054e01ea003c00500d6003400b805f00320234276924304a6006c001800706d6052c022806505f23fda00dc005029d001e2769243011a0f74003804f0232000c247807506d6052c042806907ce019430b806d11590066006801700be1ea45b2829111d1003e00a82f7001d005e00b800b06e200040014017800a0c02000c001000a364200ac00502fd003e002800e800f15a4003400f810609a4674400d87a2002e0358005800a017c006800b001e05940018195002a019c17b82e70f52005c7088e0d0c3e384a00bc5b50006065c03484350c7a2f3c2a384eb0e560a9c146401587a2003e002805f016a005400982af001d0056002805f001602d40068015002e003c0348019088215fc000805f091e0d448858a1680330f640c8818b00f20b4401b811906d2016c83d821b0612039417980aa802f001402f80b505e20b84256800f045e1f5c0ce82b917c20a1c03f4015801600343478015001e01e40158068802b002c35888bf21a20014007813500d20f2411787d70459004e1778056800b00140a8800e800b00141b8800e800b00340058005007210d4007808f07ce13ac0af801504f2) (q (ReplayFast.packedGroup 2 0x2413c8382800b000c002800d86e2017a002c005000643340bb8011000e01a414b83d107b638443f88733009e01c4016400187a20002004c00705f2008a003c00500d600141de801700be0f6c003863d09e20022003c007002e05a41ed8005000e0ef401e801700be1ea400a800306d643348b180cf0242) (ReplayFast.packedGroup 0 0x5800100060034008800509e2000c15e814b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32580 : (runProg 6 (evenMask 217) (s32580,get4 s32580 0) p32580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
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
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h82 h84 h86 h88 h96 h98 h104 h106 h108 h116 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32580 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R Z5222 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,Z6408,Z1788,Z1788⟩,⟨(R u63 Z2814 63),(R Z7075 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z185,Z3886,Z185,Z185⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5528 u48 48),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z1959,Z6628,Z1959,Z1959⟩,⟨(R u127 Z3051 127),(R Z7348 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z390,(R Z4751 u84 84),Z390,Z390⟩,⟨Z1315,(R Z5803 u48 48),Z1315,Z1315⟩,⟨(R Z2237 u108 108),(R Z6774 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3241 63),(R Z7575 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z585,Z5016,Z585,Z585⟩,⟨Z1470,Z6072,Z1470,Z1470⟩,⟨(R (R Z2505 u104 104) u108 108),Z6935,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3462,(R Z7687 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3747,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),(R (R Z5254 u48 48) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1823,Z6472,Z1823,Z1823⟩,⟨Z2876,(R Z7115 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z232 65),Z4178,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),Z5612,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2031,Z6660,Z2031,Z2031⟩,⟨Z3095,Z7411,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z449 65),(R Z4872 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z5832 u48 48),Z1341,Z1341⟩,⟨Z2326,(R Z6824 u108 108),Z2326,Z2326⟩,⟨(R u63 Z3266 63),Z7622,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z616 u108 108),(R Z5051 u48 48),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1500,Z6112,Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z6973,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3515,(R (R Z7724 u108 108) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z88,Z3814,Z88,Z88⟩,⟨(R u22 (R u18 Z881 18) 22),(R Z5283 u84 84),(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨Z1893,(R Z6523 u116 116),Z1893,Z1893⟩,⟨(R u113 Z2953 113),(R Z7154 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z288,Z4370,Z288,Z288⟩,⟨Z1236,(R Z5702 u48 48),Z1236,Z1236⟩,⟨Z2095,(R Z6692 u116 116),Z2095,Z2095⟩,⟨(R u127 Z3152 127),(R Z7437 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z491,(R Z4917 u48 48),Z491,Z491⟩,⟨(R Z1388 u95 95),(R Z5871 u48 48),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2370 u42 42) u48 48),(R (R Z6866 u104 104) u116 116),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3324,(R Z7653 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z669,(R Z5072 u84 84),Z669,Z669⟩,⟨(R u96 Z1538 96),(R Z6159 u116 116),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2633 113),(R Z7007 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3585,(R (R Z7798 u104 104) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z158,Z3859,Z158,Z158⟩,⟨Z979,(R Z5312 u84 84),Z979,Z979⟩,⟨(R Z1922 u97 97),(R Z6595 u118 118),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u106 Z3001 106),Z7299,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4506,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1290 18),(R Z5775 u48 48),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z6724 u104 104),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨Z3200,(R Z7470 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),(R Z4962 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1415 u32 32),(R Z6011 u108 108),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2392 106),(R Z6896 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3412,(R (R Z7670 u104 104) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z711,Z5160,Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6283 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R Z7030 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3663,(R (R Z7831 u104 104) u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z742 79),(R Z5227 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,(R Z6432 u108 108),Z1798,Z1798⟩,⟨(R u127 Z2837 127),Z7095,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z191 u84 84),Z3998,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u22 Z1085 22),(R Z5555 u48 48),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1978,(R (R Z6636 u104 104) u108 108),Z1978,Z1978⟩,⟨(R u127 Z3062 127),Z7352,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4776 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1321,(R Z5807 u48 48),Z1321,Z1321⟩,⟨Z2250,Z6778,Z2250,Z2250⟩,⟨(R u127 Z3248 127),(R Z7583 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z591,Z5021,Z591,Z591⟩,⟨Z1480,Z6080,Z1480,Z1480⟩,⟨(R u49 Z2515 49),(R Z6941 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,(R Z7702 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z5269 u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1827,(R Z6487 u118 118),Z1827,Z1827⟩,⟨(R Z2884 u24 24),Z7120,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4202 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),Z5623,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2037,(R Z6668 u118 118),Z2037,Z2037⟩,⟨Z3110,(R Z7421 u118 118),Z3110,Z3110⟩⟩,⟨⟨Z459,Z4881,Z459,Z459⟩,⟨Z1364,(R Z5853 u48 48),Z1364,Z1364⟩,⟨Z2341,Z6831,Z2341,Z2341⟩,⟨(R u127 Z3293 127),(R Z7626 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5055,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1508 22),Z6128,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2542 49),Z6978,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3540,(R Z7728 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,(R (R Z5288 u48 48) u84 84),Z927,Z927⟩,⟨Z1899,Z6532,Z1899,Z1899⟩,⟨Z2961,(R Z7163 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R Z296 u86 86),(R Z4406 u48 48),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1262,Z5707,Z1262,Z1262⟩,⟨(R Z2105 u42 42),Z6700,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3163 127),(R Z7442 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z497,(R Z4923 u84 84),Z497,Z497⟩,⟨(R Z1393 u95 95),Z5959,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2378,(R Z6878 u116 116),Z2378,Z2378⟩,⟨Z3351,(R Z7658 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z690,Z5102,Z690,Z690⟩,⟨(R Z1551 u86 86),Z6167,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2645 u116 116),(R Z7014 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3593,(R Z7812 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z162,Z3864,Z162,Z162⟩,⟨(R u18 Z986 18),(R Z5439 u48 48),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1927,(R Z6603 u104 104),Z1927,Z1927⟩,⟨(R u106 Z3008 106),(R Z7330 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4610,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u18 Z1296 18),Z5780,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2172 106),Z6732,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3216,(R Z7477 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z545 79),Z4967,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1423,(R Z6019 u116 116),Z1423,Z1423⟩,⟨Z2401,Z6900,Z2401,Z2401⟩,⟨Z3418,(R Z7675 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z717,(R Z5183 u48 48),Z717,Z717⟩,⟨(R u98 Z1750 98),Z6292,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2739 113),(R (R Z7034 u116 116) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3680,(R Z7837 u116 116),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),(R Z5237 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R Z6443 u118 118),Z1809,Z1809⟩,⟨(R u127 Z2847 127),(R Z7104 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4066,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z5573 u48 48),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2015,(R (R Z6644 u104 104) u116 116),Z2015,Z2015⟩,⟨Z3080,(R (R Z7381 u104 104) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z415 1),Z4816,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1330,(R Z5812 u48 48),Z1330,Z1330⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6786 u104 104),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u127 Z3253 127),Z7587,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z602,Z5028,Z602,Z602⟩,⟨Z1491,Z6088,Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6959,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,(R Z7712 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3794,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z791 79),(R Z5274 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1837,Z6503,Z1837,Z1837⟩,⟨(R u49 Z2920 49),Z7124,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z262,(R Z4222 u84 84),Z262,Z262⟩,⟨Z1174,(R Z5648 u48 48),Z1174,Z1174⟩,⟨Z2046,(R Z6676 u108 108),Z2046,Z2046⟩,⟨(R (R Z3121 u108 108) u116 116),Z7426,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4894 u48 48),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1371,(R Z5859 u48 48),Z1371,Z1371⟩,⟨Z2345,Z6835,Z2345,Z2345⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7630 u116 116) u118 118),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5061 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1518 22),(R Z6143 u104 104),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6985 u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3566,(R Z7732 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z964 u84 84),(R (R Z5299 u48 48) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1906,Z6579,Z1906,Z1906⟩,⟨(R Z2986 u42 42),(R Z7167 u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z300,Z4450,Z300,Z300⟩,⟨Z1268,(R Z5757 u48 48),Z1268,Z1268⟩,⟨(R u106 Z2110 106),(R Z6708 u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3175,Z7462,Z3175,Z3175⟩⟩,⟨⟨(R u106 Z501 106),(R Z4928 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1398,Z5995,Z1398,Z1398⟩,⟨Z2384,Z6885,Z2384,Z2384⟩,⟨Z3359,(R Z7662 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z695,Z5128,Z695,Z695⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6248,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2667,(R (R Z7019 u104 104) u116 116),Z2667,Z2667⟩,⟨Z3620,(R (R Z7823 u104 104) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z166,Z3874,Z166,Z166⟩,⟨Z1063,(R Z5504 u48 48),Z1063,Z1063⟩,⟨Z1934,(R Z6612 u108 108),Z1934,Z1934⟩,⟨Z3013,(R Z7336 u104 104),Z3013,Z3013⟩⟩,⟨⟨(R Z374 u24 24),(R Z4710 u48 48),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u18 Z1302 18),Z5786,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6741 u104 104),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3226,(R Z7484 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z556 79),Z4981,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1432 96),Z6028,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6921,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3434,(R (R Z7679 u108 108) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z721,(R Z5189 u48 48),Z721,Z721⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z6332 u108 108),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R Z2750 u118 118),(R Z7061 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3689,(R (R (R Z7846 u108 108) u116 116) u118 118),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3742,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),(R Z5245 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u97 97),Z6452,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2855,Z7109,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z221 65),Z4134,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1150 u24 24),(R Z5583 u48 48),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2025 u104 104),(R Z6652 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3091,(R Z7392 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),(R Z4864 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,(R Z5824 u48 48),Z1337,Z1337⟩,⟨Z2295,Z6807,Z2295,Z2295⟩,⟨(R u127 Z3258 127),(R Z7614 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z612,(R Z5043 u48 48),Z612,Z612⟩,⟨(R Z1495 u95 95),(R Z6096 u118 118),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2530 113),Z6967,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,(R (R Z7716 u104 104) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3800,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5279 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z6515 u108 108),Z1871,Z1871⟩,⟨(R u113 Z2943 113),Z7144,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z275,(R Z4242 u84 84),Z275,Z275⟩,⟨(R u88 Z1218 88),(R Z5668 u48 48),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2053,(R (R Z6684 u108 108) u118 118),Z2053,Z2053⟩,⟨(R u63 Z3127 63),(R Z7431 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4901,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1381,(R Z5865 u48 48),Z1381,Z1381⟩,⟨Z2357,(R Z6851 u108 108),Z2357,Z2357⟩,⟨Z3317,(R Z7638 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),(R Z5067 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 Z1529 96),(R Z6151 u108 108),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2597 49),(R Z6990 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3577,(R Z7790 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z969,(R (R Z5308 u48 48) u84 84),Z969,Z969⟩,⟨Z1917,Z6587,Z1917,Z1917⟩,⟨(R Z2991 u42 42),(R Z7171 u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),Z4466,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1285,Z5763,Z1285,Z1285⟩,⟨(R u106 Z2116 106),Z6715,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3195,(R Z7466 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z506,(R Z4934 u84 84),Z506,Z506⟩,⟨Z1408,(R Z6003 u104 104),Z1408,Z1408⟩,⟨Z2388,Z6890,Z2388,Z2388⟩,⟨Z3393,Z7666,Z3393,Z3393⟩⟩,⟨⟨Z703,(R Z5153 u48 48),Z703,Z703⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z6268 u104 104),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2671,(R Z7025 u118 118),Z2671,Z2671⟩,⟨Z3647,(R (R Z7827 u104 104) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z176,Z3879,Z176,Z176⟩,⟨(R Z1071 u86 86),Z5515,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1944,(R Z6620 u116 116),Z1944,Z1944⟩,⟨(R u63 Z3037 63),(R Z7341 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4742,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u18 Z1306 18),(R Z5792 u48 48),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2197,Z6764,Z2197,Z2197⟩,⟨(R u63 Z3233 63),Z7567,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z576,Z4989,Z576,Z576⟩,⟨(R Z1444 u84 84),Z6044,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6930 u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3452,(R Z7683 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z727 15),(R Z5212 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,(R Z6343 u118 118),Z1770,Z1770⟩,⟨(R u22 Z2769 22),Z7069,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3694,(R Z7851 u118 118),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3704,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z737 15),(R Z5223 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1789,Z6416,Z1789,Z1789⟩,⟨(R u63 Z2815 63),(R Z7077 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z188 u84 84),(R Z3959 u48 48),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z5547 u48 48),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R u98 Z1968 98),(R Z6631 u104 104),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u127 Z3056 127),Z7349,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4764 u48 48),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1317,Z5804,Z1317,Z1317⟩,⟨(R Z2238 u108 108),Z6775,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3242 63),(R Z7576 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z588,(R Z5017 u48 48),Z588,Z588⟩,⟨Z1471,(R Z6075 u104 104),Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z6937,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3463,(R Z7698 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R Z5256 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1824,(R Z6476 u108 108),Z1824,Z1824⟩,⟨(R Z2881 u24 24),(R Z7116 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z233 65),Z4182,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R Z5613 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2033,(R Z6663 u116 116),Z2033,Z2033⟩,⟨Z3096,Z7412,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z450 65),Z4874,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R Z5833 u48 48),Z1343,Z1343⟩,⟨Z2329,(R Z6826 u116 116),Z2329,Z2329⟩,⟨(R u63 Z3269 63),(R Z7623 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z617 u108 108),(R Z5052 u48 48),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u22 Z1505 22),Z6120,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2538 113),Z6974,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3531,(R (R Z7725 u108 108) u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z5284 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1894,(R Z6524 u116 116),Z1894,Z1894⟩,⟨(R u113 Z2955 113),(R (R Z7155 u104 104) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z291,Z4374,Z291,Z291⟩,⟨Z1238,(R Z5703 u48 48),Z1238,Z1238⟩,⟨Z2096,(R Z6695 u118 118),Z2096,Z2096⟩,⟨(R u127 Z3153 127),(R Z7439 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4918,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1389 u95 95),Z5872,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2371 u42 42) u48 48),(R (R Z6867 u104 104) u118 118),(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨Z3325,(R Z7655 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z671,Z5088,Z671,Z671⟩,⟨(R u96 Z1539 96),(R Z6160 u116 116),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2634 113),(R Z7011 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3586,(R (R Z7800 u104 104) u116 116),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,⟨Z980,Z5421,Z980,Z980⟩,⟨(R Z1923 u97 97),(R Z6596 u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u106 Z3003 106),(R Z7304 u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4510,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1291,Z5776,Z1291,Z1291⟩,⟨(R u106 Z2169 106),(R Z6726 u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3201,(R (R Z7471 u104 104) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z539 79),Z4963,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1418,(R Z6012 u108 108),Z1418,Z1418⟩,⟨(R u106 Z2393 106),Z6897,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3413,(R (R Z7671 u104 104) u118 118),Z3413,Z3413⟩⟩,⟨⟨Z712,(R Z5161 u48 48),Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6284 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7031 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3665,(R (R Z7832 u104 104) u118 118),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z743 79),(R (R Z5231 u48 48) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,Z6435,Z1799,Z1799⟩,⟨(R u127 Z2840 127),Z7096,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4034 u48 48),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u22 Z1086 22),Z5556,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1983,(R Z6639 u104 104),Z1983,Z1983⟩,⟨(R u127 Z3063 127),(R (R Z7378 u104 104) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R (R Z4780 u48 48) u84 84),Z406,Z406⟩,⟨Z1324,Z5808,Z1324,Z1324⟩,⟨Z2251,Z6781,Z2251,Z2251⟩,⟨(R u127 Z3249 127),Z7584,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z593,(R Z5025 u48 48),Z593,Z593⟩,⟨Z1481,(R Z6083 u108 108),Z1481,Z1481⟩,⟨(R u49 Z2516 49),(R Z6943 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3489,(R Z7703 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R Z5271 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1828,(R Z6488 u118 118),Z1828,Z1828⟩,⟨(R Z2885 u24 24),(R Z7121 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z244,(R Z4206 u84 84),Z244,Z244⟩,⟨Z1167,(R Z5639 u48 48),Z1167,Z1167⟩,⟨Z2040,Z6671,Z2040,Z2040⟩,⟨(R (R Z3118 u108 108) u116 116),Z7422,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z471,(R Z4890 u48 48),Z471,Z471⟩,⟨Z1366,Z5855,Z1366,Z1366⟩,⟨Z2342,(R Z6832 u104 104),Z2342,Z2342⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7627 u116 116),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5056,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1509 22),Z6136,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2543 49),(R Z6979 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3542,Z7729,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,(R Z5289 u84 84),Z934,Z934⟩,⟨Z1900,Z6572,Z1900,Z1900⟩,⟨Z2965,(R (R Z7164 u108 108) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z297 u86 86),Z4410,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1264,Z5753,Z1264,Z1264⟩,⟨(R Z2107 u42 42),(R (R Z6703 u116 116) u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3164 127),Z7453,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4924 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1394,Z5960,Z1394,Z1394⟩,⟨(R u106 Z2379 106),(R (R Z6881 u116 116) u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3352,Z7659,Z3352,Z3352⟩⟩,⟨⟨Z691,Z5105,Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6168,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2664,(R Z7016 u104 104),Z2664,Z2664⟩,⟨Z3594,(R (R Z7815 u116 116) u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,⟨(R Z995 u24 24),(R Z5469 u48 48),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1928,(R Z6604 u104 104),Z1928,Z1928⟩,⟨Z3009,Z7331,Z3009,Z3009⟩⟩,⟨⟨Z349,(R Z4634 u48 48),Z349,Z349⟩,⟨(R u18 Z1297 18),(R Z5783 u48 48),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6733,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3222,(R (R Z7480 u108 108) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z550 79),Z4969,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1426 96),(R Z6020 u116 116),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6917,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,(R Z7676 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z718,Z5185,Z718,Z718⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6304,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 Z2743 113),(R Z7035 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3683,(R Z7841 u116 116),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R Z5238 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,(R Z6444 u118 118),Z1810,Z1810⟩,⟨(R u127 Z2849 127),(R Z7105 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4070,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1096 22),(R Z5577 u48 48),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2016,(R (R Z6647 u104 104) u118 118),Z2016,Z2016⟩,⟨Z3085,(R Z7386 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z426 1),Z4820,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1333,(R Z5813 u48 48),Z1333,Z1333⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6788 u108 108),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u127 Z3254 127),Z7604,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z603,Z5030,Z603,Z603⟩,⟨Z1492,(R Z6091 u116 116),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6960,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,(R (R Z7713 u104 104) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3795,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z5275 u84 84),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1838,(R Z6507 u104 104),Z1838,Z1838⟩,⟨(R u49 Z2921 49),(R Z7125 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4230 u84 84),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1181 u95 95),(R Z5649 u48 48),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2049,(R (R Z6679 u108 108) u116 116),Z2049,Z2049⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7427 u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4898 u48 48),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1375,Z5860,Z1375,Z1375⟩,⟨Z2347,(R Z6836 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3298 127),(R Z7631 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5063 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1519,(R Z6144 u104 104),Z1519,Z1519⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6987 u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3572,(R (R Z7777 u104 104) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z965 u84 84),(R Z5301 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1911,Z6580,Z1911,Z1911⟩,⟨(R Z2988 u42 42),(R Z7168 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4454 u48 48),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z5758,Z1280,Z1280⟩,⟨(R u106 Z2112 106),(R Z6711 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3177,(R Z7463 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z502,(R Z4929 u84 84),Z502,Z502⟩,⟨Z1402,Z5996,Z1402,Z1402⟩,⟨(R u106 Z2385 106),Z6886,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3375,Z7663,Z3375,Z3375⟩⟩,⟨⟨Z696,(R Z5134 u48 48),Z696,Z696⟩,⟨(R u96 Z1644 96),Z6252,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2668,(R (R Z7020 u104 104) u118 118),Z2668,Z2668⟩,⟨Z3642,(R (R (R Z7824 u104 104) u108 108) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z167,Z3875,Z167,Z167⟩,⟨Z1065,(R Z5505 u48 48),Z1065,Z1065⟩,⟨Z1938,Z6615,Z1938,Z1938⟩,⟨Z3018,(R Z7338 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z376 u24 24),(R Z4714 u48 48),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u18 Z1303 18),Z5787,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6745 u116 116),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z3227 u118 118),Z7485,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4982,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1433 96),Z6031,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6926,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3437,(R (R Z7680 u108 108) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z722,Z5190,Z722,Z722⟩,⟨(R u106 (R u98 Z1758 98) 106),Z6336,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2755,(R Z7065 u116 116),Z2755,Z2755⟩,⟨Z3690,(R (R Z7847 u108 108) u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3743,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R Z5248 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1815 u97 97),Z6460,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2859,(R Z7111 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),Z4138,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1151 u24 24),Z5585,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2027 u104 104),(R Z6655 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3092,(R (R Z7395 u116 116) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z441 65),Z4865,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1338 u82 82),Z5825,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2300,Z6817,Z2300,Z2300⟩,⟨(R u127 Z3260 127),(R (R Z7615 u104 104) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z5047 u48 48),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1496 u95 95),Z6099,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2531 113),(R Z6968 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3506,(R Z7717 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5280 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,(R Z6516 u108 108),Z1873,Z1873⟩,⟨(R u113 Z2946 113),(R Z7149 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z277,(R Z4246 u84 84),Z277,Z277⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5671,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2054 u48 48),(R Z6687 u108 108),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u63 Z3128 63),(R Z7432 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z486,Z4903,Z486,Z486⟩,⟨Z1382,Z5868,Z1382,Z1382⟩,⟨Z2358,(R Z6854 u118 118),Z2358,Z2358⟩,⟨Z3318,(R Z7640 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5069 u48 48) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 Z1530 96),(R Z6152 u108 108),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2598 49),Z6991,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R (R Z7794 u116 116) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3849,Z139,Z139⟩,⟨(R u18 Z972 18),(R (R Z5309 u48 48) u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1918 u97 97),Z6588,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u106 Z2994 106),(R Z7172 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4478,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1286,(R Z5764 u48 48),Z1286,Z1286⟩,⟨(R u106 Z2119 106),Z6716,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3196,Z7467,Z3196,Z3196⟩⟩,⟨⟨Z512,(R Z4935 u84 84),Z512,Z512⟩,⟨Z1409,(R Z6004 u104 104),Z1409,Z1409⟩,⟨Z2389,Z6892,Z2389,Z2389⟩,⟨Z3395,(R Z7667 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z705,Z5154,Z705,Z705⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6272,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2672,(R Z7027 u108 108),Z2672,Z2672⟩,⟨Z3649,(R (R Z7828 u104 104) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z178,Z3880,Z178,Z178⟩,⟨(R Z1072 u86 86),(R Z5517 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1948,(R Z6623 u118 118),Z1948,Z1948⟩,⟨(R u127 Z3045 127),Z7342,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z380,Z4743,Z380,Z380⟩,⟨Z1307,Z5793,Z1307,Z1307⟩,⟨Z2212,Z6767,Z2212,Z2212⟩,⟨(R u63 Z3234 63),(R Z7571 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z579,(R Z4998 u48 48),Z579,Z579⟩,⟨Z1447,Z6052,Z1447,Z1447⟩,⟨(R (R Z2502 u104 104) u108 108),Z6931,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3455,Z7684,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z728 15),(R Z5214 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1782,(R Z6344 u118 118),Z1782,Z1782⟩,⟨(R u22 Z2773 22),Z7070,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3697,(R (R Z7852 u116 116) u118 118),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3706,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z738 15),(R Z5225 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1796,(R Z6424 u104 104),Z1796,Z1796⟩,⟨(R u63 Z2826 63),(R Z7080 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z189,(R Z3982 u84 84),Z189,Z189⟩,⟨(R u22 (R u18 Z1083 18) 22),Z5548,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6632 u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z3057 127),(R Z7350 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4774 u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1318,Z5805,Z1318,Z1318⟩,⟨(R Z2240 u108 108),(R Z6776 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3244 63),Z7577,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z589,Z5018,Z589,Z589⟩,⟨Z1478,(R Z6076 u104 104),Z1478,Z1478⟩,⟨(R u49 Z2511 49),Z6938,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3464,(R Z7700 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3763,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z785 79),(R Z5257 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1825,Z6480,Z1825,Z1825⟩,⟨(R Z2882 u24 24),Z7117,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),Z4186,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),Z5614,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2034,(R Z6664 u116 116),Z2034,Z2034⟩,⟨Z3097,(R Z7416 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z452 65),Z4877,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R Z5834 u48 48),Z1356,Z1356⟩,⟨Z2338,(R Z6827 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3291 127),(R (R Z7624 u108 108) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z618,(R Z5053 u48 48),Z618,Z618⟩,⟨Z1506,Z6124,Z1506,Z1506⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6975 u104 104),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3536,(R Z7726 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z917,(R Z5286 u84 84),Z917,Z917⟩,⟨Z1896,(R Z6527 u118 118),Z1896,Z1896⟩,⟨(R u113 Z2956 113),(R (R Z7156 u104 104) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4398,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1259 u17 17),(R Z5704 u48 48),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2102,(R Z6696 u118 118),Z2102,Z2102⟩,⟨(R u127 Z3154 127),Z7440,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4920,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1390 u95 95),Z5955,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2372 u48 48),(R (R Z6875 u108 108) u116 116),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3327,Z7656,Z3327,Z3327⟩⟩,⟨⟨Z688,(R Z5098 u48 48),Z688,Z688⟩,⟨(R u96 Z1542 96),(R Z6163 u118 118),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2635 113),Z7012,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,(R (R Z7809 u108 108) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z160,Z3862,Z160,Z160⟩,⟨(R u18 Z984 18),(R Z5427 u48 48),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1924,Z6599,Z1924,Z1924⟩,⟨(R u106 Z3005 106),(R Z7305 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4574 u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1292,Z5777,Z1292,Z1292⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z6728 u116 116),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3203,(R (R Z7472 u104 104) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z543 79),Z4964,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1420 u32 32),Z6015,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2394,(R Z6898 u116 116),Z2394,Z2394⟩,⟨Z3415,(R Z7672 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z714,(R Z5168 u48 48),Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6287 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7032 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3666,(R Z7833 u108 108),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z744 79),(R Z5232 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,Z6436,Z1800,Z1800⟩,⟨(R u127 Z2841 127),(R Z7100 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z193 u84 84),Z4050,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u22 (R u18 Z1093 18) 22),Z5558,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2001,(R Z6640 u104 104),Z2001,Z2001⟩,⟨Z3068,(R Z7379 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z411 1),Z4799,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1326,Z5810,Z1326,Z1326⟩,⟨Z2252,Z6782,Z2252,Z2252⟩,⟨(R u127 Z3250 127),(R Z7585 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z594,Z5026,Z594,Z594⟩,⟨Z1482,(R Z6084 u108 108),Z1482,Z1482⟩,⟨(R u49 Z2518 49),(R Z6944 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,Z7704,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3773,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z789 79),(R Z5272 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1835,Z6492,Z1835,Z1835⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z7122,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z247,(R Z4214 u84 84),Z247,Z247⟩,⟨Z1168,(R Z5643 u48 48),Z1168,Z1168⟩,⟨Z2042,Z6672,Z2042,Z2042⟩,⟨(R Z3119 u116 116),Z7423,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z473,Z4891,Z473,Z473⟩,⟨Z1369,(R Z5857 u48 48),Z1369,Z1369⟩,⟨Z2343,Z6833,Z2343,Z2343⟩,⟨(R u127 Z3295 127),(R Z7628 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z643,(R Z5058 u84 84),Z643,Z643⟩,⟨Z1510,Z6139,Z1510,Z1510⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6980 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3553,(R (R Z7730 u116 116) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z940 u17 17),(R Z5290 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1901,(R Z6575 u104 104),Z1901,Z1901⟩,⟨Z2966,(R (R Z7165 u108 108) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R Z298 u86 86),Z4418,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1265,Z5755,Z1265,Z1265⟩,⟨(R Z2108 u42 42),(R (R Z6704 u116 116) u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3165 127),(R Z7459 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z499,(R Z4925 u84 84),Z499,Z499⟩,⟨Z1396,Z5968,Z1396,Z1396⟩,⟨(R u106 Z2380 106),(R Z6882 u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3355,(R Z7660 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z692,(R Z5111 u48 48),Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6236,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R (R Z7017 u104 104) u108 108),Z2665,Z2665⟩,⟨Z3596,(R Z7817 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,⟨Z1023,Z5470,Z1023,Z1023⟩,⟨Z1932,Z6608,Z1932,Z1932⟩,⟨(R u106 Z3010 106),Z7332,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z353,(R Z4678 u48 48),Z353,Z353⟩,⟨Z1298,(R Z5784 u48 48),Z1298,Z1298⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6736,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R Z3224 u118 118),(R (R Z7481 u108 108) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4975 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1427 96),(R Z6023 u118 118),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6919,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3432,Z7677,Z3432,Z3432⟩⟩,⟨⟨Z719,(R Z5187 u48 48),Z719,Z719⟩,⟨(R u106 (R u98 Z1753 98) 106),Z6316,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 Z2744 113),(R Z7036 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3686,(R Z7842 u118 118),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R Z5239 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u97 97),Z6447,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u127 Z2850 127),Z7106,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4106 u48 48),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5581 u48 48),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2019,(R (R Z6648 u104 104) u118 118),Z2019,Z2019⟩,⟨Z3086,(R (R Z7389 u108 108) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R Z4822 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1335 u82 82),Z5814,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2266 u42 42),(R Z6790 u116 116),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3255 127),Z7611,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z605,(R Z5032 u48 48),Z605,Z605⟩,⟨Z1493,(R Z6092 u116 116),Z1493,Z1493⟩,⟨(R u113 Z2527 113),(R Z6964 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,(R Z7714 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3797,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z793 79),(R Z5276 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u98 Z1848 98),(R Z6508 u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2932 49),(R Z7126 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4234 u84 84),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5650,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z2051 u48 48),(R (R Z6680 u108 108) u116 116),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7429 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4899 u48 48),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1376,(R Z5863 u48 48),Z1376,Z1376⟩,⟨Z2348,(R Z6837 u118 118),Z2348,Z2348⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7632 u118 118),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5064 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u22 Z1520 22),Z6147,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6988,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3574,(R (R Z7780 u104 104) u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z966 u84 84),(R (R Z5303 u48 48) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1912,(R Z6583 u108 108),Z1912,Z1912⟩,⟨(R Z2989 u42 42),Z7169,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z4458,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1282,Z5760,Z1282,Z1282⟩,⟨(R u106 Z2113 106),(R Z6712 u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3191,Z7464,Z3191,Z3191⟩⟩,⟨⟨(R u106 Z503 106),(R Z4932 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1403,Z5999,Z1403,Z1403⟩,⟨(R u106 Z2386 106),Z6888,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3378,(R Z7664 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z697,Z5136,Z697,Z697⟩,⟨(R u96 Z1645 96),Z6260,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2669,(R Z7021 u104 104),Z2669,Z2669⟩,⟨Z3644,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z172,Z3877,Z172,Z172⟩,⟨Z1069,Z5506,Z1069,Z1069⟩,⟨Z1939,Z6616,Z1939,Z1939⟩,⟨(R u63 Z3024 63),Z7339,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4718 u48 48),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1304,Z5790,Z1304,Z1304⟩,⟨Z2189,(R Z6746 u118 118),Z2189,Z2189⟩,⟨(R Z3228 u118 118),(R (R Z7486 u116 116) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z562,(R Z4987 u48 48),Z562,Z562⟩,⟨Z1436,Z6032,Z1436,Z1436⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6927 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3439,(R Z7681 u108 108),Z3439,Z3439⟩⟩,⟨⟨Z723,Z5192,Z723,Z723⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z6339 u116 116),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2767,(R Z7066 u118 118),Z2767,Z2767⟩,⟨Z3691,(R (R Z7848 u108 108) u118 118),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3745,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z5249 u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1817 u97 97),Z6464,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2860,(R Z7113 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z226 65),Z4142,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R Z5594 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2028 u104 104),(R Z6656 u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3093,(R Z7396 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),Z4866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1339 u82 82),Z5826,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2319,Z6818,Z2319,Z2319⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7616 u104 104) u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z614 u108 108),Z5049,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1497 u95 95),Z6100,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2533 113),Z6970,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3508,(R Z7718 u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3811,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5281 u48 48) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1880,Z6519,Z1880,Z1880⟩,⟨(R u113 Z2947 113),Z7151,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z282,(R Z4250 u84 84),Z282,Z282⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5676 u48 48),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2055 u48 48),(R Z6688 u108 108),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u63 Z3140 63),Z7433,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z488,(R Z4904 u84 84),Z488,Z488⟩,⟨Z1383,(R Z5869 u48 48),Z1383,Z1383⟩,⟨Z2368,(R Z6860 u116 116),Z2368,Z2368⟩,⟨Z3320,(R Z7641 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),(R Z5070 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1532,Z6155,Z1532,Z1532⟩,⟨(R u49 Z2610 49),(R Z7002 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3579,(R Z7795 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R u18 Z973 18),(R Z5310 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1919 u97 97),(R Z6591 u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u106 Z2997 106),Z7295,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4498 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1287,Z5765,Z1287,Z1287⟩,⟨Z2121,Z6719,Z2121,Z2121⟩,⟨Z3197,(R Z7468 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),(R Z4936 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1410,Z6007,Z1410,Z1410⟩,⟨Z2390,(R Z6894 u104 104),Z2390,Z2390⟩,⟨Z3397,(R (R Z7668 u104 104) u108 108),Z3397,Z3397⟩⟩,⟨⟨Z706,Z5155,Z706,Z706⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z6276 u108 108),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2673,(R (R Z7028 u108 108) u116 116),Z2673,Z2673⟩,⟨Z3651,(R Z7829 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z180,Z3881,Z180,Z180⟩,⟨(R Z1074 u86 86),Z5520,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u98 Z1955 98),(R Z6624 u118 118),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u127 Z3049 127),Z7344,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4747 u48 48),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u18 Z1308 18),Z5794,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2235,Z6768,Z2235,Z2235⟩,⟨(R u63 Z3235 63),(R Z7573 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z580,Z4999,Z580,Z580⟩,⟨Z1468,Z6056,Z1468,Z1468⟩,⟨(R Z2503 u108 108),Z6933,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3456,(R (R Z7685 u116 116) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5218 u48 48) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,Z6348,Z1786,Z1786⟩,⟨Z2774,Z7071,Z2774,Z2774⟩,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z741 15),(R Z5226 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1797,Z6428,Z1797,Z1797⟩,⟨(R u127 Z2834 127),Z7081,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3994,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u22 Z1084 22),Z5550,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1977,(R (R Z6635 u104 104) u108 108),Z1977,Z1977⟩,⟨(R u127 Z3061 127),(R Z7351 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4775 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1320,Z5806,Z1320,Z1320⟩,⟨Z2241,(R Z6777 u118 118),Z2241,Z2241⟩,⟨(R u63 Z3247 63),(R Z7581 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z590,Z5019,Z590,Z590⟩,⟨Z1479,Z6079,Z1479,Z1479⟩,⟨(R u49 Z2514 49),(R Z6939 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,Z7701,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨(R u79 Z786 79),(R Z5268 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1826,(R Z6484 u116 116),Z1826,Z1826⟩,⟨(R Z2883 u24 24),Z7119,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4198 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),(R Z5621 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2036,(R Z6667 u118 118),Z2036,Z2036⟩,⟨Z3101,Z7419,Z3101,Z3101⟩⟩,⟨⟨Z455,(R Z4879 u48 48),Z455,Z455⟩,⟨Z1363,Z5835,Z1363,Z1363⟩,⟨Z2339,Z6830,Z2339,Z2339⟩,⟨(R u127 Z3292 127),(R (R Z7625 u108 108) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5054,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1507,Z6127,Z1507,Z1507⟩,⟨Z2541,(R Z6977 u108 108),Z2541,Z2541⟩,⟨Z3538,(R Z7727 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z922,(R Z5287 u84 84),Z922,Z922⟩,⟨Z1897,Z6531,Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R Z7157 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z295,Z4402,Z295,Z295⟩,⟨(R Z1260 u17 17),Z5705,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2104 u42 42),Z6699,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3162 127),(R Z7441 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z496,(R Z4922 u84 84),Z496,Z496⟩,⟨(R Z1392 u95 95),Z5956,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u106 Z2375 106),(R (R Z6876 u108 108) u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3328,(R Z7657 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z689,Z5100,Z689,Z689⟩,⟨Z1545,(R Z6164 u118 118),Z1545,Z1545⟩,⟨(R u113 Z2636 113),(R Z7013 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,(R (R Z7810 u108 108) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R u18 Z985 18),Z5430,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1926,Z6600,Z1926,Z1926⟩,⟨(R u106 Z3007 106),(R Z7325 u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4606 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u18 Z1293 18),(R Z5779 u48 48),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z6729 u118 118),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3210,(R Z7473 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z544 79),Z4966,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1421 96),Z6016,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2398,(R Z6899 u118 118),Z2398,Z2398⟩,⟨Z3417,(R Z7673 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z715,(R Z5179 u48 48),Z715,Z715⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z6288 u118 118),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 Z2738 113),Z7033,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3677,(R (R Z7834 u108 108) u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3727,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z746 79),(R Z5234 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z6440 u116 116),Z1808,Z1808⟩,⟨(R u127 Z2846 127),(R Z7102 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z194,(R Z4054 u84 84),Z194,Z194⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5562 u48 48),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2002,(R (R Z6643 u104 104) u116 116),Z2002,Z2002⟩,⟨Z3071,(R (R Z7380 u104 104) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,(R Z5811 u48 48),Z1327,Z1327⟩,⟨Z2262,Z6785,Z2262,Z2262⟩,⟨(R u127 Z3251 127),(R Z7586 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z599,Z5027,Z599,Z599⟩,⟨Z1490,Z6087,Z1490,Z1490⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6945,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3493,(R Z7705 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z5273 u48 48) u84 84),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1836,Z6500,Z1836,Z1836⟩,⟨Z2912,(R Z7123 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u22 Z261 22),(R Z4218 u84 84),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1171,(R Z5647 u48 48),Z1171,Z1171⟩,⟨Z2043,(R Z6675 u108 108),Z2043,Z2043⟩,⟨(R Z3120 u108 108),Z7425,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z476,Z4892,Z476,Z476⟩,⟨Z1370,(R Z5858 u48 48),Z1370,Z1370⟩,⟨Z2344,(R Z6834 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3296 127),Z7629,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5059 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1517 22),Z6140,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2546 49),Z6981,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3560,(R Z7731 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z941 u17 17),(R Z5291 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1905,(R Z6576 u104 104),Z1905,Z1905⟩,⟨Z2978,(R Z7166 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R Z299 u86 86),Z4422,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1267,Z5756,Z1267,Z1267⟩,⟨Z2109,(R Z6707 u116 116),Z2109,Z2109⟩,⟨(R u127 Z3166 127),(R Z7461 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4927 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1397,Z5984,Z1397,Z1397⟩,⟨(R u106 Z2381 106),(R Z6883 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3357,Z7661,Z3357,Z3357⟩⟩,⟨⟨Z694,Z5125,Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6244,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2666,(R Z7018 u104 104),Z2666,Z2666⟩,⟨Z3613,(R (R Z7818 u104 104) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z165,Z3873,Z165,Z165⟩,⟨(R u22 Z1025 22),Z5479,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1933,(R Z6611 u108 108),Z1933,Z1933⟩,⟨(R u106 Z3011 106),Z7335,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z366,(R Z4694 u48 48),Z366,Z366⟩,⟨(R u18 Z1299 18),(R Z5785 u48 48),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u106 Z2181 106),Z6737,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3225 u118 118),(R Z7482 u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4976,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1430,Z6027,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6920,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3433,(R Z7678 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z720,(R Z5188 u48 48),Z720,Z720⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z6323 u104 104),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u113 Z2745 113),Z7057,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3688,(R (R Z7843 u108 108) u116 116),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R (R Z5243 u48 48) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u97 97),Z6448,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u127 Z2852 127),Z7107,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4122 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,(R Z5582 u48 48),Z1129,Z1129⟩,⟨(R Z2024 u104 104),(R Z6651 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3087,(R (R Z7390 u108 108) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z437 65),Z4825,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1336 u82 82),Z5816,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6791 u118 118),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u127 Z3257 127),(R (R Z7613 u104 104) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z608,Z5033,Z608,Z608⟩,⟨(R Z1494 u95 95),(R Z6095 u118 118),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2529 113),(R Z6966 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3500,(R (R Z7715 u104 104) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z5277 u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6512,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2940 113),Z7127,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z269,(R (R Z4238 u48 48) u84 84),Z269,Z269⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5652,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2052 u48 48),(R (R Z6683 u108 108) u118 118),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3124,Z7430,Z3124,Z3124⟩⟩,⟨⟨(R Z484 u42 42),(R Z4900 u48 48),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1377,(R Z5864 u48 48),Z1377,Z1377⟩,⟨Z2356,Z6838,Z2356,Z2356⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7636 u104 104),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5065 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1527 96),Z6148,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2594,(R Z6989 u116 116),Z2594,Z2594⟩,⟨Z3575,(R (R Z7788 u108 108) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z967 u84 84),(R (R Z5307 u48 48) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1913,(R Z6584 u108 108),Z1913,Z1913⟩,⟨(R Z2990 u42 42),(R (R Z7170 u116 116) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z4462,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1283,Z5762,Z1283,Z1283⟩,⟨(R u106 Z2115 106),Z6713,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3194,(R Z7465 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4933 u48 48) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1404,Z6000,Z1404,Z1404⟩,⟨(R u106 Z2387 106),Z6889,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3392,(R Z7665 u118 118),Z3392,Z3392⟩⟩,⟨⟨Z702,Z5151,Z702,Z702⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6264,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2670,(R Z7024 u116 116),Z2670,Z2670⟩,⟨Z3645,(R (R Z7826 u104 104) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z174,Z3878,Z174,Z174⟩,⟨(R Z1070 u86 86),Z5511,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1940,(R Z6619 u116 116),Z1940,Z1940⟩,⟨(R u63 Z3025 63),(R Z7340 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4726,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u18 Z1305 18),Z5791,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2191,Z6747,Z2191,Z2191⟩,⟨(R Z3229 u118 118),(R Z7488 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z565,Z4988,Z565,Z565⟩,⟨(R u96 Z1439 96),Z6040,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6929 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3445,(R Z7682 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z726 15),(R Z5208 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R Z6340 u116 116),Z1765,Z1765⟩,⟨(R u22 Z2768 22),Z7067,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3692,(R Z7850 u116 116),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3746,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z5250 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,(R Z6468 u104 104),Z1818,Z1818⟩,⟨Z2871,Z7114,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z227 65),(R Z4174 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),Z5596,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2029,Z6659,Z2029,Z2029⟩,⟨Z3094,(R Z7397 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),Z4870,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1340 u82 82),(R Z5828 u48 48),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2321,(R Z6822 u104 104),Z2321,Z2321⟩,⟨(R u63 Z3265 63),(R Z7617 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z615 u108 108),Z5050,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1499 u95 95),Z6108,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2534 113),Z6971,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3512,(R Z7723 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3813,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u22 (R u18 Z875 18) 22),(R Z5282 u84 84),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1892,Z6520,Z1892,Z1892⟩,⟨(R u113 Z2952 113),(R (R Z7153 u104 104) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z284,(R Z4354 u48 48),Z284,Z284⟩,⟨Z1235,(R Z5694 u48 48),Z1235,Z1235⟩,⟨Z2083,(R Z6691 u116 116),Z2083,Z2083⟩,⟨(R u127 Z3151 127),Z7436,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4909,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1387,(R Z5870 u48 48),Z1387,Z1387⟩,⟨(R (R Z2369 u42 42) u48 48),(R (R Z6864 u104 104) u108 108),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3321,Z7642,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z660 79),(R Z5071 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,Z6156,Z1536,Z1536⟩,⟨(R u113 Z2632 113),(R Z7006 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3582,(R Z7796 u118 118),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z146,Z3858,Z146,Z146⟩,⟨(R u18 Z974 18),(R Z5311 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1920 u97 97),(R Z6592 u116 116),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2998,Z7296,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z335 79),Z4502,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1288,Z5774,Z1288,Z1288⟩,⟨(R Z2135 u97 97),Z6720,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3199,(R (R Z7469 u104 104) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z519 15),Z4952,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,Z6008,Z1414,Z1414⟩,⟨(R u106 Z2391 106),Z6895,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3399,(R Z7669 u104 104),Z3399,Z3399⟩⟩,⟨⟨Z708,Z5156,Z708,Z708⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6280,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2700,(R (R Z7029 u108 108) u118 118),Z2700,Z2700⟩,⟨Z3661,(R (R (R Z7830 u104 104) u116 116) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z182,Z3882,Z182,Z182⟩,⟨Z1075,Z5522,Z1075,Z1075⟩,⟨(R u98 Z1957 98),Z6627,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u127 Z3050 127),(R Z7346 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4748,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1311,Z5802,Z1311,Z1311⟩,⟨(R Z2236 u108 108),(R Z6772 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3238 63),Z7574,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z581,Z5000,Z581,Z581⟩,⟨Z1469,Z6068,Z1469,Z1469⟩,⟨(R Z2504 u104 104),Z6934,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3458,(R Z7686 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z731 15),(R Z5220 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1787,Z6404,Z1787,Z1787⟩,⟨Z2806,Z7074,Z2806,Z2806⟩,Z3701⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32580 ok32580)
