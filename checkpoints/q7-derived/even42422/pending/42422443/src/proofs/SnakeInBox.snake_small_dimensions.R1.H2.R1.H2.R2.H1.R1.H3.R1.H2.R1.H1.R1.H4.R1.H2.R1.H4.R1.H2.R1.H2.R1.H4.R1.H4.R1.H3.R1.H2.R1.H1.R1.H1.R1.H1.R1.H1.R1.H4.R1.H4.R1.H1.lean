import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s13005 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11945934898) (lf 90119) (lf 90119)) (lf 114912858300615) (lf 16980599003) (lf 8265123215508996046876)) (node (node (lf 990895282853224602) (lf 134154512400466) (lf 990895282853224602) (lf 990895282853224602)) (lf 1761367) (lf 3219847) (lf 116555749425204)) (node (lf 32439284441139) (lf 1153045214564942032) (lf 3457393) (lf 122607492284436)) (node (lf 565315) (lf 7584211047) (lf 138546786926616) (lf 4563566604))) (node (node (node (lf 5301723143) (lf 114361557975096) (lf 5301723143) (lf 5301723143)) (lf 62127843418185) (lf 139105067180221) (lf 1008908577555300392)) (node (lf 1826967) (lf 9224371956933029609626) (lf 3359007) (lf 8265069196502723313736)) (node (lf 101717107957927) (lf 7852564549) (lf 79167521751056) (lf 1004413779524010034)) (node (lf 117661570236615) (lf 16577880243) (lf 116555749425176) (lf 114354578554892))) (node (node (node (lf 5570207763) (lf 9002947960054632546364) (lf 5570207763) (lf 5570207763)) (lf 123159329751184) (lf 1056891) (lf 113257214492712)) (node (lf 319523) (lf 53332555702301) (lf 3522881) (lf 1135024762163740748)) (node (lf 66524279119897) (lf 66528037642313) (lf 1116971880478474256) (lf 134155384815684)) (node (lf 15570903238) (lf 8121147447) (lf 1134992876326158364) (lf 936846584397053972))) (node (node (node (lf 6107144219) (lf 14764703812) (lf 6107144219) (lf 6107144219)) (lf 1744981) (lf 8658067577) (lf 1135043453861691432)) (node (lf 15772115115) (lf 1135030266232471708) (lf 3391835) (lf 9298167936022699835476)) (node (lf 1548349) (lf 15906726059) (lf 1134986279256981520) (lf 120952453234696)) (node (lf 59928551710789) (lf 141303956283625) (lf 9298059818845317169180) (lf 14093533204)))) (node (node (node (node (lf 40133852274697) (lf 7674692312553558081592) (lf 40133852274697) (lf 40133852274697)) (lf 8781650092016033906830) (lf 16846250203) (lf 1116978477548830748)) (node (node (lf 270359) (lf 129757942218856) (lf 270359) (lf 270359)) (lf 118211661586583) (lf 3326217) (lf 136347495825460)) (node (lf 16241868979) (lf 1153045214564843680) (lf 3449251) (lf 122609103093780)) (node (lf 46734412161093) (lf 1958119) (lf 116553870114840) (lf 97861098684428))) (node (node (node (lf 1187857) (lf 127555697705016) (lf 1187857) (lf 1187857)) (lf 62127843418129) (lf 141304224719037) (lf 954873077803057192)) (node (lf 2214830097) (lf 53332555817037) (lf 3162407) (lf 1008916275210747976)) (node (lf 1107986675685277846) (lf 16040927463) (lf 79172353589264) (lf 12348809272)) (node (lf 44535120453701) (lf 2007157) (lf 85765396955164) (lf 134148203773964))) (node (node (node (lf 46732801187861) (lf 8707908141265799938108) (lf 46732801187861) (lf 46732801187861)) (lf 50033618214931) (lf 14093889000144529899614) (lf 1135023662652096552)) (node (lf 15503646887) (lf 68725718556701) (lf 3227973) (lf 1135026961187029068)) (node (lf 1515702) (lf 108807456308923179341512744) (lf 900799095412162576) (lf 1099000918181838922)) (node (lf 58829979639883) (lf 16712130743) (lf 954848888547082268) (lf 936852081955274772))) (node (node (node (lf 119859250954395) (lf 1062970465587003460) (lf 119859250954395) (lf 119859250954395)) (lf 64327135158341) (lf 8658034785) (lf 1008908577555300404)) (node (lf 1941693) (lf 778327) (lf 3408225) (lf 14965440520)) (node (lf 33539064504349) (lf 16846250155) (lf 954848888546885656) (lf 12348489736)) (node (lf 59928551710733) (lf 1153058410315284712) (lf 981870486714155036) (lf 15838576660)))) (node (node (node (node (lf 2885804043) (lf 909828284765208632) (lf 2885804043) (lf 2885804043)) (lf 62127843434573) (lf 2072701) (lf 109955995041832)) (node (lf 1319067) (lf 51133398278219) (lf 3408153) (lf 102262098198586)) (node (lf 64324987412501) (lf 1925351) (lf 3219847) (lf 134155384815636)) (node (lf 1630279) (lf 7584161873) (lf 1135009369000722456) (lf 990893079265738764))) (node (node (node (lf 44531361882121) (lf 12617023548) (lf 44531361882121) (lf 44531361882121)) (lf 62128917192721) (lf 139104664527069) (lf 113254932774952)) (node (lf 270361) (lf 51133398294557) (lf 3522871) (lf 113257214492748)) (node (lf 3825655861) (lf 16040911047) (lf 79168327188496) (lf 1004413780195098684)) (node (lf 57729259986953) (lf 139104933028083) (lf 85767007567900) (lf 1062960569982205964))) (node (node (node (lf 14429905047) (lf 990902974870536260) (lf 14429905047) (lf 14429905047)) (lf 133605092925651) (lf 2105567) (lf 1008926169741606952)) (node (lf 57727112241161) (lf 139103053766869) (lf 3424585) (lf 136347495825484)) (node (lf 11584825526706189451290) (lf 15638249672) (lf 1008885487811264528) (lf 14967079004)) (node (lf 14631420107) (lf 16577781943) (lf 7822239228152575868956) (lf 557076))) (node (node (node (lf 85835946946058649289785356) (lf 127556637229126) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 51132995510293) (lf 1056865) (lf 1008916274136809524)) (node (lf 11409866894) (lf 1827031) (lf 3514795) (lf 134155384815624)) (node (lf 8389107741) (lf 68727060930637) (lf 100059182333976) (lf 12616957960)) (node (lf 59929625468997) (lf 1153058410315186360) (lf 1134992876326453276) (lf 101166210285606)))) (node (node (node (node (lf 1207006483456303114) (lf 1062950674377506872) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 62128917192783) (lf 139105067245805) (lf 136347495333928)) (node (lf 1269911) (lf 138003542139083) (lf 3391773) (lf 927851479636213832)) (node (lf 64325524299797) (lf 7315726437) (lf 3383707) (lf 1099000916034355242)) (node (lf 98531217821732469624815622) (lf 16846332147) (lf 123151745384472) (lf 936852081955274764))) (node (node (node (lf 114359947894926) (lf 8707773033276978577468) (lf 114359947894926) (lf 114359947894926)) (lf 123709085524113) (lf 9445872513900345000124) (lf 7516815400)) (node (lf 10805813393) (lf 53332555767885) (lf 3408193) (lf 116555749425228)) (node (lf 66524279136281) (lf 15503777959) (lf 954842291477217296) (lf 1062972120223285308)) (node (lf 57729796874249) (lf 138555110105330) (lf 981870486713860124) (lf 15838576652))) (node (node (node (lf 10330428896601853558792) (lf 1062963868517138500) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 119861130461395) (lf 2023663) (lf 1117015860944044072)) (node (lf 1400875) (lf 139103322218653) (lf 3391829) (lf 954876378217087054)) (node (lf 1126003273486450858) (lf 7181262891) (lf 927820695592353808) (lf 16376389748)) (node (lf 44535388921925) (lf 13872528070710259417144) (lf 9150422815860589019164) (lf 13556596756))) (node (node (node (lf 121508719730843) (lf 8707854105766852788298) (lf 121508719730843) (lf 121508719730843)) (lf 134705007206611) (lf 141304157634784) (lf 123151745384500)) (node (lf 130853293572238) (lf 106390194929471084095471648) (lf 3211625) (lf 778252)) (node (lf 16980091037) (lf 16980484331) (lf 117653515862040) (lf 13288128520)) (node (lf 1695823) (lf 8389615675) (lf 9150539909450900865052) (lf 101166478721066))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1062947375842623538) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 131405666967755) (lf 16980598971) (lf 9298140883638609985564)) (node (node (lf 990895282853224602) (lf 9003002015344788996178) (lf 990895282853224602) (lf 990895282853224602)) (lf 12618104422856248672278) (lf 3293443) (lf 1135023662652096564)) (node (lf 133603213631667) (lf 1013431976714698912) (lf 3482023) (lf 122608163454996)) (node (lf 581699) (lf 7584211023) (lf 100059182432280) (lf 111055640625164))) (node (node (node (lf 1187983) (lf 9002947957855609290808) (lf 1187983) (lf 1187983)) (lf 44535388905489) (lf 139105067049149) (lf 102262098051112)) (node (lf 1826959) (lf 9224371956382669815962) (lf 3408159) (lf 927851481917931592)) (node (lf 101717107859607) (lf 7047274567) (lf 79168327057424) (lf 1004418177570586674)) (node (lf 126457663258823) (lf 16846315731) (lf 123152819290136) (lf 557068))) (node (node (node (lf 29139004497941) (lf 120958896275516) (lf 29139004497941) (lf 29139004497941)) (lf 123159329702032) (lf 1056879) (lf 1008922871206674472)) (node (lf 352291) (lf 68725987057693) (lf 3547567) (lf 1008926169741606988)) (node (lf 3825541145) (lf 66528037642281) (lf 1134986279256391696) (lf 14966898758)) (node (lf 127557309112518) (lf 16712130803) (lf 837755296490618908) (lf 11945787412))) (node (node (node (lf 6107389979) (lf 15570108484) (lf 6107389979) (lf 6107389979)) (lf 51132995625029) (lf 8658067553) (lf 954863182198259764)) (node (lf 1548459) (lf 1826911) (lf 3490139) (lf 1117009263874408532)) (node (lf 4094124085) (lf 16040943819) (lf 85764591550488) (lf 828753594659684360)) (node (lf 42336231399437) (lf 141303956283577) (lf 927827290380402716) (lf 990907372917112852)))) (node (node (node (node (lf 9740205152083120300038) (lf 103366441533496) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1712209) (lf 16846250171) (lf 9298275991627431346204)) (node (node (lf 221207) (lf 134156257230956) (lf 221207) (lf 221207)) (lf 1108007568553951382) (lf 3178765) (lf 1008906378532192310)) (node (lf 31339638579221) (lf 876645) (lf 3506553) (lf 122609640030228)) (node (lf 11953940561512800755778) (lf 1958095) (lf 123151745187864) (lf 101159633616908))) (node (node (node (lf 1140973581) (lf 129754720993336) (lf 1140973581) (lf 1140973581)) (lf 62128917192777) (lf 141304224653533) (lf 1008916274136809512)) (node (lf 270365) (lf 68725987057755) (lf 3162411) (lf 954876376337989708)) (node (lf 1107986675685179542) (lf 16577798375) (lf 702640709391581200) (lf 14966784056)) (node (lf 57729259987013) (lf 68727597867061) (lf 819740897712603164) (lf 936859778536783884))) (node (node (node (lf 1237015) (lf 13288128580) (lf 1237015) (lf 1237015)) (lf 102158438002440724053245970) (lf 2105595) (lf 1008923970718318632)) (node (lf 15436529831) (lf 68725718491165) (lf 3342661) (lf 123152819290188)) (node (lf 16644513974) (lf 108807751456828358694338600) (lf 8265042144118633463824) (lf 14966980688)) (node (lf 99740291179273090748661770) (lf 16577880279) (lf 1008892084880834588) (lf 12616957972))) (node (node (node (lf 1286173) (lf 1098999263142838340) (lf 1286173) (lf 1286173)) (lf 46734814781461) (lf 1056889) (lf 102262098051124)) (node (lf 15839232170) (lf 778319) (lf 3440993) (lf 122607492284424)) (node (lf 68723570860085) (lf 15772246187) (lf 1008892084880637976) (lf 990893079265738760)) (node (lf 59928820162629) (lf 9445854497302812360888) (lf 1008892084881031196) (lf 16375513108)))) (node (node (node (node (lf 5033517067) (lf 936849882932084792) (lf 5033517067) (lf 5033517067)) (lf 44535523155985) (lf 68727329366077) (lf 5100699688)) (node (lf 1319063) (lf 104576584825608357357895706) (lf 3424537) (lf 1008908578629353530)) (node (lf 33538930286613) (lf 1990887) (lf 3391869) (lf 14966636582)) (node (lf 47834058006599) (lf 111225898279995991999184976) (lf 1008916274136809496) (lf 1062950674377408524))) (node (node (node (lf 5435957261) (lf 1062952873400762428) (lf 5435957261) (lf 5435957261)) (lf 123709085573321) (lf 139104127525053) (lf 116553870311464)) (node (lf 6509830169) (lf 68725718605901) (lf 3359035) (lf 1135020364117164108)) (node (lf 3825655849) (lf 16040911015) (lf 900799095143464976) (lf 1004418178241675324)) (node (lf 57729796874309) (lf 136905641320661) (lf 927827290380107804) (lf 1098989367538040844))) (node (node (node (lf 31337759285257) (lf 1062960569982206020) (lf 31337759285257) (lf 31337759285257)) (lf 133605361361107) (lf 2056439) (lf 119854284357672)) (node (lf 3825541129) (lf 139103053766813) (lf 3162443) (lf 138546787516492)) (node (lf 11585104750433446281242) (lf 16644907208) (lf 79172354015248) (lf 15571083368)) (node (lf 15705161931) (lf 16577650871) (lf 837755297698627612) (lf 120952453627924))) (node (node (node (lf 85837127663781805736280084) (lf 8707800062571324244042) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 64327672045589) (lf 17249050873) (lf 1135017065582231604)) (node (lf 15973302438) (lf 1827023) (lf 3539297) (lf 14965440524)) (node (lf 68723570810909) (lf 13429788193594314408036) (lf 109955994943512) (lf 1044938474622779400)) (node (lf 51132458639373) (lf 1153058410180968632) (lf 8043735265026314502172) (lf 8560118003799113007142)))) (node (node (node (node (lf 1171471) (lf 108863999754296) (lf 1171471) (lf 1171471)) (lf 53331750412305) (lf 139105067245789) (lf 100060658843688)) (node (lf 1269903) (lf 9224371956933029675210) (lf 3440925) (lf 1008916274136842312)) (node (lf 11363716799950966136852) (lf 7852597349) (lf 85764591607836) (lf 1004406082942500914)) (node (lf 118211393167559) (lf 16443662547) (lf 7516815384) (lf 12616957964))) (node (node (node (lf 13959831694) (lf 114361826410556) (lf 13959831694) (lf 13959831694)) (lf 123159329751240) (lf 9445872513899808129212) (lf 136347495530536)) (node (lf 15100813469) (lf 68725987057749) (lf 3440961) (lf 1135023662652096588)) (node (lf 3825639465) (lf 9076870068535266164902) (lf 981863889644093456) (lf 1099000917242314812)) (node (lf 12101532530700077023300) (lf 136355885498580) (lf 1008892084880736284) (lf 16375513100))) (node (node (node (lf 10330428900450345598984) (lf 14093533252) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 133055269994707) (lf 2023647) (lf 1135030259721961512)) (node (lf 1342130965958639626) (lf 139103053717661) (lf 3359063) (lf 1008919573745631310)) (node (lf 1126003273486450842) (lf 16040960235) (lf 954842293356625936) (lf 1099008066416705644)) (node (lf 59928820162635) (lf 136905775554793) (lf 9297996768450533867548) (lf 1062960569982205972))) (node (node (node (lf 121508719763613) (lf 9003074068540780544074) (lf 121508719763613) (lf 121508719763613)) (lf 14765695186) (lf 3162371) (lf 7516815412)) (node (lf 335889) (lf 12987084341976450596896) (lf 3178861) (lf 1826828)) (node (lf 138551150198940) (lf 16913375466) (lf 123151745089560) (lf 13959299080)) (node (lf 100948774286038799349235726) (lf 8255135803) (lf 9298113862040845713436) (lf 103365502009386))))) (node (node (node (node (node (lf 2617319431) (lf 9002947954557074407474) (lf 2617319431) (lf 2617319431)) (lf 131405666967751) (lf 16846315739) (lf 1008892085954936860)) (node (node (lf 120958896808090) (lf 129757136912476) (lf 120958896808090) (lf 120958896808090)) (lf 12618104422856248573974) (lf 3178761) (lf 1008926169741606964)) (node (lf 12483739827) (lf 1153045214564941984) (lf 3252619) (lf 14965833748)) (node (lf 614467) (lf 1958123) (lf 109955995041816) (lf 163852))) (node (node (node (lf 13892722831) (lf 115461069619256) (lf 13892722831) (lf 13892722831)) (lf 62128917192781) (lf 141304224719085) (lf 109956263641128)) (node (lf 999887088542466190) (lf 1810525) (lf 3440927) (lf 954873079682203720)) (node (lf 135802102669479) (lf 7047274535) (lf 819734300642705424) (lf 1062972119552196658)) (node (lf 126458200178887) (lf 16846315699) (lf 1117015860944044056) (lf 120952453627916))) (node (node (node (lf 46731190542357) (lf 127555966140476) (lf 46731190542357) (lf 46731190542357)) (lf 1728595) (lf 1007735) (lf 116555749425192)) (node (lf 1368103) (lf 68725718556749) (lf 3178821) (lf 119854284357708)) (node (lf 8120639529) (lf 62129453998121) (lf 954842291477315600) (lf 1099000917913403462)) (node (lf 15570960585) (lf 16712130791) (lf 900805692213329948) (lf 936849882931986452))) (node (node (node (lf 12550643867) (lf 15838576708) (lf 12550643867) (lf 12550643867)) (lf 64327672045651) (lf 1056893) (lf 1116992771199516724)) (node (lf 1941675) (lf 794719) (lf 3318163) (lf 1135023662652325972)) (node (lf 4094124061) (lf 16040943787) (lf 837755296490422296) (lf 11140382728)) (node (lf 59929625469003) (lf 136905641238713) (lf 954848888547278876) (lf 1098993765584617492)))) (node (node (node (node (lf 2885787659) (lf 8560136028093227171896) (lf 2885787659) (lf 2885787659)) (lf 44535523156041) (lf 16846119099) (lf 100059182432296)) (node (lf 221199) (lf 1108007568553853078) (lf 3326221) (lf 900822185156345914)) (node (lf 33538661834773) (lf 876647) (lf 3539321) (lf 1826836)) (node (lf 11953940565910847266882) (lf 7584194665) (lf 136347495333912) (lf 909828284765110284))) (node (node (node (lf 1140973577) (lf 8707854095871248138296) (lf 1140973577) (lf 1140973577)) (lf 53331750363153) (lf 141304224653501) (lf 109958679560232)) (node (lf 6509830173) (lf 53332555816989) (lf 3424565) (lf 981897974504865868)) (node (lf 1107986125593821334) (lf 15638257863) (lf 702640710196887568) (lf 122608163520572)) (node (lf 40136939708425) (lf 68727329169461) (lf 837755296490520604) (lf 13556596748))) (node (node (node (lf 3691192343) (lf 936859778536783940) (lf 3691192343) (lf 3691192343)) (lf 102158438020455122562727954) (lf 2105591) (lf 117655261069352)) (node (lf 2751782921) (lf 123709890978005) (lf 3162439) (lf 1117015860944044108)) (node (lf 16644513974) (lf 136904835915977) (lf 900799097828081680) (lf 14966997074)) (node (lf 129207314800843) (lf 16577880247) (lf 85769423585308) (lf 111055641018388))) (node (node (node (lf 33537050976269) (lf 1099008059235991620) (lf 33537050976269) (lf 33537050976269)) (lf 64327135158293) (lf 8657969249) (lf 1135009369000722484)) (node (lf 16040419495) (lf 1843423) (lf 3473761) (lf 122608163454984)) (node (lf 4094074909) (lf 9224444023324234301610) (lf 1134992876326060056) (lf 1044936275599491080)) (node (lf 44535388872717) (lf 1153058410315284664) (lf 85769423781916) (lf 1044956066809085972)))) (node (node (node (node (lf 42333143965709) (lf 12348588088) (lf 42333143965709) (lf 42333143965709)) (lf 53331750412361) (lf 114852675792889672658419772) (lf 116553870114856)) (node (lf 1319055) (lf 121510733439179) (lf 3490073) (lf 9298167921729048674362)) (node (lf 64325524332597) (lf 1990891) (lf 3416479) (lf 1004400584847409194)) (node (lf 56630687948871) (lf 7852679251) (lf 116553870311448) (lf 103358656905228))) (node (node (node (lf 5435957257) (lf 8707755018878469062716) (lf 5435957257) (lf 5435957257)) (lf 114912858284177) (lf 9445872513900345131228) (lf 119852807847976)) (node (lf 6509830161) (lf 51133398229021) (lf 3350935) (lf 981901273039798348)) (node (lf 3825655833) (lf 16577781959) (lf 79169937801232) (lf 12617244732)) (node (lf 44535120437257) (lf 139104664576213) (lf 954848888546983964) (lf 1062963868517138444))) (node (node (node (lf 84626873552489231146975240) (lf 1098989367538040900) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 133605361377491) (lf 2056431) (lf 1135026961187029032)) (node (lf 7046897705) (lf 139103322218709) (lf 3359055) (lf 1135043453861691468)) (node (lf 11585104750433446215706) (lf 7315742795) (lf 1134986279256686608) (lf 15838576735)) (node (lf 15705260235) (lf 2039929) (lf 8264979100320919928860) (lf 129749620391956))) (node (node (node (lf 85837127663781805736280076) (lf 129755928952906) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 64327135043605) (lf 17249050849) (lf 116553870311476)) (node (lf 15973302414) (lf 1843297) (lf 3162467) (lf 122607492284428)) (node (lf 12685107357) (lf 13429734148749317144652) (lf 5100601368) (lf 1062952873400696840)) (node (lf 59928551661581) (lf 2056315) (lf 8265096193911231774748) (lf 11140628518)))) (node (node (node (node (lf 5301739535) (lf 111063023042616) (lf 5301739535) (lf 5301739535)) (lf 62127843434513) (lf 139105067245757) (lf 100063074762792)) (node (lf 1826971) (lf 8191345281055680184474) (lf 3490077) (lf 109958679593032)) (node (lf 11437512781245968695318) (lf 7047258181) (lf 85766403588124) (lf 122607492431922)) (node (lf 127007486189767) (lf 16443662515) (lf 136347495530520) (lf 1062952873400696844))) (node (node (node (lf 114359947894926) (lf 8560226102284798001212) (lf 114359947894926) (lf 114359947894926)) (lf 1008921229322158224) (lf 9335178535360133824700) (lf 138546787221544)) (node (lf 15100813457) (lf 53332555767837) (lf 3473729) (lf 981902372551442508)) (node (lf 3825639449) (lf 1908841) (lf 1008885487810969616) (lf 778308)) (node (lf 128107132035271) (lf 138554908754132) (lf 85769423487004) (lf 1062970465587003404))) (node (node (node (lf 10330428900450345582600) (lf 990907372917112900) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 133055538430163) (lf 1958111) (lf 136347495825448)) (node (lf 1532075) (lf 1008927827197329564) (lf 3424599) (lf 8265123246295321624660)) (node (lf 1126003273486385306) (lf 16846266603) (lf 1008885488885170192) (lf 103358119641096)) (node (lf 44535388921869) (lf 136905775554745) (lf 900805692481929244) (lf 13959299092))) (node (node (node (lf 103364831715482) (lf 127557308317776) (lf 103364831715482) (lf 103364831715482)) (lf 16376307922) (lf 3187075) (lf 138546787221556)) (node (lf 925737) (lf 141302345474257) (lf 3244397) (lf 134155384815628)) (node (lf 499769) (lf 1957999) (lf 7516520472) (lf 990906273405468680)) (node (lf 100949364644900102929465358) (lf 16980599027) (lf 8043744272225569259548) (lf 7674692309255023198258))))) (node (node (node (node (node (lf 4764803079) (lf 134152364916786) (lf 4764803079) (lf 4764803079)) (lf 8781650092566125265038) (lf 16846315707) (lf 9298167905236374257692)) (node (node (lf 120958896832669) (lf 134155183489116) (lf 120958896832669) (lf 120958896832669)) (lf 135804116164807) (lf 3211529) (lf 123152819290164)) (node (lf 16241836211) (lf 9445746397716005126304) (lf 3424633) (lf 122608834625556)) (node (lf 680003) (lf 16040911055) (lf 5100699672) (lf 129749619998732))) (node (node (node (lf 1695887) (lf 120958627840056) (lf 1695887) (lf 1695887)) (lf 53331750395921) (lf 141304224719069) (lf 927851479636181032)) (node (lf 2214830105) (lf 53332555817045) (lf 3490079) (lf 9150539933640156676168)) (node (lf 1107986675685277862) (lf 6912794663) (lf 954842291477086224) (lf 1099000916571226162)) (node (lf 1646665) (lf 16309182643) (lf 136347495825432) (lf 129749620391948))) (node (node (node (lf 46732801155093) (lf 134153036005436) (lf 46732801155093) (lf 46732801155093)) (lf 47834460741651) (lf 974959) (lf 1117009263874179112)) (node (lf 10847144904496058220550) (lf 51132995575837) (lf 3195205) (lf 1117012562409111628)) (node (lf 8120639513) (lf 66527500509225) (lf 79172353818640) (lf 14966931530)) (node (lf 50033081294923) (lf 16712130775) (lf 85767007666204) (lf 12348489748))) (node (node (node (lf 14698373275) (lf 16375513156) (lf 14698373275) (lf 14698373275)) (lf 51132995624981) (lf 8658034801) (lf 102259682132020)) (node (lf 15906349227) (lf 778331) (lf 3375457) (lf 9298167939321234718810)) (node (lf 8389107771) (lf 16846250187) (lf 85767007469592) (lf 846777889042399240)) (node (lf 51132458688525) (lf 141303956185273) (lf 963856087936237596) (lf 14764703764)))) (node (node (node (node (lf 5033271307) (lf 8707709980683172020280) (lf 5033271307) (lf 5033271307)) (lf 53331750412365) (lf 9298289549712696230074) (lf 102258474123304)) (node (lf 10551960966120767406094) (lf 9076798001593970114710) (lf 3375385) (lf 1008908577555447866)) (node (lf 64325524299827) (lf 106994141370981130044981282) (lf 3187075) (lf 129757338238996)) (node (lf 11953940565911115702338) (lf 7584194641) (lf 1116992771199516696) (lf 12348489740))) (node (node (node (lf 1140957193) (lf 909830483788464188) (lf 1140957193) (lf 1140957193)) (lf 62127843385361) (lf 141304224522429) (lf 1135017065582231592)) (node (lf 2214797329) (lf 51133398294605) (lf 3424567) (lf 1008919572671742028)) (node (lf 1515577) (lf 15638257831) (lf 7822122127965194256400) (lf 1004411581171810364)) (node (lf 44535120453641) (lf 64328208916533) (lf 900805692213231644) (lf 990902974870536204))) (node (node (node (lf 5838675991) (lf 13556596804) (lf 5838675991) (lf 5838675991)) (lf 120410953392339) (lf 2105583) (lf 1135024762163740712)) (node (lf 7046766631) (lf 139103322218715) (lf 3342663) (lf 1135030259721961548)) (node (lf 2031801) (lf 16644907238) (lf 927820693310636048) (lf 1099000918718709842)) (node (lf 128657491869899) (lf 16577781975) (lf 1134992876326256668) (lf 115454224400404))) (node (node (node (lf 51131384569877) (lf 114362497499206) (lf 51131384569877) (lf 51131384569877)) (lf 64327672045637) (lf 1056881) (lf 109956263641140)) (node (lf 16040386703) (lf 1827035) (lf 3490145) (lf 1826824)) (node (lf 8389107765) (lf 1941613) (lf 3489988632) (lf 936852081955274760)) (node (lf 59928820162573) (lf 1121531563521933496) (lf 1116978477548535836) (lf 1098999263142838292)))) (node (node (node (node (lf 1207006482650996746) (lf 990893079265837112) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 62127843434569) (lf 114852675792889672658288700) (lf 7516618792)) (node (lf 1826977) (lf 138003542139091) (lf 3375389) (lf 9298276008120105762874)) (node (lf 64325255864341) (lf 16242262246) (lf 3359103) (lf 1004406082405629994)) (node (lf 98531217785703672605851654) (lf 16577896691) (lf 119852807847960) (lf 909830483788398604))) (node (node (node (lf 10738606222) (lf 111063291478076) (lf 10738606222) (lf 10738606222)) (lf 123709085573265) (lf 9445872513900345131196) (lf 123151745384488)) (node (lf 794657) (lf 68725718605853) (lf 3375425) (lf 1008922871206674508)) (node (lf 8120639543) (lf 16577781927) (lf 927820693310341136) (lf 14966816828)) (node (lf 57729259970569) (lf 139104933028053) (lf 963856087935942684) (lf 14764703756))) (node (node (node (lf 10330428900450345598996) (lf 13959299140) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1089990970954121427) (lf 2056415) (lf 123152819290152)) (node (lf 7046766601) (lf 123709890928797) (lf 3162451) (lf 8265096221399022469198)) (node (lf 846779546229620890) (lf 7315742763) (lf 8265069165716397735952) (lf 15839518828)) (node (lf 128657491869899) (lf 13872528070710259515448) (lf 837755300114546716) (lf 134148203773972))) (node (node (node (lf 85837127663781805736230924) (lf 134153975529546) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12544308438262509764628) (lf 17249018081) (lf 119852807847988)) (node (lf 15973269646) (lf 12987084341976450695200) (lf 3309923) (lf 122608163454988)) (node (lf 16980091067) (lf 13429788191944845590604) (lf 116553870016536) (lf 557064)) (node (lf 59929625468941) (lf 8389615707) (lf 954848890426392604) (lf 127554489745446)))) (node (node (node (node (lf 5301723147) (lf 8117477220718175928376) (lf 5301723147) (lf 5301723147)) (lf 53331750395977) (lf 139105067180253) (lf 102259682132008)) (node (lf 1237135) (lf 9224371956933029675162) (lf 3522845) (lf 1135017065582264392)) (node (lf 11437512781245968597014) (lf 7315693637) (lf 702640708586242064) (lf 1004411580500721714)) (node (lf 127008023060679) (lf 16577880275) (lf 1008922871206674456) (lf 111055641018380))) (node (node (node (lf 114359947894926) (lf 8707800054874742849596) (lf 114359947894926) (lf 114359947894926)) (lf 114912791167120) (lf 9445872510601273245884) (lf 1008919572671741992)) (node (lf 123156108116112) (lf 68725987057741) (lf 3506497) (lf 1008923970718318668)) (node (lf 8120639541) (lf 66528037642341) (lf 79172353720336) (lf 1826884)) (node (lf 13960290502) (lf 8121147479) (lf 1116978477548240924) (lf 1099008059235991564))) (node (node (node (lf 3959660571) (lf 1098993765584617540) (lf 3959660571) (lf 3959660571)) (lf 133055538446547) (lf 1153058960071049438) (lf 138546787516456)) (node (lf 1925291) (lf 1135030266232520860) (lf 3539287) (lf 1008922872280514644)) (node (lf 1126002723126591642) (lf 15906726091) (lf 1116971880479064080) (lf 120952453169160)) (node (lf 51132458688581) (lf 136905775456441) (lf 8265042150715703230492) (lf 1098992666072973332))) (node (node (node (lf 120957017759898) (lf 129756331606096) (lf 120957017759898) (lf 120957017759898)) (lf 16376365269) (lf 3195139) (lf 1008922871206674484)) (node (lf 925713) (lf 123709890896033) (lf 3342701) (lf 122606955347988)) (node (lf 1441222253529727008) (lf 7584211051) (lf 136347495235608) (lf 15570108424)) (node (lf 100949364644900102929432590) (lf 16980599019) (lf 8265105201110486532124) (lf 103366038880306))))))
set_option maxRecDepth 524288 in
private def p13005 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23ce1b581d491e300bc00781e9002d065e19181b1000e065a477c1210195041e0908106851f0f4c14748ed8a1a0f5a1aac1e106aa0dda286c4c10a1923ae25480c691d306e419180070692002c10e819691cf0e6c18b48e5831a216400548e386220dea46dc31506f5142e28580568c1b236c30648dd862a0ee20c2c35903090d2e46e834a91c3080426948df86be0dea336c1650cd9173e00680188b87170c0b385ce91bb0f540a5419983620c8c003819891b704cc09a856e874b05bc45343a1874a0e8246cc2410389235e1df804f0509235623983b707d9234e23b83ec81770b5c23b80ba90d305dc4344283809e0efc14148d185561b1a467c4eb09da141c26c84b187b2111c1c9411f85f6047c25884f2823f04e402683c1023d19861a08660851f01441474879877e0f5a428c1e503ce21440fa887890eb21d43dc81e310c9180e15f82c10552180a3dbc7b710c1233615f82c1057217ea02dc0b300b511ee058816f08ca04f40bf441780ca0572054c38b004e081a02ac49902a900b6127828a8057017c054802d00e200ac017847b09260152016c49b092e124c20b802d00a923161c588c49197027c09648c98086029c03948c780a20a32462c02701ed054e16181529187093c44d44c3804e130a460c0171177123426548ab8902131a450c8470f9609d441840758f5601d242dc4d709d51ed624e84be8d13129427382fa89ef11d427b44ff891a13fa1d0c3a108bd1866205815c8a33037428a809b10d1142622a815c811b006c046850880b70bec45d805a892b05fc24a805a8a2f008c28ac0dd01e9144e027805a8073026c01c450f8336081c22c828c8a13055406c80f48a071a2407e861889df12fc27782fa8a03008c07a44f785b202ea27ac511039513c603a87b50395139620082a089c70ba426244e1817a0c1226ec23909b702f41844495892a12fa05dc0bb0609130e1c580f487ef000c23f429387ee0a4a17cc3a702110bae176885a83cf07a40f342e7830222aa172c35911410a4e1738292810f11cc04340db8186036a0e5c2e505f106660c18198818f03040634185830a072a0c5c1810315063e0c0818e8497061c12541978306065a0fec2eb03f9130626184c08963130c258408f89e2023a24ec4f1093912d627884e2892b13c424a448d896a1232244c4b50911000e272800289b3140c28044ad8a1212b226bc50909b9134628484d089ab145428944b38a2a1382253c51509b1112628c8448882f146420b44a58a32136a250c51909a9126628c84b2861f143c18742e98a1e0ba2241c50f09ad112628b8448861f13d4187447f89ee0c3a047c4a7011d11ee252808e882f128404740038906000a1fcc47f00050ba623d800282a702b417282f909d2145424c805f00e6144c1fc841709ce1464259811102a50a0e1748282850b0ba414241fb85d607ea0ffc2eb03fd22461108890849b061c12642f785ca0bda45ac0b71169225e1778896917f0e9c12f425385de094a104c2f304110a6e177829a840f0bcc103428f85e20a3a146c2f105190a2e178828a860b0bb418242a385de0a8a14fc2ef053d0a76177829c85430bbc150430385da0c0a180c2ed06010c1e176830691370bc444d48bd80ae22ee27584938a12124a454c8a901960cbc0e044a38946023a257c509095d22e606e815681df117c07780a4916f0ce40d2418d8302063245ac2e508e20bda42dc2d50609153e112854e8fc31f8413682690fa11f863f0827510b522ce055816500be01ca42ec26d10b9127e05684f300e6130c24f42fb85ca0bea458c4eb0a0f14242834883865e0d3a3d9c1e103ea1eca435c7ef10d609ac44148af85e20f3c0cf828c915b1c443a7826b0e8121c617782f104ad0cce19b833308bd21a6201815c8f7b11841d584168f5f02e401e47a581e619961c48385062d16362c688630362212a2c6c1b7035a21c20f2c58d03ca1e940f087bc83cb16340f281df0f4d163e0db831d031907960f2858d8f621ebc0f8879e826f163c09b8135028e199209bc58f0b1a04dc2c141e783ce078c43448ab863e063a454c3390195229e232817e914b0ffc239845e807f02f401f48a387be0f9c22f4873862e0ec41bd4859890e131a426c0270349153e11882190a9d1ed627487ab8a2a12621ffc3ff07fa0c5a01fc023007d1e863d588590f4221323d5c7ab03c607843da47ab90e607d43d5429380c20a4a3d0c1e903c21e82129c40504a60a7a01dc0230075144625f84ef89e213ba043c3b7087102160428091010d121e288848687e7030419280d1000a031a1f7c3f3089a0fba450c01301b5141626484fd8a0a13f244fc3d300a204a244ec02f0ed1226e1e98051051522661ed83e108bd142e24a84f10a15225e200829e86130bb418444f9865e048e09180ca89a70dac0e9443f85e60e2c104443d887a112c21f44cd8a1e134a23ec47d099912ae28784aa8903120427c44a98a1e12a22c7c13f026204f42c7481f902a098c41248119022205c0f1881e9023079c0f98810905f07d44174895835606dc3bc4893871e0e444244885910a1a8444885498d3608c42a448918456085c3574885910a1b2c2a9822d0d392216442888f8d52089c2a64885843e088c10685568d43088411282110d411ede3db87b903e622123dbc1f503e21eda446c0b702fd) (ReplayFast.packedGroup 6 0x86431847e390421da40dc88288dc70d1c1a286e28c17182c34e418580260612355c6b90d6e086435547d38aea051c31d43f381a20fca35ac62302ca16f2313c6250c5a084431346978d2e1a6a354c5bb02ca188210bc2170c611a8e10786a28d430e9c12e4699855a1ad234bc6a10d511a263f182690fa5182e10c869880cb0374032817502b9176601682de8a1b14340b381710bb1143630581650d2d13c623488b10d11079e1688434816b02d427841e583ca21440f381f703e6214a278c01509e111862868460925b002402c4077808601da109c2130db50a3e0c8828e923324c423048ed86b60dea444c0b512591636238858c8f7b11a43de487f83361de243ec0ab02da12ba404c8230f8a0464404480f901e0e34406483f88d605fa41bc79b106e078c418483d907e0e3441e47d583c61f52257c46b095d0e3e43f8391071e2222259c845106206dc3b841a9835212cc3bd48578ef6215c0db887c8d2b138411d466b812624622edc16302da05bc2ed41738e9a1a542ea81730cd115ae05880ab016e15aa24ec39d11d901de0b6849d0f6a01da2ebc2cb056e1b0a038c0ab02da12743da80708b9b175c2e681650cd5175e0b681630bad057e0af817a92730d8c0e94935804a08ea48fc2c10c65241648f84de8b1715ac024858a91f309ec13f839b077123b649a827c85d702f4175403d812600f224ac1470929142e15f82ab0ced13c616084f087b30efc027850b07b10bde15e82f68f7b24b41df890486530ca41a8449d815605b40bf4491857612421d5c0b108d60e94162816f075612e422284d50f7901ce021816d00e5125602783bf016211ac0b888a7092a12ec26b850711f101ce053817f097612fc249849d00e51eae1688252807b027c01e43ab828e11ec1d588ec89d3026444b42f7814e0bdc27584e909261eac039c07300ad21ee194834e907320e443d8832926f20ac40a81f50f1d04b6028812d113624d61d38316926706940e0484b8326212a2c6c0b702da1632498c4450f7924be09e850289df07dc3d143d78a0e13541eb44a7828e13ba1ebc3ab07ad09de1628189008e0eb413b8056892305bc288427784ee129c24844f588e202c415f84f508f524b623482fa9257014409645d1925617442e6492b8086011434045d1808e17da24fc49f0395133e2fa804d0ba106660038199082b133c00543d7882a11141eb492981220a7a492c2c302e21442437c2d504fd121e10c80b310dd0fe6005848707f11636160858c911b11c42c6c4f51119047e23480b3023d136e23682fa823b163408e43c1846e136a09cc3c102720f62437c46d07260bea259c86f035a215a231c06704b904ae028812a811702ac0b888a6811300dc492803a80bb12cc25c405980ba022402c4073811601ca0a9c46302a5249e45b884d01e11fce0a3865c8edb04f430b455d8c82157432b47638fe61db406787628fe7035c06687f2826b15f409a861c892b02c424a489580ce057a2aec20f0c7115662ac855d041e154a257c17f0a1a0f6208ec77f112a1dda026c0b30782013423482fb09d6124c2578507023a015c08883d6890b1214005487f90fa0e3443f403f846e00fa492c0bd0475118623083ab07ad248e23480b305f5248611c803e922711a448944ef816213ba48fc4c102fd22f645e82fa923b064c142491b816e13ba48cc09f006d144645a8511111913be23884ef1119245e16b8240922b113c22c83e89227241417d4911804600da42cc00b10b2062a458c8b105f513b601180f0872713b426c83928f2f19740a3857c8f2b1e5c0f0879490f7078c3ce486d8122026c01b47bf90da21ec0f187be87e706dc00283f30952002a487c0b900f90d261a4818a91d702e401b416b800a23ac262415382d6054a117c329045d0d5618f835491770b1c45d458f88ea0baa0c0c1810b1d0b9606182e4911b11c444648c7852a07523bcc3d3118d06be194832b08bd04761e0811c835306a40da81af109506a63bc81a90eed08be1ad8316845b0cc40d14223844608b4115821f0aa5088e111855d04421542111c22f04461b2a0fdc01d043607ea1d0c3a1021123a605880568e9b058c0b285ca86d70dac16981d48e97113c22a84348ddf11cc1f4468988d221e22ffc74912021c622fec46901661a2414145e785e20bbc16082ad0d79122617682f105de179c2fe82a90bfd06ae0d5870c847b0d8407a41ab8e86064419e81c10e7e1d340d5831d031a131c24084cb0912131423e874d063a1d0c37780d7047a23a43a5475981ba21a231fc2110c7d1d363a6873f04ea1d623a6c90f04c21d32487c26b0e7d063e135818e895312a4242490d88ba028c07b44cf8912133a485c70912021bfa0d5c1ab0e7d242607180f490e309e44384325864a0c8c3a1490788ba028c07a45ef8bde0ab4366423d800e06ac18e82ed05e608f401488e48e870bc41798713116e1d0a45dc2ed05de0ac445d474d90e21d3245dc2bd0d850b9e2e788bb05cd241645883d8920719e42e382ad0ced063e0f1818e92030bbc179836b03ad00861ce8108803f007c01082e891ff0bc417788be8b2f0ab42cb46c185e20bbc35e82ab0d8121c61cd887091fb0bbc17988fb86be073a47cc28503620f62455c40d00ce05721a4c8ab069100e6048803891ef0cbc477429b88020a6a47ac35f03a5)) (q (ReplayFast.packedGroup 6 0x23417786c3054a115c22882f30e6610ec148815b91f61cc2032c457013a019406e8869056d023617685e711fe056c347867905e21afc33e8163011a1b341df846b02ea12dc0bf8257816216620bac2ed05de1b0c1fd82f30d5e0b8c22483830d95023647f85e705da056c3478679054a115c22882f105de023436781750872021c12b417585da179c33c88ff02b61a3c04686cf054a117422b80a308a205e42b2808f876e10d407380f4811b058c17682ef0d86018c1fd82f10d7e11741718599009e02c423d84bf096e023c24c808c82b7115c04e815b02ee05d415b467d8bce0284176845b025e04a434581310cf1165e1d483b702821b1a2b3c5970acd029605180a1012e027405245e991a21b52278c04f10e90506059814109e10ade2f382ed05de0aac36786c3056e17aa155c2ad0be20aac2f442ad855a0b0c364450b8bce0bb4177850b0cf91a662f382ed05de240a342c2190bda0ab436245658bce0bbc2b282a7854e0af434c42a78bd20a9c2f245e38bce0bb417782f30d5a1abc15685e28bcf1a142f387468d0b077c39f45e791fa179a002c005000e1d0a2f3c75703ee1bea2b2c2ed05de15942fa85eb055e18022b2c2ed05de22ec31f86b68913179c244425d87160bcc12e4307859e0c1a0b3c17102ce159203bc4650596005403b424b808209ac125450b8a1619e4159868491730d3418b48938bf6021a2c6c2250b1913a6127802d05a213a2117c22f11a9220602e808a845f22441db88a3045e1d2a126c041049921f6200843690ab0b243674803859a0c14049802c88c305e404243e1865e0f8444c872b06d20c5a19ac33106690e9609f846107491f4e09d858c84bf0e8c14b825e85270acc149451982ee14620f3c40103cd0f0e1e187d2899f0504267449d8626127234bc2150d2d01de0588076900304fc43e43ab82820eaa039c13d00e506660d881988c7f0b1c31f47bf8986249a026c14100991e2640188010f1112960f185ce888f02f42c741ff879205220c9c193094212940ff844712391bbe02280470b8d1a0e1c589388bf70edc22989310ddd0cee1e2833a853b0a8c14e840105c117262e4816f02da17ea2e4c68302e217222adc55b01fe03f429c45299126151a290c5210a511ece28a809b11711ea622a843887ef20443c842498f7e1ecc42a81e90f5106560ca824907ed21d605988bc909f02e4488483d809e23a23f0c14701151ed60b888c90f6a11ea149c1c705251eb61e483ec8b8720f42e1466d90ea19b442781e90f4519b60f081f50f59176e01781e3001e0c7c453443f8fc2219c3f5826b1101049609280ca804f009c21f449f893e18da2e1c5c30bb619b22a3c5470c711766215841f08bd11162ec82e080ab12dc2228054893f16c4492863c815b02b4156849e8be70aa416082b90be5257e14b840e845b02f411649578a86197a473c19f11ce255a2afc35b06ba117a29bc229042214da2a3c0ff0a6904b61e9812c8a6314c42a3452181fa14822a3c55f0a8d14c607e80ff0a61158607d8560847b199411e83168a5314a42be479b8f36005c418495d879211cc1f8489381fa03ec2a9452981f614a2290c52101fe15f2445c3b1062d1fce0a187f28abf03ec30b45418a8203f407d855e8ab7156c07d8644907b05c42e143c7912620f20a6c3c707a605323f4c7e904ea222a4aac29504f90c2e18a8954802f003400b848b091a12ac26580db0616062a4adc473086e114c3774959804603da4abc3c70515121e1c1848692770d3c414492b87a624aa0cdc19b046a24ea4aac0df0f4923ce10083ce83a323cc26181d092a70a643d0480183ea20024a8c2010345150e07e80ff0a85170e2ed85c2929f09fc463827c816b089c05a48e5863a06dc472425d873e09724a6c3c907e1252e4a4837a8b4f050c2d3494986220d3a4a3c3c902510dde1ab83768d77179435d82c30d6d2306061800d05d1229e460818a87af119409f88a709760f5c25c49458afa16f4021861687670ecc18b46718712117a2efc0b901050ef618a83bc860702f41814593808619fa204c5df0ce2010c2c941cd880a0c5c0e682a080ef04f403b43878a7a08a432b43018f6a05fa103c475060106760ce8387040d10162028409062d24ee012820687970cac1e5831690b711dc49d428589b6216c142494388da072a446c0b7111925061e4845e879f0ce40d1428d879e0a321cfc3a3073e117a395c399072e117a052c72b014924fe1e283c3062d24f61bc831686030b54180493b878e0fa2498c34d07fd22461db86ee90a711cc21a40a98466066c05447d387621bba323c3c705190b9e0fa82e68c53191c3144335866a117a3d8c477060915062a080ff0cb9095e1cd82568f4f0c4c0d146478c8e0d0432247a186ce073a3cfc2db08790c26225845307d106ae0d58752845b11dc18442058d0203fc2a241ef86220d74451834e83d711dc26e412b87a604aa0edc205045907663d081d903d607bc0ed879e83bb1f4c0a281dc860f02f4183459d8bde1b1a0eec1430b3907660ec81dd03da214a0ecc7a703b21ec236ec62d0c56089431242159262224436e82150d6124c644886dd0d95214611086568dbb224410f820d0db50a7e04c829e8c7f0ad416086dc8abb157442882250c7d16960a285a491630d94075439388da0e4c0e548518c6e) (q (ReplayFast.packedGroup 6 0x19640a3857a881b0e0c203c08d0c210a2e060828a82bf038c0af43fb901a035c3b343eb87d61d340b6866887d71d342ea43e1858e0b2c3704103820605621ebc43d10fa0b720a9c69f0d1a054c2ee42f190d60bc442e812085770bd446682ba84bf097c13f42bd8b8a05c433942bb8d760aec15e85f087a3051c49743cd82de0f5a1d4c93f11210cde49f8337083201b21d3c1711235040e081814885530aa416085b8873f0afc1cf41ff83fe0fa2158c2a70d861adc15885ea854f17cc15343a5874a16c415c85b4874b0af448f43a18ca20ad42dd439f859616ea1c1c13b028a140a1b6c88b086d074e0e981d886c31e540f4882e86b320cc3ba81b710910d2e49583cf0ef104fe2b7813f0afd097e12f827c8693059c2b6409f813e13e407b40ad815a030413e434588b2113c1f6428d865a0a3219bc93f07d10cd62068894866702b41dc42b788460ada181c23906050c9614b806c86430bdc079431b8aea16c40218612860311cc05242f7813a032a179c27102410bc6090827510d50bbe1ae8407062d0bb613a87ba823f140c331811f0cfd0ba6205831685cf011c1d687ea85c70f0c33242b7885e01b2155c7d50fb507863c0878703c21e0a150c27504e6218214ec11703450a5e1e883cd062d09a62a7826885230e241c283b3122909b623983dd01de222a135c36700d909a6113855884cb1fa4432426387ba0f8c036424b86c20c5a117c421085a01b20c3c0d7030d086649f83ea83df21b448741db8f3200cc017876e824b0cdc09241af853a0b720d5c473086d06562618240831f24fc047418d884a02b20c3c31d069101260c3818d0a46012428f418d808a011c29641878a4e1514021852e830b0ffc21a4181880a1e82070c0e106d905d61d9805282d71014150415b808e04f4238816d05ed0506143829703b601b2094c3a7020d048609081290fca09bc3e7412984c609943eb41218d121fba001c00307c1045e0018334822b000c117410b8006157a084c0030bb103be001867081a3000c1d040c180060e7a056c0030e5502ae00181ee814b000c4a040a3800606ba050c00301dd02760018332812f000c451408f80062292040c003113101b6001845e80c702ac0b283011165014e49f83ec8043180c155401380c202b2002c1bf065a0d3a001c097014600dc298810b014a018c3a88003000a21c447f8726800b029400287230e361bac009875303561c740688325014a02043804013814a1c0402081870e3a09ac04786f50e3e01b40d6800700261c5448080e50e42176c392401385de0bcc17388c10e4a122c47d84a50e4100160018457013a0bbc179873700260574002808f021200843a283150e221d3c37e87190de21d040c1800703ae010403688c10e92122c252400588ae0274009815d0006014c386875300421d3c38c86f10e8222b40c380410186003400284e30301014e22b809d0026057400180210df9004e0098052810309ac0b5818080a706ac062890c8027240406c800301ca023c00985ff0dfa1bc43a082490eb60454007831f0141004e089805280071c3408c86f705de0bc404088bf00261c3408c873300820e540c3875306360c9406087170186003408b847f00060014376411785de0bcc1ab835902b61ce2060c70d02321cb417782f1010222fc009870d02322404398800f0e661d4c18d818f0dda0bbc1788081117e004c3a981b7000a131c24084c505de0bc40298081117e004c38681190e6601040c3875306360c9417480c10e26048406b834a8103029438d81190e01004e047811702321ccc376872d0dee1cbc0408187072a01041368321000e063426284cb099a120c246824b049a004c39c88c10e2e240447887308027061c17782f311f60394398871706b2004c0f181850186065208bc08f05de0bcc38186e90e0a1bcc383870b064209a40d6818d099213f408b870f11f6039438486ff0026078c05041178642104c0fa835506ee242a052c0a5021a1c32089c3e5029d0296085873680a7014c052410b88ba028c48440a1805e229a029c097014600dc089870d014204bc22d812902161bd4375802f00a604c42924113822611740518515004104563788741035a1d12089c113022e045422e80a312121c0a089c45d01461c4408989090e75023e17882f3065a0692046c13b027a15ca041c32f06a1020637681ad0e5d01fe1a083450b7d019626785f880c70bbc2f3806300ca01fc2b3406580ca0a9404b809d0102020c2b24081854a179c0318065011a115c228843907520bbc1768097013a021c04780810bc6122434c8685028217ba047c2f105de0bcc35e86ad0cee1b1410c8596811b019403185e7054a025c04e82ef01020aaa032c06500ff0a9404b809d00fd019603282a508ba115c05184510aca023c15b406582c2179c17682ef00ca167403186990bc6179c177813f0d0a246a032c16100c6179c05182ef05e605e4360850b0bd202dc1df813f074a246c359820b04361ebc2aa406380c602341528097013a020a031c08d05da179c032868f0cf2241c17681790d9e058c17786c300c60fec06c81550932166425b847a811b179c17680650d1e19e4152845d08ae028c2288565056e17ac055808d02ea023c366417582c60bc417686bf077e04fc235883f02ea12da046c2ed0bce19e4032868f02c6) (ReplayFast.packedGroup 6 0x1a404780e70066069c05f40ab898608ea047c0690066069c055816701560394034803310da069c1bd823b0c320094475808e815702ac019811d06f20bc20b3c23711c6068c08e40ab806602ac08e40bf8046130c04440ab8066069c055836900d2213c105803306de04bc4368405025a02fc259412d8a2e037428440bf8a1a17340b3817306821202055c0e704d101a603480330156069c19c40ab80d200cc0d38083065206e2034c06906d20cec110408f8b8612ca034c033034e090c0d940338156023c27b808f08ea02fc019835106520cac09680fb0067023c23a84dd017e044c04780bf01ca03a40ac8931093a0b3c43781d10066156c294852100d20a343fa80cd0eed01a614687d105160114295403388ea1274167886f0ab6130c1ef88a1087e055c35085cd0a6201a409182ff043603f4019415990f6220c0794033843a14dc35a80330a7d04b608484e0815702ac05f410f8d9e0ad4373408f817e023c055410382b2156a047c103109e040c4368759020602fc04780ed8652020c4ac408f820602fc08283e507ce0d3404780e90669023e05f8103020a00ec1a683df011e15ac1be820b00520cf41b782a50866043c07680e5056103b607686830ff620dc3cd4105910621ec4ac40a189f20282013c241037a009a081c0bf020a100c08183530652025a081c105080605dc1bc80bf029e22e40728102820b03ec1bc80bf029e0d341f28229037e0394074853109860f3c108821b11ee04b40824229817e09040a7893102920e2c180410f8b9a0e4c1f5410d821e211c3f5810d100d086e10d87c9108204443fe411987c2223c11482250a95043e087811902221ffa087c7c3021e1f2a05fc0bf06d20cea202c0bd122102fe11080be82170bf408541b9918a256411f40fb837203ec07e854c817f039405f43d18d2e0f4411286a28677236c471833b07050ac626184ed04810abe15382af05610fde0b185ac879f115c1fb426989860f3c3d387a48437086c3e081191009086e086810f0fbd084610d826904210fde3d283130f7d04862e485c302ae0482094c2db08c102fe1b480bf11da140205fc0e906d202fc094819511da03d2094c38301d2053c184891501ea026c0ae83f6817f0da40748129017e08f647188db042708f40cac09b012a01f2094c14f080a0a4410940bf86d209f405f80e9029e101414881290f66170c2618195038a221441d4405852203ca1fbc5c31142156a1b4c37906d2053a0cac91103290cee22883b886730fdc0d4421388a2052419c833a8423084c2ab82110ab10f8611185490d390f2e22787a887430aa41d043a38d2a08fa1bac09d12790d2629c80ff0c890bb6176889a866f028c1a7415982b2210a19ac3ff08710cc6330865e85930cc416482c70c790cc62e082c50b610ac6153833105610566423826f1061055e45586a102b2055c1d18462855f0ac415782c70c010c5e1f086ba85db1a8445582f8857b0ed420c8117127902ae055837a851b0a340f187d904ea21da0c5c18b06e90a8e30781650b51076e20282a28067076c01980350eb90a5e44e878e830f06dc0c3428d85da1e12145c777005e1e8a144c3370579062e282818a84a3094414481f303ea20b2144c79303e21e42143c3b5062d04ee13e82890275094640c881703ee1e2a118c28d062e0f2c1454227866a0b7a099c25104f904c6099813082cf059c1a481650b21073e1278287039d04c6098860c837314cc07f862c82570f3c09541a1844e08c2095c12b034106ce42b81b90efe06cc3bb41b9837206d4431413b84fa09fc1438444824f0a5c0934131827a04c2099c13b028604cc2c143f7865a0d421f4c45911950cde0b7816d0bc1084e1148212866318fc2fa432584221b5a178c48d06620cda139c42508320c92133c0990891087e10f885082430bc4090827304cd0aae23b894c8443053c0a4847707920fa20f4c14907dd04c6098857083bf20441fb822103be1e320f0c1e1055607a40fa87cc8677032419d44c9827613220e7c26b039d13260a18586898f01843da44818876248a1b3c26b03a90d8e1b18367012e252223fc95504fd104e26989390a0109ae1b1826a8437086c24044078dba18e4115863680b3010c02c4259852a096210bc2170c710e1e46e837a8437153c2a9821b0d61089e1c38227044a14fa10ec6310c72087429a43d1842a11fa046c407011a104a1c1c3bd06f5048e0778123014104fe1c183d1027d0da61e18665066d0d961b4836504c511461f18450844320443c5420d8442083432044c586220dea252c4730431042e085837a893b11cc21c405388e6014a246c3c31279122e23b824084b7096c21f42d385a6021222ec0df08b912263cb81450b4d0c46188835089031544357821d0d9511fe305869a88bf0c4c1a7425f84be025a1a3c0fd0d950cde239833680ff01fc30483470b7903de33280f6846318e429a82310c6d1176064831688b717b40b886d288af0ce43df445187ba042c1d94449812601f2156c2c105590c5618a849c860f11d4183443d91ce191a21dc467119d02ae1ad80aa802f00cc00b44358aea04f430943e185760f842fa442f90c2219c13987d0885b204c3e282751045108602f88c88827050c2c242f38842104a0a9c66f02a61a6a133c26705e6217a211c1dd093d10860a185a48827)))) (q (q (ReplayFast.packedGroup 6 0x18da052c529008601ac00285b1039a0e241c5838511160844309816d0652069c0f580ef0c6e15740b1874a808701ac2948005039a0634052832901fa166c33d8043070a0e244458143034e07ac077834703861d2c2388177054a018c34840a58a5201ac0e6850112b2037c197818e80d7073405285290202213c0a8806b02a603320c6c0fd0bd9054e17081530bd6179415d86ef0319054e17081c9031a0c5c15d8854819b03f42cd406b8a520404148850100461454020806b0076082c33580df019a038c259814902a60f2406481df0766111413f4151880a14a2080c529080a14a401188eb0422127a052c1d1039a14a428080d9004611cc28c88eb042201040f086390aea16c430f846f014e017c0bf84b7093205540a883f5014a186c080861283c3146401188eb00822564280806b03c207de1d8845d029101ae071806a83c311cc0ff41d185c6073636880fd0c75072602180450ce906fe0b6891b019f082c01d40cd819e035c06687f6819f1dfc0678764836709bc3f5410784160e44083418b8316189a099c1330d55031e20d84270139002e01780cd018e12a400540c7800e0c9c06680c6835b0cc431741a9885e0a841388886833f0a541b3418d8fda035c3b0418b841a085a0c3c3b7031905d60cf81c080e3017c03181f700e10216218808482e7222c4294165876e214a05ec0bd059a1ec20b1c2a5111904ce0df822506490416019834481df00cc099810506f2058c23984a5083203ba0b1c0e900d2058c05c816500820374436886882cb084440683fb0c7215d431d8391094e137431b416380d2113c0abc0e50a0104160998069020a04cc1bc8473069a24fc43983ec82671a7407e8624825311bc23286d28213098412d410780761532000c1b7063a000207cc253039903560fa80188003216400088a681a70d7c4634085806610ac04281e106f205cc44140858076107c21581e1013a24f411a81c1026622da035c3fb01aa034c3b940418082174c0b185c6808305940b686668017001c0d6800a803306dc1c68319030e0c340c5400f81f202e440a882b063e05e449b878f010a1044035800f103a0dac02087f8801f003c1aa84ff003103e6098800512ba04fa05cc46101a213dc05c8243020e00140198159104206cc20640b981a213dc01bc0b9006d0346427806880fb0ca404180f2800b04a40bc80d1000a0cb41a8834f07fe06f4239807c81a307441ed8179010a106c213843100da028c458888a800b05e4002847301a2114c22c83c502ea10da068c179032a0b4c27b847307da00cc0e181ab06ce100c498820901a2055c11d821b03b206a4337400582f2065416984f712920d4c43d81d5041200140f78240804f009c084407d80fa009c21b40418b9e13fc1bb401f80820c8c23e848301f20c3c0cb824d0392007c0fe41ff83fe053a108c4c9086902de05b825683e707cc3db420f903e209a0f9c1f309de21920f9c1f303e21ee2102c32d037a2542081c2cd049e200c182845312510086010810280fb02e401c807c83c3039427641838306001c1fc41df846a24ca084c35306220ca4262893f0211074622f83ba8387113c22a8436821f09240f08275021d06fe36c820f0dbd06e63328262834b11ac32e846d0cb10446088840682b310c40ac41a3880606aa047c6290dc6023a0c6c5fb035505761b08838824f0f9412f4037806e00ea090c0630c41044610f86dc806f24d401b410f82221e22065c22702f501a60748027804e032c1bc8419084a01a4077c88b127e03ba034c0cb021e009c212841906f20cdc034812104e60eec1c5839d024e227c45b81c08243009c06584310832109419b8069021e04dc1dd818d071623d417b8763024104ee29d80ff0ca504860ef854680d3032c013815d076a01a40e188c501ee090404a858e821f032c013841906f209b40a740cb804e0e0c013810f01ca0e1c09083b306b60d7404080cb0389048618987a5019222a2065c8db11c6092c06584c305560902087c33b004d040e2e1884280930e7c02485c08043043c01085eb0c0e0acc30040538ee2035c42240498582196a013c04900a6009c1bc8473006605ca013c103069a236c1bd88ed04960d7401981210206009c1a688db04960dec02981bf00660d74065827d034604ec1e741a384ce105c17c8946804f040c1bd835d069a236c12588ed0066009c090c8d308ee0f24190402791be009a081c03307dd014e019810306f2014a081c1a301ca021409081028347068c46983c90195068e47188db04260b820bac379031d05ce49f83f1069a05d20b3c8270f1e07cc40a415d876a1064212837482b30de4215821882af08541e8410f855a043a08cc47306d903e61bf8381061d0126024823d006603942618049027e021409482d901f1012602480e50986056446c4005800a0712085c2ef02b903e61208211085a20241024049806601244a5815701ca071411981c111c623b407c8119021623e20abc0490195042e0e2815707a6042a0abc1c1038a08cc0d24049827e21bc01980e50ab610fc0ab880b0f8e173407f804882330bb444f410f8bae043a07cc84d116e03e2065c37b11c6032c185410784460462076c5430ac2197a073c107062623ba047c6a506861a9a034c425057900ce034803b011e01a401981a701d902fe23a84e0811f) (ReplayFast.packedGroup 6 0x12ec25e850709b200e43158111068212c201cc08f0071015644b886900d21aa448240438af6029c042808305e601540438091112e139403484d309be21a426086a90085024632b846f0af6019c354817f0976135c03484130535021e11a803a80d3091412782830c95015617980830cae11bc2bd80a70c560d4c1a0838f0476130c06c80dd0c421aa402f817f00aa12ba01ec0bf004a0b1c1a482a5004a0ad404e813b010e081c0168579047e01a4041803d077e20042b74087804a027415282b50276081c11f80b300d31004042858f010e01a404883c501f102ce04181470015027623a82b5058e01fc26e813a80ff01fc11c830680ff10041a480c3005304fc0054025801216ec23a82a509c2007e2de80ff0a55002615282c105520ae41d284010ac602cc0048165010611a42de822509b613ac2688507004a051c00f807f0052027409c81f10b6e16ac0dd824f051d007e04185630a36147400f85b709d20534003402581fe16f2004c36f0ac602cc20085bd044a002401281a7023200a404383b700d20f141e4835103d101a61178329112100a62de808300fe051c21d40258b5e00942db824f09d20a6c22c819b11e900962d780290b7a0dbc28d851d004a16cc243833d06f20ea40418147003d00960128235033a24f401c8252801316f4112800900d216ba004c52b0ac60bd40d3800904861dea062c655005a193a061c2d502660592060c125024502a620580e0810b0edc04240438162010a041c0830cb210142a04083827e197404185bf0a06163431d4083909e150201ec57d0afe0d042b940318afa14fc004862c8033009401e850e802f080411d895305fa0a72006c13f000d002e0a780078ed21e3c006882b000e208440a81ed036a039400b87f8800f001c414800d10561e3c40a802101061fc4005881b002620543c781e3040a2072006c36f01dd001e0068815000e0064415400d926e001e3c78007104200c419e80a90fc6041a003c0c10fe20cf440a81b7015203943fc878f052e035c061800d0002078c0b3881d11e6206c003819903062394140824704c2096441240c1902a0a5c1f940a990521da43c7881500420354415409380260b5413d858f012622bc0608133076e11d405480c50ef2073c0f240c5826e052c12840c185aa11d40998184805b0b3401640a38ba21f2a04ec0b308d20bec27584d711ae124c1df85130362244a042c47303cd0086034809d11c60394042813301d221b446f810b02d6177c010409d806603a4042809d018201a204ec0a306f201a4042809d127a222c1cd813f041e008a051c379010a028a060c3cb02ad028e13f8287013b031420c80a2810b03440348133010a10c446f82df11c60b8413c886d03b50216034809d010a0304069843f0045030604e80690856107c0728085014624f4068813305ba21b40d780c104aa13b43df810511060702051c0a3022e070204ec06911b60272099c069026608e40e2413382661374034413388ee11d44a5412d8ef2226c0a086a104ba0d2a094c15d0025047e0e98012823308ac26d4103828a051c2c040c78836109c036407580ea031a07bc2030475033e151816d07ed0276072806a8057027401540c7813a128a05cc429083a01b2007c1f300250016007800508c2106c019817901d6065406380b9029d031e18980c701ed02e61b28118800b05e4002800f0172256c0a740cd8cda004a064c1d90025029621781a9014a1f9a016c103089a00b2062c42506f500b6225802c813b1be404e80cd0e7902763aa80e900661ca40be8734811f08d403440658ab6008e096812902660e2c01f88c50986033c01d823502d2008c47581630286037c07280c50a2a054c0c682a5055e1004047806508e602740b94065823e06fc032408f81920c04047893a831b22340b8c0fd0b99054e0a7814903ee11cc18083d708020584153888c8267054c49081330252054c490802311d605a40b885f70d021f4c35c417181fa04a20b4c0fd0dbd058e2cf85890ad21f4c2ca41538046022205fc2a5017d04b6202802311d604a407e812c82a3167c2c985f4825b16842fb86e50dbe050c06783a6825304a42028642825318cc01188eb025216d42bb80b10c8a11bc11282c1128613cc260817f027a1852094c5b502da1852080c1e5002503be49b8012819b07d4009405b82d2108200fc0b3009e0efc23384db050a016c27584e7000e141c250804f077e02cc14285fd08ce21e43de84f100b60e5419f801f090902de0cb8007082900b6016824f053d029613881b280d71994280406382f21e7a021c147107d010620e83b10371004e021820b00260f540ee815100c6010448d4043807614a2020c161008614a402080390259010e105815100260f5402181a700d60dbc03480ef004623ac0208517014a116c2118063016e0df41a1839280d7058407580dd0a52010601188eb0081010e0a8823b0486009426188eb01ba0102009c5290026010c01188eb00d604a401d8405041602dc03180a5039613cc2608171042205fa052c06300d60b0c021406b831a16c2031c3470c6d010e36980fd0c79004e0358005008618e423780a50a32187c00982a50b62084418d8062802701ac2948005014a14640208959065e140406f81cd01ca010c31c846f0b6205cc200831b0076101431a820b0026)) (q (ReplayFast.packedGroup 6 0xcc00b80eb01ba170c4508065003209f2011c021006603ac06e83090356007a010c01b004a005a00fc5c302f600060298000802b0c540324001802a039407183c7108a0e34419879d0ee20d64017800102ba2384269883503f202da003c11d000d000e001848a803b000c076401b8006148200bc0030a6100460018916801f000c120400d83aa0402003c1c1000d002e1ce83b102bd001e07d80038076003c001802907be001c0078029079204c2001c00d002e003c22c844d00060e5c199801100150036427800f08b2145c00185c302f6007c0a7813f0019005e00783c903d100461ee83b8801f213c0078003080a004401082e101ee0b7c14c806d08f2006c00b808108fd006e2028011001e008407b82a5000610141058517003605ec2e187ca80370a24204808d1119004600f80cd0006007c11a84d301d6003c20280cb05c20c54035400d87f60032007c01f001d002613f80a500c9000e00480110762000c0358665003a0522008c14f0005003600a80cf101d000e006800907621994001800b879200e2001c00908e6007c05c80eb12b2000c1f84009801204fc004812f08e61eb409880098416002400581611235002e0028011003e10141eb84730015004600f80630046001c00f814f0022006a011c00904162234152827e803705c406740098026002400f866c8013002423f80070292053c23983c906cd00460bb81a28013001400f8405004e006c0a7847307ae05dc0118265002200243434011800a101400d8027003e053c23983d702c205dc01187eb075e1014208820b0012168c3028693058e01c402d805f0882110c24b84990942055406c835709860dcc36d84fb0956036c172801103f9002623780fd0b76002409040278f8e006e00d8150802f069c00b811c8043033400fc0e500421014055401d88ba256200dc58b008a011c2e5401985f2043200ac0150c8a15f400c8617003604f41d6804708f612ec256811a803700640b786168033197c00d81770092197c00285bd0c46017c00a857d0c8a011430b813d0f8e053c0ad86570036058400c853f1192126c01584930082012c02780590c9a00c401a885b0c8e06f43ee401b8cbe00142de857d002a185c0b680a2802b006400a81a10cae006c32f863900ce15f200dc0150cae11c400c853f003605840bc8177003a16f200dc639003e005400c81a1004e006c449803104861df2013c01b076e005432b82db05a216f432980610b7a18e400c853f08e202d40b086b5080606ac013803302b1006e00d857c803b188c02f80b50c71006e04180150cae006429f86390342007c44484eb09261fcc00d862d0062090c496877d05b6251200dc0150032068404186570c2e013430e853f1112139c250863900361934461877910fe194c0c88641038e07ea00dc7f30032005432b81a1034a13c40028944802b012400a803d0b79005601f8019006e00c429f857d015e18e4130801b002a081c03f80930466194c326864100c2013c00e802d00e900fe16b82d5003616f201bc0370b7a02ec244814f0ed500de00c86390a7e00543af402d82da185a00dc65f0c72185c00c853f00ee15f200cc0570c8a006422380690b7a15f432b8471006d006603485bd0afa197c23280190cae0b0c00d401980ba01a42de80570c8a15f400c8303007e020c31c862d0c821f8424a84bf0c9a12d4016805480bb01a42de80570c8a01bc00c803f05aa0b3424486390c82197c329808b00ba0a4a037c2a500d216f42be865708e2006a034c0690032020a034c06f0afa051c30b816f08f612ec25c850709aa18e400f891880af15f404386570032020c02b84f70cbe185c1d5863880af15f400c808308d616f401bc639003e006e0398616803300640f58477006e006a00cc069000e195c0348019010a191200cc06908e215f40588057006e193401080190c72007c44681cb02c213cc0c384c10cbe11ec30b401b8c8a006c32b808780d202162be861702b612442de806f800a197a034c76d0af9006e32281eb003608b427083c10c5a18e43208189000e04d4096812b1096193201bc617006e11dc03440378c2e15f432b813d037e00dc2de40698afa02ec22380bd09c216f432f8653054a131a033c4f50c2d006617a820b0032157202bc0490afa006c32b812f116a14442758161092620f40f78944803704bc2be80b103d600fc03486390c82193400d80670c89006e316857d009e18e4320818b00de16f40228057091e064c00d808880df15f4002865f04ee185a034c03f0c8218e423b812f045a0e8c033812d0291019e23b80bb05d6019c2de88810cbd019e23b80bb05d602f42de865f00ab0a4c3294049803e18e2021c0f107d203ca01cc131000d009609e8006803f007c002802500720b14076403980ca009401c82bf0086007c01ec03d0176002a01ec0bb027d00e64ab8025909e007e0048049004a007c01c82b3059616e42de8563017a0dc40588083079a16a201cc2a500120124012801f0606170432f8581056a11bc0538655018a02f404183bf020606b4257806f07b1009600482c90b6a0b2c324401f803e0024165895680130a940048025058e00f41d086430072010e29e80ff0cad00e62bd80a70802010c1bc8039127e21b43d58114807303941b7865708de15ec04182f300aa019c04886a902fe) (q (ReplayFast.packedGroup 4 0x3407184c300060f9c1ef800900fa01ec03c834d000e1e9400d814905ce005402140078012001400e80330142060400d80c905ce00440324003801a038c261802100020c2448a80f301ea026c04a8007018209a400181c4801b00840058001000a00740068033114203ac03280df129e04a2000c02107ba0f8c089800b000a00740198007001a000407184c3079e09a40e2814900a210f413583bd00220402000c00101d500360b7801680170084019800f02260034003801301d60f3c134817b02ea006413183850cca10f404c800a80330e64174401381ba044c00f400d87ba044c01983c3008219940758263018e037c200800c801f00640078309122a004c239830101c60c82009c00f122a0c2400c802102f6038c28a80f30136039c0af400f804200640098023001e007400b82e70035008e0198363070a02a40bd400f80420024032827d0026008c012800f0066075c066400f859a003a012c3e70716130c04b80ad01be03744af402380420f9c01980c906c60a540eb838b0986025c05680dd081d004e01083df0032002401982b7070a0e2c00980650046047a009c021006600640bb843f05f200241ef801707ce067c087801280470b540074019804200cc07580df00460f9c00c81c303560ff404f82310212049c03240198042) (ReplayFast.packedGroup 0 0x840a780010016001400e8021002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13005 : (runProg 6 (evenMask 217) (s13005,get4 s13005 0) p13005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h76 h82 h84 h87 h88 h90 h96 h102 h108 h114 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u86 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90) u114 114)
  have u66 := (R (R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90) u114 114)
  have u22 := (R u86 Z1076 86)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s13005 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z7592 u44 44) u98 98) u108 108),(R u1 Z8 1),(R u1 Z8 1)⟩,Z2004,(R u127 Z3153 127),Z5183⟩,⟨⟨(R Z720 u74 74),(R (R Z7836 u44 44) u108 108),(R Z720 u74 74),(R Z720 u74 74)⟩,Z2189,Z3320,(R (R Z5569 u90 90) u120 120)⟩,⟨Z1236,(R Z2501 u108 108),Z3829,(R Z6120 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u63 Z2811 63),(R (R Z4936 u76 76) u84 84),(R (R (R Z6891 u70 70) u74 74) u98 98)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z7668 u44 44) u108 108),(R u15 Z318 15),(R u15 Z318 15)⟩,Z2042,Z3212,(R Z5254 u84 84)⟩,⟨(R u79 Z753 79),Z2345,Z3460,Z5764⟩,⟨Z1369,(R u49 Z2549 49),(R (R Z4734 u76 76) u84 84),Z6420⟩,⟨(R (R Z1813 u67 67) u97 97),(R u113 Z2953 113),(R (R Z5039 u76 76) u120 120),(R (R Z6994 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z7717,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z2080 u102 102) u120 120),(R u63 Z3232 63),(R (R Z5289 u84 84) u120 120)⟩,⟨(R u49 (R u1 Z827 1) 49),Z2363,Z3619,(R Z5806 u102 102)⟩,⟨Z1410,Z2664,(R Z4782 u84 84),(R Z6568 u98 98)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R u63 Z3025 63),(R Z5072 u84 84),(R Z7100 u74 74)⟩⟩,⟨⟨⟨(R u15 Z622 15),(R (R (R Z7759 u44 44) u98 98) u108 108),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2136,(R u63 Z3265 63),(R Z5312 u84 84)⟩,⟨(R u86 Z1058 86),(R Z2400 u102 102),Z3735,Z5849⟩,⟨Z1500,(R u113 Z2733 113),(R Z4902 u120 120),(R (R Z6744 u68 68) u74 74)⟩,⟨Z1930,Z3108,Z5156,(R (R (R Z7158 u44 44) u74 74) u108 108)⟩⟩⟩,⟨⟨⟨⟨Z159,Z7636,Z159,Z159⟩,Z2029,(R u127 Z3164 127),(R Z5190 u120 120)⟩,⟨⟨(R u15 Z727 15),(R (R Z7846 u44 44) u108 108),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2230,Z3359,(R (R Z5584 u90 90) u120 120)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u90 90),(R Z2505 u108 108),Z3861,(R Z6140 u74 74)⟩,⟨Z1723,(R u127 (R u87 Z2850 87) 127),(R (R Z4972 u76 76) u90 90),(R (R Z6961 u70 70) u98 98)⟩⟩,⟨⟨⟨Z353,(R (R Z7679 u44 44) u108 108),Z353,Z353⟩,Z2046,Z3216,(R Z5270 u84 84)⟩,⟨(R u15 Z760 15),Z2350,Z3498,(R Z5783 u120 120)⟩,⟨(R Z1390 u95 95),(R u113 Z2621 113),(R (R Z4748 u76 76) u120 120),(R (R Z6475 u44 44) u108 108)⟩,⟨Z1819,Z2965,(R (R Z5059 u84 84) u90 90),(R (R Z7000 u70 70) u98 98)⟩⟩,⟨⟨⟨Z478,Z7730,Z478,Z478⟩,Z2096,(R u63 (R Z3247 u31 31) 63),(R Z5297 u84 84)⟩,⟨(R u87 Z961 87),Z2367,Z3635,(R Z5810 u102 102)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z2670,(R Z4859 u102 102),Z6628⟩,⟨Z1885,(R u127 Z3051 127),(R Z5108 u90 90),(R Z7121 u74 74)⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),(R Z7764 u98 98),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z2144,(R u63 Z3270 63),(R Z5528 u90 90)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u63 (R u15 Z2420 15) 63),Z3759,(R (R Z5960 u68 68) u74 74)⟩,⟨Z1506,(R u113 Z2744 113),(R Z4914 u76 76),(R (R (R Z6824 u44 44) u68 68) u108 108)⟩,⟨Z1934,(R Z3118 u108 108),(R Z5160 u102 102),(R (R (R Z7165 u44 44) u74 74) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R Z7644 u98 98),(R u1 Z206 1),(R u1 Z206 1)⟩,Z2033,Z3177,(R (R Z5225 u84 84) u90 90)⟩,⟨(R u79 Z742 79),Z2300,Z3433,(R (R Z5677 u102 102) u120 120)⟩,⟨Z1298,(R u113 Z2530 113),Z3868,(R Z6168 u74 74)⟩,⟨Z1765,(R u24 Z2878 24),(R Z5001 u76 76),(R Z6978 u70 70)⟩⟩,⟨⟨⟨Z366,(R (R (R Z7692 u44 44) u98 98) u108 108),Z366,Z366⟩,Z2050,Z3220,(R (R Z5277 u84 84) u102 102)⟩,⟨(R u32 (R u15 Z764 15) 32),Z2355,Z3579,(R (R Z5793 u102 102) u120 120)⟩,⟨(R u32 Z1395 32),(R u113 Z2632 113),(R (R Z4770 u84 84) u90 90),Z6504⟩,⟨Z1828,Z2992,(R (R Z5064 u84 84) u102 102),(R Z7014 u70 70)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R Z7744 u98 98),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2112,(R u127 Z3251 127),(R Z5303 u84 84)⟩,⟨Z980,Z2380,Z3654,(R (R Z5814 u102 102) u120 120)⟩,⟨(R Z1468 u31 31),(R (R (R Z2696 u84 84) u114 114) u120 120),(R Z4872 u102 102),(R (R Z6676 u44 44) u108 108)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u102 102),(R u127 Z3062 127),Z5120,(R (R (R (R Z7132 u44 44) u74 74) u98 98) u108 108)⟩⟩,⟨⟨⟨Z692,(R (R Z7788 u44 44) u108 108),Z692,Z692⟩,Z2154,(R u63 (R u32 Z3274 32) 63),(R Z5547 u90 90)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R u127 (R u79 Z2446 79) 127),Z3763,(R Z6028 u68 68)⟩,⟨(R u32 Z1516 32),Z2767,(R (R Z4924 u76 76) u84 84),(R (R (R Z6834 u44 44) u68 68) u108 108)⟩,⟨Z1941,(R Z3122 u108 108),(R Z5164 u102 102),(R (R Z7338 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u22 22),(R Z7650 u98 98),(R (R Z272 u2 2) u22 22),(R (R Z272 u2 2) u22 22)⟩,Z2038,Z3208,(R (R Z5233 u84 84) u90 90)⟩,⟨(R u79 Z747 79),Z2329,Z3452,(R Z5753 u102 102)⟩,⟨Z1307,(R u49 Z2542 49),Z3881,Z6348⟩,⟨Z1789,(R u113 Z2943 113),(R (R Z5025 u76 76) u102 102),(R Z6985 u70 70)⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z7710,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,Z2074,Z3226,(R (R (R Z5282 u84 84) u102 102) u120 120)⟩,⟨(R u79 Z786 79),Z2359,Z3615,(R (R Z5799 u102 102) u120 120)⟩,⟨Z1404,(R u113 Z2636 113),(R Z4777 u84 84),Z6528⟩,⟨Z1837,(R (R Z3013 u90 90) u114 114),(R Z5068 u84 84),(R (R (R Z7029 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R Z589 u44 44),(R Z7752 u98 98),(R Z589 u44 44),(R Z589 u44 44)⟩,(R (R Z2131 u73 73) u97 97),(R u127 Z3257 127),(R Z5308 u84 84)⟩,⟨Z1023,Z2390,Z3708,(R Z5820 u120 120)⟩,⟨(R Z1495 u95 95),(R u49 Z2719 49),(R Z4880 u120 120),(R (R Z6688 u44 44) u108 108)⟩,⟨Z1925,(R Z3096 u44 44),Z5136,(R (R (R Z7147 u44 44) u74 74) u108 108)⟩⟩,⟨⟨⟨Z707,Z7813,Z707,Z707⟩,Z2168,(R (R Z3316 u96 96) u120 120),(R (R Z5555 u90 90) u102 102)⟩,⟨(R (R u87 Z1181 87) u95 95),Z2478,Z3794,(R (R (R Z6083 u44 44) u70 70) u108 108)⟩,⟨(R u86 Z1546 86),(R u86 Z2788 86),(R (R Z4931 u76 76) u84 84),(R (R (R Z6851 u44 44) u68 68) u108 108)⟩,⟨Z1977,(R u63 Z3128 63),Z5176,(R (R Z7429 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z7595 u98 98),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z2006,(R u127 Z3154 127),Z5186⟩,⟨⟨(R Z721 u70 70),Z7839,(R Z721 u70 70),(R Z721 u70 70)⟩,(R Z2212 u44 44),Z3325,(R Z5571 u90 90)⟩,⟨Z1274,(R Z2502 u108 108),Z3830,(R Z6128 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u63 Z2814 63),(R (R Z4966 u76 76) u90 90),(R (R Z6893 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u87 (R u79 Z334 79) 87),Z7672,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,Z2043,Z3213,(R (R Z5255 u84 84) u120 120)⟩,⟨(R u79 Z755 79),Z2347,Z3462,(R Z5765 u120 120)⟩,⟨Z1375,(R u49 Z2597 49),(R (R Z4737 u76 76) u90 90),Z6428⟩,⟨(R (R Z1814 u67 67) u97 97),(R u113 Z2955 113),(R (R Z5051 u76 76) u120 120),(R (R (R (R Z6996 u44 44) u70 70) u98 98) u108 108)⟩⟩,⟨⟨⟨Z471,(R (R Z7723 u44 44) u108 108),Z471,Z471⟩,(R (R Z2082 u102 102) u120 120),(R u63 Z3234 63),(R Z5294 u84 84)⟩,⟨(R u49 (R u1 Z830 1) 49),Z2364,Z3620,(R Z5807 u102 102)⟩,⟨(R u32 Z1411 32),Z2665,(R Z4783 u84 84),(R (R Z6584 u44 44) u108 108)⟩,⟨(R (R Z1869 u68 68) u108 108),(R u127 Z3045 127),(R Z5103 u90 90),(R (R (R Z7102 u44 44) u74 74) u108 108)⟩⟩,⟨⟨⟨(R u15 Z634 15),(R (R (R Z7760 u44 44) u98 98) u108 108),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2141,(R u63 Z3267 63),(R Z5514 u90 90)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2401,Z3739,(R Z5850 u120 120)⟩,⟨(R u32 Z1501 32),(R u113 Z2738 113),(R (R Z4904 u76 76) u84 84),(R Z6767 u68 68)⟩,⟨Z1931,Z3110,(R Z5157 u102 102),(R Z7159 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R (R Z7638 u44 44) u108 108),(R Z164 u2 2),(R Z164 u2 2)⟩,Z2030,(R u127 Z3165 127),Z5192⟩,⟨⟨(R u15 Z731 15),(R (R Z7848 u44 44) u108 108),(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z2238 u108 108),Z3372,(R Z5621 u102 102)⟩,⟨Z1291,(R u49 Z2510 49),Z3863,(R Z6148 u74 74)⟩,⟨(R Z1735 u2 2),(R u127 (R u87 Z2852 87) 127),(R (R Z4975 u76 76) u90 90),(R (R Z6972 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u24 Z356 24),(R (R Z7680 u44 44) u108 108),(R u24 Z356 24),(R u24 Z356 24)⟩,Z2047,Z3217,(R Z5273 u84 84)⟩,⟨(R u32 (R u15 Z761 15) 32),Z2351,Z3517,(R Z5789 u102 102)⟩,⟨(R Z1392 u95 95),(R u113 Z2622 113),(R Z4751 u84 84),(R (R Z6476 u44 44) u108 108)⟩,⟨Z1821,Z2978,(R Z5060 u84 84),(R Z7009 u70 70)⟩⟩,⟨⟨⟨Z512,(R (R (R Z7736 u44 44) u98 98) u108 108),Z512,Z512⟩,Z2107,(R u127 Z3248 127),(R Z5299 u84 84)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z2368,Z3641,(R (R Z5811 u102 102) u120 120)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z2671,Z4864,(R (R Z6636 u44 44) u108 108)⟩,⟨Z1894,(R u127 Z3056 127),(R Z5111 u90 90),(R (R (R Z7123 u44 44) u74 74) u108 108)⟩⟩,⟨⟨⟨Z671,(R Z7765 u98 98),Z671,Z671⟩,Z2145,(R u63 (R u32 Z3271 32) 63),(R (R Z5529 u90 90) u120 120)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),(R u63 (R u15 Z2421 15) 63),Z3760,(R Z5980 u68 68)⟩,⟨Z1507,(R u113 Z2745 113),(R Z4917 u76 76),(R Z6825 u68 68)⟩,⟨Z1936,Z3119,(R Z5161 u102 102),(R (R (R Z7166 u44 44) u74 74) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),(R Z7645 u98 98),(R u1 Z213 1),(R u1 Z213 1)⟩,Z2034,Z3195,(R (R (R Z5226 u84 84) u90 90) u102 102)⟩,⟨(R u79 Z743 79),Z2319,Z3434,(R Z5702 u120 120)⟩,⟨Z1300,(R u113 Z2531 113),Z3874,(R (R Z6276 u44 44) u108 108)⟩,⟨Z1770,Z2880,(R Z5017 u76 76),(R Z6980 u70 70)⟩⟩,⟨⟨⟨(R u24 Z369 24),(R Z7695 u98 98),(R u24 Z369 24),(R u24 Z369 24)⟩,Z2061,Z3223,(R (R Z5278 u84 84) u102 102)⟩,⟨(R u15 Z765 15),Z2356,Z3589,(R Z5795 u102 102)⟩,⟨(R u32 Z1399 32),(R u113 Z2633 113),(R Z4774 u84 84),Z6512⟩,⟨Z1830,Z2994,(R Z5065 u84 84),(R Z7015 u70 70)⟩⟩,⟨⟨⟨Z579,(R Z7746 u98 98),Z579,Z579⟩,Z2115,(R u127 Z3253 127),(R (R Z5304 u84 84) u120 120)⟩,⟨(R u24 Z987 24),Z2384,Z3661,(R (R Z5815 u102 102) u120 120)⟩,⟨(R Z1470 u31 31),(R (R (R Z2699 u84 84) u114 114) u120 120),(R (R Z4873 u102 102) u120 120),(R (R Z6680 u44 44) u108 108)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u102 102),(R u127 Z3063 127),(R Z5129 u102 102),(R (R Z7133 u74 74) u98 98)⟩⟩,⟨⟨⟨Z694,Z7801,Z694,Z694⟩,Z2155,(R u127 Z3291 127),(R Z5550 u90 90)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R u127 (R u79 Z2447 79) 127),Z3764,(R (R Z6032 u70 70) u74 74)⟩,⟨Z1519,(R Z2775 u22 22),(R (R Z4927 u76 76) u84 84),(R Z6836 u68 68)⟩,⟨Z1942,(R Z3123 u108 108),Z5173,Z7340⟩⟩⟩,⟨⟨⟨⟨Z300,(R (R Z7655 u44 44) u108 108),Z300,Z300⟩,Z2039,Z3209,(R (R Z5238 u84 84) u102 102)⟩,⟨(R u79 Z748 79),Z2342,Z3454,(R Z5757 u102 102)⟩,⟨(R Z1314 u18 18),(R u49 Z2543 49),(R Z4121 u84 84),Z6408⟩,⟨Z1796,(R u113 Z2946 113),(R (R (R Z5026 u76 76) u102 102) u120 120),(R (R (R Z6987 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R (R Z7713 u44 44) u108 108),(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,(R (R Z2077 u102 102) u120 120),Z3227,(R (R Z5283 u84 84) u102 102)⟩,⟨(R u79 Z788 79),Z2360,Z3616,(R Z5801 u102 102)⟩,⟨(R u32 Z1405 32),Z2645,(R Z4779 u84 84),Z6532⟩,⟨(R Z1839 u44 44),(R (R Z3015 u90 90) u114 114),(R Z5069 u84 84),(R (R (R Z7030 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R Z590 u44 44),(R (R (R Z7754 u44 44) u98 98) u108 108),(R Z590 u44 44),(R Z590 u44 44)⟩,(R (R Z2133 u73 73) u97 97),(R u127 Z3258 127),(R Z5309 u84 84)⟩,⟨(R (R Z1046 u22 22) u23 23),Z2393,Z3716,(R Z5832 u120 120)⟩,⟨(R Z1496 u95 95),(R u113 Z2727 113),(R Z4886 u120 120),Z6712⟩,⟨Z1927,Z3099,Z5137,(R Z7150 u74 74)⟩⟩,⟨⟨⟨Z713,Z7817,Z713,Z713⟩,(R (R (R Z2184 u74 74) u98 98) u108 108),Z3317,(R (R (R Z5556 u90 90) u102 102) u120 120)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z2479 u44 44),Z3810,(R (R (R Z6084 u44 44) u70 70) u108 108)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R Z4933 u76 76) u84 84),(R (R (R Z6864 u44 44) u68 68) u108 108)⟩,⟨Z1999,(R u63 Z3140 63),Z5177,(R (R Z7439 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z7617,(R u1 Z91 1),(R u1 Z91 1)⟩,Z2009,(R u127 Z3162 127),(R Z5187 u120 120)⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z7844 u44 44) u108 108),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,(R Z2214 u44 44),Z3351,(R Z5577 u90 90)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R Z2503 u108 108),Z3854,(R (R Z6132 u74 74) u98 98)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u127 (R u87 Z2847 87) 127),(R (R Z4969 u76 76) u90 90),(R (R (R (R Z6896 u44 44) u70 70) u74 74) u108 108)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z7673 u44 44) u108 108),(R u79 Z335 79),(R u79 Z335 79)⟩,Z2044,Z3214,(R (R Z5268 u84 84) u102 102)⟩,⟨(R (R u79 Z757 79) u95 95),Z2348,Z3463,(R Z5771 u120 120)⟩,⟨Z1376,(R u49 Z2598 49),(R Z4738 u76 76),Z6444⟩,⟨(R (R Z1817 u67 67) u97 97),(R u113 Z2956 113),(R Z5052 u76 76),(R (R Z6997 u70 70) u98 98)⟩⟩,⟨⟨⟨Z472,(R (R Z7724 u44 44) u108 108),Z472,Z472⟩,Z2083,(R u63 Z3237 63),(R (R Z5295 u84 84) u120 120)⟩,⟨Z917,Z2365,Z3632,(R (R Z5808 u102 102) u120 120)⟩,⟨(R u32 Z1412 32),Z2666,(R Z4819 u90 90),Z6600⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R u127 Z3049 127),(R Z5105 u90 90),(R Z7111 u74 74)⟩⟩,⟨⟨⟨(R u79 Z647 79),(R (R (R Z7761 u44 44) u98 98) u108 108),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2142,(R u63 (R u32 Z3268 32) 63),(R Z5519 u90 90)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u63 (R u15 Z2411 15) 63),Z3756,(R Z5851 u120 120)⟩,⟨(R u32 Z1503 32),(R u113 Z2739 113),(R Z4909 u76 76),(R (R (R Z6774 u44 44) u68 68) u108 108)⟩,⟨Z1932,Z3112,(R Z5158 u102 102),(R Z7162 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z7640,(R u1 Z200 1),(R u1 Z200 1)⟩,Z2031,(R u127 Z3166 127),(R (R Z5222 u84 84) u90 90)⟩,⟨(R u15 Z732 15),(R Z2240 u108 108),Z3380,(R Z5663 u102 102)⟩,⟨Z1294,(R u49 Z2514 49),Z3864,(R (R (R Z6152 u44 44) u74 74) u108 108)⟩,⟨(R Z1736 u2 2),(R u24 Z2872 24),(R (R Z4977 u76 76) u90 90),(R Z6974 u70 70)⟩⟩,⟨⟨⟨(R u24 Z359 24),Z7683,(R u24 Z359 24),(R u24 Z359 24)⟩,Z2048,Z3218,(R (R Z5274 u84 84) u120 120)⟩,⟨(R u15 Z762 15),Z2352,Z3566,(R Z5791 u102 102)⟩,⟨(R Z1393 u95 95),(R u113 Z2623 113),(R Z4754 u90 90),(R Z6496 u98 98)⟩,⟨Z1822,Z2984,(R Z5061 u84 84),(R (R (R Z7011 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R Z7741 u98 98),(R u15 Z518 15),(R u15 Z518 15)⟩,Z2108,(R u127 Z3249 127),(R (R Z5300 u84 84) u120 120)⟩,⟨(R u24 Z976 24),Z2375,Z3642,(R Z5812 u102 102)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z2681,(R Z4865 u120 120),(R (R Z6656 u44 44) u108 108)⟩,⟨Z1911,(R u127 Z3057 127),(R (R Z5112 u90 90) u120 120),(R (R Z7129 u74 74) u98 98)⟩⟩,⟨⟨⟨Z688,(R Z7768 u98 98),Z688,Z688⟩,Z2146,(R u63 Z3272 63),(R Z5531 u90 90)⟩,⟨(R u87 Z1168 87),(R u127 (R u79 Z2437 79) 127),Z3761,(R Z5988 u68 68)⟩,⟨(R u32 Z1512 32),Z2750,(R Z4920 u76 76),(R Z6826 u68 68)⟩,⟨Z1937,(R Z3120 u108 108),(R (R Z5162 u102 102) u120 120),(R Z7167 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z262,(R (R (R Z7647 u44 44) u98 98) u108 108),Z262,Z262⟩,Z2035,Z3199,(R (R Z5228 u84 84) u90 90)⟩,⟨(R u79 Z744 79),Z2326,Z3437,Z5704⟩,⟨Z1301,(R u113 Z2534 113),Z3875,Z6300⟩,⟨Z1782,(R u49 Z2920 49),(R (R Z5022 u76 76) u102 102),(R (R Z6982 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u24 Z372 24),Z7703,(R u24 Z372 24),(R u24 Z372 24)⟩,Z2063,Z3224,(R (R Z5280 u84 84) u102 102)⟩,⟨(R u15 Z767 15),Z2357,Z3613,(R Z5797 u102 102)⟩,⟨(R u32 Z1400 32),(R u113 Z2634 113),(R (R Z4775 u84 84) u102 102),(R (R Z6515 u44 44) u108 108)⟩,⟨Z1831,Z2997,(R Z5066 u84 84),(R Z7020 u70 70)⟩⟩,⟨⟨⟨Z586,(R Z7747 u98 98),Z586,Z586⟩,Z2121,(R u127 Z3254 127),(R Z5306 u84 84)⟩,⟨(R u24 Z988 24),Z2386,Z3680,(R Z5816 u102 102)⟩,⟨(R Z1471 u31 31),(R u49 Z2706 49),(R Z4875 u102 102),(R (R Z6683 u44 44) u108 108)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u102 102),Z3071,Z5134,(R (R Z7135 u74 74) u98 98)⟩⟩,⟨⟨⟨Z695,(R (R Z7810 u44 44) u108 108),Z695,Z695⟩,Z2156,(R u127 Z3293 127),(R (R Z5552 u90 90) u102 102)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z2454,Z3765,(R Z6052 u70 70)⟩,⟨(R u86 Z1534 86),(R Z2776 u22 22),(R (R (R Z4928 u76 76) u84 84) u102 102),(R Z6837 u68 68)⟩,⟨Z1943,Z3124,Z5174,(R (R (R Z7357 u44 44) u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z309 15),(R (R Z7662 u44 44) u108 108),(R u15 Z309 15),(R u15 Z309 15)⟩,Z2040,Z3210,(R (R Z5244 u84 84) u120 120)⟩,⟨(R u79 Z750 79),Z2343,Z3456,(R (R Z5758 u102 102) u120 120)⟩,⟨(R Z1364 u31 31),(R u49 Z2544 49),(R Z4123 u84 84),(R Z6412 u98 98)⟩,⟨Z1797,(R u113 Z2947 113),(R (R Z5027 u76 76) u102 102),(R Z6990 u70 70)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u88 88),Z7715,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,(R Z2078 u102 102),Z3228,(R (R Z5284 u84 84) u102 102)⟩,⟨(R u79 Z793 79),Z2361,Z3617,(R Z5802 u102 102)⟩,⟨(R u32 Z1406 32),Z2647,(R Z4780 u84 84),(R (R (R Z6551 u44 44) u98 98) u108 108)⟩,⟨Z1850,(R (R Z3016 u90 90) u114 114),(R (R Z5070 u84 84) u120 120),(R Z7032 u70 70)⟩⟩,⟨⟨⟨(R Z591 u44 44),(R Z7755 u98 98),(R Z591 u44 44),(R Z591 u44 44)⟩,(R (R Z2134 u73 73) u97 97),(R u127 Z3260 127),(R (R Z5310 u84 84) u120 120)⟩,⟨(R u87 (R u86 Z1051 86) 87),(R Z2396 u102 102),Z3719,Z5843⟩,⟨(R Z1497 u95 95),(R u113 Z2731 113),(R Z4898 u120 120),(R (R Z6720 u68 68) u70 70)⟩,⟨Z1928,Z3101,(R Z5148 u102 102),(R (R (R Z7153 u44 44) u74 74) u108 108)⟩⟩,⟨⟨⟨(R (R Z718 u70 70) u74 74),(R (R Z7824 u44 44) u108 108),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,(R (R (R Z2186 u74 74) u98 98) u108 108),Z3318,(R (R Z5558 u90 90) u102 102)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z2494,Z3813,(R Z6100 u70 70)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z2806,(R (R (R Z4934 u76 76) u84 84) u120 120),(R Z6865 u68 68)⟩,⟨Z2001,(R u127 Z3151 127),Z5178,Z7581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),(R (R Z7626 u44 44) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,Z2028,(R u127 Z3163 127),Z5189⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z7845 u44 44) u108 108),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,Z2229,Z3352,(R (R Z5581 u90 90) u120 120)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u90 90),Z2504,Z3860,(R Z6136 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u127 Z2849 127),(R (R (R Z4970 u76 76) u90 90) u102 102),(R (R Z6899 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z7678 u44 44) u108 108),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,Z2045,Z3215,(R Z5269 u84 84)⟩,⟨(R u15 Z759 15),Z2349,Z3465,Z5772⟩,⟨(R Z1389 u95 95),(R u49 Z2610 49),(R Z4744 u76 76),Z6448⟩,⟨Z1818,(R u113 Z2958 113),(R (R Z5054 u76 76) u120 120),(R (R Z6999 u70 70) u98 98)⟩⟩,⟨⟨⟨Z475,(R (R Z7726 u44 44) u108 108),Z475,Z475⟩,Z2087,(R u63 Z3241 63),(R Z5296 u84 84)⟩,⟨(R Z940 u23 23),Z2366,Z3633,(R Z5809 u102 102)⟩,⟨(R u32 Z1413 32),Z2667,(R (R Z4823 u90 90) u120 120),(R (R Z6612 u44 44) u108 108)⟩,⟨Z1873,(R u127 Z3050 127),(R (R Z5106 u90 90) u102 102),(R (R (R Z7113 u44 44) u74 74) u108 108)⟩⟩,⟨⟨⟨(R u79 Z660 79),(R (R (R Z7762 u44 44) u98 98) u108 108),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2143,(R u63 Z3269 63),(R (R Z5523 u90 90) u102 102)⟩,⟨(R u86 Z1111 86),(R u63 (R u15 Z2417 15) 63),Z3758,Z5865⟩,⟨(R u32 Z1504 32),(R u113 Z2743 113),(R (R Z4912 u76 76) u102 102),(R Z6818 u68 68)⟩,⟨Z1933,Z3115,(R Z5159 u102 102),(R (R (R Z7163 u44 44) u74 74) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z7641,(R u1 Z201 1),(R u1 Z201 1)⟩,Z2032,Z3175,(R (R Z5223 u84 84) u90 90)⟩,⟨(R (R u15 Z741 15) u31 31),Z2241,Z3432,(R Z5676 u102 102)⟩,⟨Z1295,(R u49 Z2524 49),Z3866,(R Z6164 u74 74)⟩,⟨(R Z1737 u2 2),(R u24 Z2875 24),(R Z4989 u76 76),(R (R (R Z6977 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R u24 Z365 24),(R Z7689 u98 98),(R u24 Z365 24),(R u24 Z365 24)⟩,Z2049,Z3219,(R Z5276 u84 84)⟩,⟨(R u15 Z763 15),Z2353,Z3575,(R Z5792 u102 102)⟩,⟨Z1394,(R u113 Z2624 113),Z4761,Z6500⟩,⟨Z1825,Z2985,(R Z5063 u84 84),(R Z7012 u70 70)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R (R (R Z7743 u44 44) u98 98) u108 108),(R u15 Z519 15),(R u15 Z519 15)⟩,Z2110,(R u127 Z3250 127),(R Z5302 u84 84)⟩,⟨(R u24 Z977 24),Z2377,Z3651,(R Z5813 u102 102)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R Z2695 u84 84) u114 114) u120 120),(R Z4868 u102 102),Z6672⟩,⟨(R (R Z1918 u97 97) u102 102),(R u127 Z3061 127),(R Z5114 u90 90),(R (R Z7131 u74 74) u98 98)⟩⟩,⟨⟨⟨Z690,(R (R Z7777 u44 44) u108 108),Z690,Z690⟩,Z2153,(R u63 (R u32 Z3273 32) 63),(R (R Z5542 u90 90) u102 102)⟩,⟨(R u87 Z1174 87),(R u127 (R u79 Z2443 79) 127),Z3762,(R (R (R Z6012 u44 44) u68 68) u108 108)⟩,⟨(R u32 Z1513 32),Z2753,(R (R (R Z4923 u76 76) u84 84) u90 90),(R Z6832 u68 68)⟩,⟨Z1940,(R Z3121 u108 108),(R Z5163 u102 102),(R Z7169 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u22 22),(R Z7648 u98 98),(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,Z2036,Z3200,(R (R (R Z5232 u84 84) u90 90) u120 120)⟩,⟨(R u79 Z746 79),Z2327,Z3451,Z5707⟩,⟨Z1304,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3880,Z6308⟩,⟨Z1788,(R u113 Z2940 113),(R (R Z5024 u76 76) u102 102),(R Z6984 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R (R Z7707 u44 44) u108 108),(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,Z2065,Z3225,(R (R Z5281 u84 84) u102 102)⟩,⟨(R u32 (R u15 Z768 15) 32),Z2358,Z3614,(R Z5798 u102 102)⟩,⟨(R u32 Z1401 32),(R u113 Z2635 113),(R Z4776 u84 84),(R (R Z6516 u44 44) u108 108)⟩,⟨Z1834,Z3003,(R Z5067 u84 84),(R (R (R Z7027 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R Z588 u44 44),(R (R (R Z7749 u44 44) u98 98) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z2130 u97 97),(R u127 Z3255 127),(R (R Z5307 u84 84) u120 120)⟩,⟨(R u24 Z989 24),Z2387,Z3697,Z5819⟩,⟨(R Z1494 u95 95),(R u49 Z2707 49),Z4879,(R (R Z6684 u44 44) u108 108)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z3094 u44 44),(R Z5135 u120 120),(R (R Z7136 u74 74) u98 98)⟩⟩,⟨⟨⟨Z697,(R (R Z7811 u44 44) u108 108),Z697,Z697⟩,(R Z2162 u44 44),(R u127 Z3296 127),(R (R Z5554 u90 90) u102 102)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z2477 u44 44),Z3773,(R Z6060 u70 70)⟩,⟨(R u86 Z1535 86),(R Z2778 u22 22),(R (R Z4930 u76 76) u84 84),(R (R (R (R Z6843 u44 44) u68 68) u98 98) u108 108)⟩,⟨Z1944,(R u63 Z3127 63),(R Z5175 u120 120),(R (R Z7389 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z315 15),Z7663,(R u15 Z315 15),(R u15 Z315 15)⟩,Z2041,Z3211,(R (R Z5249 u84 84) u102 102)⟩,⟨(R u79 Z751 79),Z2344,Z3458,(R Z5760 u102 102)⟩,⟨(R Z1366 u31 31),(R u49 Z2547 49),(R Z4733 u76 76),Z6416⟩,⟨Z1799,(R u113 Z2952 113),(R Z5038 u76 76),(R (R Z6993 u70 70) u98 98)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u88 88),Z7716,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,(R (R Z2079 u102 102) u120 120),Z3229,(R Z5288 u84 84)⟩,⟨(R (R Z810 u76 76) u96 96),Z2362,Z3618,(R Z5803 u102 102)⟩,⟨(R u32 Z1407 32),Z2658,(R (R Z4781 u84 84) u120 120),(R (R (R Z6552 u44 44) u98 98) u108 108)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R u63 Z3024 63),(R Z5071 u84 84),(R Z7036 u70 70)⟩⟩,⟨⟨⟨(R u15 Z621 15),(R Z7758 u98 98),(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z2135 u73 73) u97 97),(R u127 (R Z3263 u95 95) 127),(R (R Z5311 u84 84) u120 120)⟩,⟨(R u87 (R u86 Z1053 86) 87),(R Z2398 u102 102),Z3724,(R Z5847 u120 120)⟩,⟨(R Z1499 u95 95),(R u113 Z2732 113),(R Z4901 u120 120),(R (R Z6727 u68 68) u70 70)⟩,⟨Z1929,Z3106,Z5153,(R Z7157 u74 74)⟩⟩,⟨⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z7825 u44 44) u108 108),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R (R (R Z2188 u74 74) u98 98) u108 108),Z3319,(R Z5568 u90 90)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z2495,Z3817,(R Z6112 u74 74)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R u63 Z2808 63),(R (R Z4935 u76 76) u84 84),(R (R (R Z6875 u44 44) u68 68) u108 108)⟩,⟨Z2002,(R u127 Z3152 127),Z5179,(R (R Z7583 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13005 ok13005)
