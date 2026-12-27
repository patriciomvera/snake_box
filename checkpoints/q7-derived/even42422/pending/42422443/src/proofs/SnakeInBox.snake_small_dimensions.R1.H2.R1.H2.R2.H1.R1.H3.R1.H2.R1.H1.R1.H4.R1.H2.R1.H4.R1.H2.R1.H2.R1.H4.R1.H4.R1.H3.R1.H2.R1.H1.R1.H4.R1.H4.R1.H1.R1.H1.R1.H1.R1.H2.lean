import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s18914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449560) (lf 57349) (lf 57349)) (node (lf 1044928033423917192) (lf 15570821224) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1990887) (lf 3178789)) (node (node (lf 11342520453) (lf 138549740404832) (lf 11342520453) (lf 11342520453)) (node (lf 855784546461073558) (lf 107761266884616) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040943787) (lf 3359067)) (node (node (lf 3422724115) (lf 138552290541646) (lf 3422724115) (lf 3422724115)) (node (lf 13893165191) (lf 97867675353126) (lf 13893165191) (lf 13893165191)) (lf 68727597867109) (lf 1335320)) (node (node (lf 86441664369572614215221262) (lf 122605479264276) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810629) (lf 129757136912476) (lf 1810629) (lf 1810629)) (lf 2105591) (lf 85771570872336))) (node (node (node (lf 1597579) (lf 7084369465202851627036) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 122610311200824) (lf 59926403964941) (lf 59926403964941)) (lf 7852564517) (lf 3309875)) (node (node (lf 13624270987) (lf 7600923345159537033262) (lf 13624270987) (lf 13624270987)) (node (lf 12550758555) (lf 747674507715854348) (lf 12550758555) (lf 12550758555)) (lf 1957999) (lf 3178857)) (node (node (lf 1243008891726479364) (lf 113256140816462) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12175328513094792527882) (lf 120957688315946) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986896983) (lf 11275624492)) (node (node (lf 2214830105) (lf 891817740586237988) (lf 2214830105) (lf 2214830105)) (lf 67626206978131) (lf 8658067553) (lf 131951059927056))) (node (node (node (lf 10000375941) (lf 927827290917290012) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 990900782491205702) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6912794663) (lf 3506497)) (node (node (lf 85771370446980) (lf 119858981978166) (lf 85771370446980) (lf 85771370446980)) (node (lf 516143) (lf 93468420816916) (lf 516143) (lf 516143)) (lf 1974385) (lf 3277173)) (node (node (lf 31337759285257) (lf 1004392885984198664) (lf 31337759285257) (lf 31337759285257)) (node (lf 43435743043599) (lf 13288128568) (lf 43435743043599) (lf 43435743043599)) (lf 8389615731) (lf 864791194952532022)) (node (node (lf 352291) (lf 122606687027238) (lf 352291) (lf 352291)) (lf 68725718605853) (lf 3285391) (lf 11275075608))) (node (node (node (lf 11208302727) (lf 12886278208) (lf 11208302727) (lf 11208302727)) (node (lf 16443138213) (lf 1099000919389798492) (lf 16443138213) (lf 16443138213)) (lf 15638257833) (lf 3244363)) (node (node (lf 13892968591) (lf 12885606464) (lf 13892968591) (lf 13892968591)) (node (lf 1630403) (lf 107763145932836) (lf 1630403) (lf 1630403)) (lf 7852679219) (lf 3506559)) (node (node (lf 51129237069845) (lf 12818939916) (lf 51129237069845) (lf 51129237069845)) (node (lf 1728595) (lf 115462009143366) (lf 1728595) (lf 1728595)) (lf 70926889558125) (lf 1597560)) (node (node (lf 10847144912192639614982) (lf 1062972119015325738) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 106390194929471084095471648) (lf 3277077) (lf 100062001020952)))) (node (node (node (node (lf 286739) (lf 131949449314328) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 16376127604) (lf 1400875) (lf 1400875)) (lf 1990851) (lf 3309861)) (node (node (lf 1006739467) (lf 12885426220) (lf 1006739467) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 115457848393736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 68727060930605) (lf 3318163)) (node (node (lf 10403094675) (lf 983126) (lf 10403094675) (lf 10403094675)) (node (lf 1908935) (lf 111061815083046) (lf 1908935) (lf 1908935)) (lf 1675407238955417700) (lf 107212853051420)) (node (node (lf 1564833) (lf 1099000914557960212) (lf 1564833) (lf 1564833)) (node (lf 1613973) (lf 107757508788280) (lf 1613973) (lf 1613973)) (lf 2056439) (lf 11275468816))) (node (node (node (lf 1409359877) (lf 819740902141902876) (lf 1409359877) (lf 1409359877)) (node (lf 1351139264859242508) (lf 1004413780731969604) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 15638241445) (lf 3506487)) (node (node (lf 7453250302387237781643) (lf 927837188803641390) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16980123835) (lf 107761535320076) (lf 16980123835) (lf 16980123835)) (lf 7449731119) (lf 3342697)) (node (node (lf 10537312389) (lf 131948912312406) (lf 10537312389) (lf 10537312389)) (node (lf 129206509461643) (lf 801734197529428010) (lf 129206509461643) (lf 129206509461643)) (lf 135805928259766) (lf 107215269986368)) (node (node (lf 2214797329) (lf 945860936114782244) (lf 2214797329) (lf 2214797329)) (lf 104576584825608357357961242) (lf 8658034753) (lf 92369445945368))) (node (node (node (lf 13221798021) (lf 1376300) (lf 13221798021) (lf 13221798021)) (node (lf 11289920813158002606098) (lf 122609103142986) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 15638257831) (lf 3195205)) (node (node (lf 5301739535) (lf 927841586850152502) (lf 5301739535) (lf 5301739535)) (node (lf 1564847) (lf 108861583835156) (lf 1564847) (lf 1564847)) (lf 13577380161132323242088) (lf 3449251)) (node (node (lf 1269787) (lf 14966390792) (lf 1269787) (lf 1269787)) (node (lf 131405532717255) (lf 15570108472) (lf 131405532717255) (lf 131405532717255)) (lf 16980599027) (lf 981891933633462330)) (node (node (lf 1400995) (lf 122606687223846) (lf 1400995) (lf 1400995)) (lf 16980353181) (lf 3178761) (lf 102258474057752))) (node (node (node (lf 13356032135) (lf 1135012670488936512) (lf 13356032135) (lf 13356032135)) (node (lf 2007189) (lf 630578718380752904) (lf 2007189) (lf 2007189)) (lf 1080992019110461608) (lf 3490127)) (node (node (lf 18143082815497) (lf 12885884992) (lf 18143082815497) (lf 18143082815497)) (node (lf 178127595151426) (lf 115459727441956) (lf 178127595151426) (lf 178127595151426)) (lf 7718199347) (lf 878287698908119056)) (node (node (lf 10477894764999764770828) (lf 1004418175020449804) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12470512453668972421186) (lf 134153707094086) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 14020102025499227619436) (lf 119859854393430)) (node (node (lf 100617059360903) (lf 516152) (lf 100617059360903) (lf 100617059360903)) (lf 827427) (lf 3408153) (lf 12885426200)))) (node (node (node (node (lf 1204357) (lf 11275567132) (lf 1204357) (lf 1204357)) (node (lf 102816082649227) (lf 1004413779524010034) (lf 102816082649227) (lf 102816082649227)) (lf 7315726437) (lf 3162411)) (node (node (lf 2885902347) (lf 704556) (lf 2885902347) (lf 2885902347)) (node (lf 66524816023577) (lf 134149546344456) (lf 66524816023577) (lf 66524816023577)) (lf 139104396091627) (lf 3473761)) (node (node (lf 14161240211) (lf 14630715482) (lf 14161240211) (lf 14161240211)) (node (lf 1613961) (lf 91264834273318) (lf 1613961) (lf 1613961)) (lf 2007283) (lf 13087506460)) (node (node (lf 1564827) (lf 12819136548) (lf 1564827) (lf 1564827)) (node (lf 65426781003847) (lf 127550328799288) (lf 65426781003847) (lf 65426781003847)) (lf 2023663) (lf 95667175669776))) (node (node (node (lf 2483134469) (lf 864776898415689756) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 1044942878508122180) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16443547813) (lf 3440955)) (node (node (lf 9887652990688889487364) (lf 105565330604086) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1581213) (lf 127552744914956) (lf 1581213) (lf 1581213)) (lf 16175194319) (lf 3285391)) (node (node (lf 5838675991) (lf 122605479125012) (lf 5838675991) (lf 5838675991)) (node (lf 1053962173196812426) (lf 108863597101106) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 66528306077753) (lf 131952670539843)) (node (node (lf 6509830161) (lf 1044940127917113380) (lf 6509830161) (lf 6509830161)) (lf 9224371956933029675210) (lf 17249050865) (lf 10469212184))) (node (node (node (lf 2617319431) (lf 1080959579355742254) (lf 2617319431) (lf 2617319431)) (node (lf 16308953267) (lf 115461539381328) (lf 16308953267) (lf 16308953267)) (lf 16577781927) (lf 3342661)) (node (node (lf 9731956875) (lf 9298239977124063477814) (lf 9731956875) (lf 9731956875)) (node (lf 1441222253865320480) (lf 127553281785876) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 1153054011731837160) (lf 3219847)) (node (node (lf 10537361555) (lf 1004411577682149384) (lf 10537361555) (lf 10537361555)) (node (lf 1071978770998018190) (lf 111063828348996) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846315707) (lf 105564055797824)) (node (node (lf 1315106069256880132) (lf 1062972118746890278) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 778331) (lf 3326217) (lf 131948911886360))) (node (node (node (lf 9739988966106397196292) (lf 1376352) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339772796967) (lf 91268592222216) (lf 31339772796967) (lf 31339772796967)) (lf 7315742763) (lf 3342673)) (node (node (lf 79724190736521) (lf 1135012667535917120) (lf 79724190736521) (lf 79724190736521)) (node (lf 1459221259480481796) (lf 134151425392676) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577880275) (lf 13087408144)) (node (node (lf 10805813389) (lf 1004393986301149204) (lf 10805813389) (lf 10805813389)) (node (lf 16309248211) (lf 127556905664586) (lf 16309248211) (lf 16309248211)) (lf 17249050861) (lf 131952334995552)) (node (node (lf 8486322021408760414342) (lf 14966882372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 876579) (lf 3375389) (lf 1080969471201902616)))) (node (node (node (node (lf 1204359) (lf 92369446699036) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 122608700391480) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 7852630117) (lf 3359023)) (node (node (lf 10403029131) (lf 983084) (lf 10403029131) (lf 10403029131)) (node (lf 67623924949035) (lf 990866690986868744) (lf 67623924949035) (lf 67623924949035)) (lf 131957302051044) (lf 3162467)) (node (node (lf 15944596496389) (lf 16912449632) (lf 15944596496389) (lf 15944596496389)) (node (lf 1663051) (lf 108863060230186) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 107212853477404)) (node (node (lf 1564815) (lf 105014366765092) (lf 1564815) (lf 1564815)) (node (lf 12618104422856248672278) (lf 990907372917112912) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445859000902036996286) (lf 113259361976336))) (node (node (node (lf 4630814725) (lf 10469769244) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 1004413780866187334) (lf 131403384971407) (lf 131403384971407)) (lf 7449944167) (lf 3375425)) (node (node (lf 702640716170477700) (lf 8855301946572114755638) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1564735) (lf 76971183112204) (lf 1564735) (lf 1564735)) (lf 16040911055) (lf 3506545)) (node (node (lf 5838921751) (lf 122609640030271) (lf 5838921751) (lf 5838921751)) (node (lf 61028331806795) (lf 127555295051826) (lf 61028331806795) (lf 61028331806795)) (lf 13872496543863466164280) (lf 1597484)) (node (node (lf 12953329809) (lf 1004396186532397094) (lf 12953329809) (lf 12953329809)) (lf 9224371956382669815962) (lf 3162371) (lf 100066832859160))) (node (node (node (lf 4764917767) (lf 100066833203254) (lf 4764917767) (lf 4764917767)) (node (lf 1466533) (lf 134155384815696) (lf 1466533) (lf 1466533)) (lf 13282196226605860044900) (lf 3260743)) (node (node (lf 11745222795) (lf 981886979791339578) (lf 11745222795) (lf 11745222795)) (node (lf 581699) (lf 91270471270436) (lf 581699) (lf 581699)) (lf 140753663541480) (lf 3359103)) (node (node (lf 14698111115) (lf 1099000913752653832) (lf 14698111115) (lf 14698111115)) (node (lf 62127843434513) (lf 127556503011396) (lf 62127843434513) (lf 62127843434513)) (lf 2072701) (lf 14631329882)) (node (node (lf 1026913085091496068) (lf 122606955462698) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1827023) (lf 3490065) (lf 927837185984806936))) (node (node (node (lf 1188963496839159812) (lf 1080977171541786702) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 93696104730989123407757334) (lf 7453232278088559411208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040960235) (lf 3359063)) (node (node (lf 87970662170764) (lf 119860592590926) (lf 87970662170764) (lf 87970662170764)) (node (lf 47834057990151) (lf 8707908128071660404772) (lf 47834057990151) (lf 47834057990151)) (lf 16309182643) (lf 107212852920344)) (node (node (lf 8117288054694580748428) (lf 122605479067668) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2007251) (lf 15570108496) (lf 2007251) (lf 2007251)) (lf 1056887) (lf 783705503086870544)) (node (node (lf 128104447402121) (lf 1564752) (lf 128104447402121) (lf 128104447402121)) (lf 1990885) (lf 3359007) (lf 14630469656))))) (node (node (node (node (node (lf 155653) (lf 113257751363608) (lf 155653) (lf 155653)) (node (lf 1044928033423917192) (lf 15571083368) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1990891) (lf 3195173)) (node (node (lf 11342585993) (lf 864791188308672556) (lf 11342585993) (lf 11342585993)) (node (lf 1107989974220161190) (lf 108860778528776) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16846250187) (lf 3440987)) (node (node (lf 5570207763) (lf 14630469718) (lf 5570207763) (lf 5570207763)) (node (lf 1035941177349128326) (lf 11140530214) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13724936103172250681444) (lf 1597464)) (node (node (lf 1319067) (lf 1004418175557320724) (lf 1319067) (lf 1319067)) (node (lf 2007261) (lf 129757942218856) (lf 2007261) (lf 2007261)) (lf 2105583) (lf 702640713149677584))) (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 134155384815672) (lf 59926403915789) (lf 59926403915789)) (lf 6778560549) (lf 3326259)) (node (node (lf 11476885643) (lf 11677646894) (lf 11476885643) (lf 11476885643)) (node (lf 9224227823600260169882) (lf 93467883945996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7584211023) (lf 3211625)) (node (node (lf 1243008891927830532) (lf 981897974907617358) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12175328519691862294538) (lf 127554758180906) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7986667575) (lf 100066833752118)) (node (node (lf 2214830097) (lf 1004411579561197604) (lf 2214830097) (lf 2214830097)) (lf 51133398278171) (lf 8658067521) (lf 9664659472))) (node (node (node (lf 11074117765) (lf 100066832859180) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 1004423676470984774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16040927463) (lf 3522881)) (node (node (lf 85771571798148) (lf 12214599734) (lf 85771571798148) (lf 85771571798148)) (node (lf 1581247) (lf 97866467393556) (lf 1581247) (lf 1581247)) (lf 62129856946281) (lf 3309941)) (node (node (lf 10330428900450345598996) (lf 1004393985495842824) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 61028197556239) (lf 13556596792) (lf 61028197556239) (lf 61028197556239)) (lf 8389615707) (lf 100066497658934)) (node (node (lf 417827) (lf 1004410480183771174) (lf 417827) (lf 417827)) (lf 68725987057693) (lf 3293443) (lf 11275272216))) (node (node (node (lf 11208351879) (lf 927847087629516864) (lf 11208351879) (lf 11208351879)) (node (lf 16443138197) (lf 1099005865245966440) (lf 16443138197) (lf 16443138197)) (lf 16175145189) (lf 3260747)) (node (node (lf 7600842263877932630150) (lf 119859653066816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1663171) (lf 108862657576996) (lf 1663171) (lf 1663171)) (lf 7986896947) (lf 3539327)) (node (node (lf 51129505521685) (lf 14966423564) (lf 51129505521685) (lf 51129505521685)) (node (lf 63228026216531) (lf 120959567364166) (lf 63228026216531) (lf 63228026216531)) (lf 70926889558109) (lf 16913031292)) (node (node (lf 100617059377319) (lf 1099000916034355242) (lf 100617059377319) (lf 100617059377319)) (lf 12987084341976450596896) (lf 3293461) (lf 1080963973643681816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369446076444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 16376389748) (lf 32438747504683) (lf 32438747504683)) (lf 1990819) (lf 3326245)) (node (node (lf 2885787659) (lf 105561169854508) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558553) (lf 120955406614536) (lf 35737953558553) (lf 35737953558553)) (lf 13429788193594314408036) (lf 3375457)) (node (node (lf 12013707411) (lf 16912449622) (lf 12013707411) (lf 12013707411)) (node (lf 1630345) (lf 11140726822) (lf 1630345) (lf 1630345)) (lf 1675407239156768868) (lf 878297595318222876)) (node (node (lf 1826977) (lf 1004393987374891044) (lf 1826977) (lf 1826977)) (node (lf 2007189) (lf 108857020432440) (lf 2007189) (lf 2007189)) (lf 2056431) (lf 92368641392656))) (node (node (node (lf 2483101701) (lf 102265050841116) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 122608700489796) (lf 1433647) (lf 1433647)) (lf 16443613413) (lf 3211577)) (node (node (lf 1155085) (lf 1080959575597514798) (lf 1155085) (lf 1155085)) (node (lf 1532061) (lf 111060070252556) (lf 1532061) (lf 1532061)) (lf 110620845065368920025317422) (lf 3178861)) (node (node (lf 1286293) (lf 1080983764853325914) (lf 1286293) (lf 1286293)) (node (lf 1053962173398212802) (lf 93463857528874) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 66528440393833) (lf 1597608)) (node (node (lf 4362346521) (lf 1004418176631062564) (lf 4362346521) (lf 4362346521)) (lf 104576584825608357357895706) (lf 8657969249) (lf 85764859985944))) (node (node (node (lf 7231862348606289805445) (lf 11275075628) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11289920815357025861650) (lf 1004418179181199434) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 16040911047) (lf 3227973)) (node (node (lf 5301723147) (lf 1080963973644025910) (lf 5301723147) (lf 5301723147)) (node (lf 1581121) (lf 111060607123476) (lf 1581121) (lf 1581121)) (lf 13577380161132323242064) (lf 3506553)) (node (node (lf 3959660571) (lf 105012487716872) (lf 3959660571) (lf 3959660571)) (node (lf 1071978770998051014) (lf 15838576696) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16980599019) (lf 102265520914490)) (node (node (lf 1466531) (lf 1004418176765280294) (lf 1466531) (lf 1466531)) (lf 138553297944732) (lf 3211529) (lf 105557411594264))) (node (node (node (lf 1122313) (lf 13825802318) (lf 1122313) (lf 1122313)) (node (lf 16443023509) (lf 7231754255613330292744) (lf 16443023509) (lf 16443023509)) (lf 1925227) (lf 3211601)) (node (node (lf 44531361882121) (lf 138551351017536) (lf 44531361882121) (lf 44531361882121)) (node (lf 178125514752004) (lf 120957285662756) (lf 178125514752004) (lf 178125514752004)) (lf 16846332147) (lf 89619861700624)) (node (node (lf 10478164982626875818004) (lf 1099000914021089292) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12470404365078690807826) (lf 13556645962) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 14020102025499227619420) (lf 119859854442586)) (node (node (lf 6715398561535624495238) (lf 1564728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 876647) (lf 3424537) (lf 927847081589604376)))) (node (node (node (node (lf 1335429) (lf 927833892684677148) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 122607492530226) (lf 837765199679471754) (lf 837765199679471754)) (lf 7852597349) (lf 3375405)) (node (node (lf 5033385995) (lf 14630469676) (lf 5033385995) (lf 5033385995)) (node (lf 1405158271937331224) (lf 882780298319167496) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 139104396091621) (lf 3490145)) (node (node (lf 14161436819) (lf 138553095848026) (lf 14161436819) (lf 14161436819)) (node (lf 15637979273) (lf 97867943788586) (lf 15637979273) (lf 15637979273)) (lf 16980549861) (lf 927848736091652124)) (node (node (lf 1826971) (lf 14966620196) (lf 1826971) (lf 1826971)) (node (lf 47834326425623) (lf 8707908145663846449220) (lf 47834326425623) (lf 47834326425623)) (lf 2023647) (lf 100065222246416))) (node (node (node (lf 4630618117) (lf 113260167282716) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 1062972120760156228) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 15369543845) (lf 3506491)) (node (node (lf 9887652997285959254020) (lf 7600923349557583544374) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2072769) (lf 129751768203276) (lf 2072769) (lf 2072769)) (lf 16175194287) (lf 3375473)) (node (node (lf 3691175955) (lf 122606687084582) (lf 3691175955) (lf 3691175955)) (node (lf 8634058124478159274122) (lf 11946033202) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 70926621024313) (lf 11275624568)) (node (node (lf 6510092321) (lf 1062954526426628132) (lf 6510092321) (lf 6510092321)) (lf 8191345281055680184474) (lf 17249050817) (lf 85768349646872))) (node (node (node (lf 4764803079) (lf 1135002774884286510) (lf 4764803079) (lf 4764803079)) (node (lf 12550824083) (lf 122609640030288) (lf 12550824083) (lf 12550824083)) (lf 15503777959) (lf 3162439)) (node (node (lf 9731956871) (lf 105565599039546) (lf 9731956871) (lf 9731956871)) (node (lf 140750441922720) (lf 129752305074196) (lf 140750441922720) (lf 140750441922720)) (lf 1153054011731837160) (lf 3375485)) (node (node (lf 10537361547) (lf 122604673957896) (lf 10537361547) (lf 10537361547)) (node (lf 8781650092016033906830) (lf 13153992772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846250203) (lf 105564055994432)) (node (node (lf 10773348923200854310916) (lf 1099000915765919782) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 778327) (lf 3326221) (lf 8053424152))) (node (node (node (lf 1188959098322862084) (lf 16107503728) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 30239992635415) (lf 747672308692598792) (lf 30239992635415) (lf 30239992635415)) (lf 7449960523) (lf 3162451)) (node (node (lf 88520417976457) (lf 1080969471739166784) (lf 88520417976457) (lf 88520417976457)) (node (lf 1876165) (lf 8560172045895129923620) (lf 1876165) (lf 1876165)) (lf 16577880243) (lf 927831143100301328)) (node (node (lf 14832378013) (lf 12819005460) (lf 14832378013) (lf 14832378013)) (node (lf 1089990970752647314) (lf 129755928952906) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16980549869) (lf 138551552344160)) (node (node (lf 8486322024707295297670) (lf 13289119814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106994141370981130044981282) (lf 3391773) (lf 1135012667535654936)))) (node (node (node (node (lf 1597575) (lf 864776894657429532) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 122608834625592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7315693637) (lf 3408175)) (node (node (lf 11476770955) (lf 16912449580) (lf 11476770955) (lf 11476770955)) (node (lf 11585104751532957909018) (lf 81373255860236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 138554573168874) (lf 3195235)) (node (node (lf 10182728842672787832836) (lf 16107110512) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 58829979639883) (lf 111062083518506) (lf 58829979639883) (lf 58829979639883)) (lf 8121147507) (lf 1080971123422527516)) (node (node (lf 1826959) (lf 122606552809508) (lf 1826959) (lf 1826959)) (node (lf 12618104422856248573974) (lf 1044956066809086032) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2105473) (lf 9664380944))) (node (node (node (lf 9463472261) (lf 131951865233436) (lf 9463472261) (lf 9463472261)) (node (lf 855780147877691534) (lf 122608834707526) (lf 855780147877691534) (lf 855780147877691534)) (lf 7986815079) (lf 3408193)) (node (node (lf 702640716170477700) (lf 9298023804341949300790) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 532543) (lf 1044912086343680012) (lf 532543) (lf 532543)) (lf 16040911023) (lf 3539313)) (node (node (lf 12282159251) (lf 860268901815189512) (lf 12282159251) (lf 12282159251)) (node (lf 61028331806791) (lf 129754318340146) (lf 61028331806791) (lf 61028331806791)) (lf 13872528070710259417144) (lf 878304193596047406)) (node (node (lf 105563922071696) (lf 12819152934) (lf 105563922071696) (lf 105563922071696)) (lf 1810525) (lf 3187075) (lf 105564391079960))) (node (node (node (lf 4765048839) (lf 100066833399862) (lf 4765048839) (lf 4765048839)) (node (lf 1466517) (lf 1004423677276291154) (lf 1466517) (lf 1466517)) (lf 1621357445551800420) (lf 3342663)) (node (node (lf 13892706443) (lf 981886981401952314) (lf 13892706443) (lf 13892706443)) (node (lf 614467) (lf 93469494558756) (lf 614467) (lf 614467)) (lf 140753663525096) (lf 3383707)) (node (node (lf 14698373275) (lf 1004384090159480844) (lf 14698373275) (lf 14698373275)) (node (lf 62128917192721) (lf 129755526299716) (lf 62128917192721) (lf 62128917192721)) (lf 68727732084845) (lf 1597536)) (node (node (lf 1368103) (lf 1004410480452206634) (lf 1368103) (lf 1368103)) (lf 12987084341976450695248) (lf 3522833) (lf 12214255640))) (node (node (node (lf 9731907719) (lf 113260972933198) (lf 9731907719) (lf 9731907719)) (node (lf 100617327796375) (lf 93467615510536) (lf 100617327796375) (lf 100617327796375)) (lf 16846266603) (lf 3408215)) (node (node (lf 87970662170760) (lf 13825212494) (lf 87970662170760) (lf 87970662170760)) (node (lf 12027736546106338197510) (lf 9003056033251550101540) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9224480056519836713138) (lf 11275624472)) (node (node (lf 221199) (lf 1004410478975811604) (lf 221199) (lf 221199)) (node (lf 1728661) (lf 15838576720) (lf 1728661) (lf 1728661)) (lf 1007727) (lf 864770297587499024)) (node (node (lf 128104447385737) (lf 14094426194) (lf 128104447385737) (lf 128104447385737)) (lf 1876163) (lf 3440927) (lf 786456))))) (node (node (node (node (node (lf 286725) (lf 131948912312344) (lf 286725) (lf 286725)) (node (lf 127554691580040) (lf 15839256684) (lf 127554691580040) (lf 127554691580040)) (lf 1925315) (lf 3227941)) (node (node (lf 756683911430455428) (lf 100063611633708) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1107989974220161174) (lf 111059801817096) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15772246187) (lf 3490139)) (node (node (lf 5570453523) (lf 786518) (lf 5570453523) (lf 5570453523)) (node (lf 1630405) (lf 107763280150566) (lf 1630405) (lf 1630405)) (lf 1675407239156768882) (lf 119859854393368)) (node (node (lf 1319063) (lf 1004423673115541524) (lf 1319063) (lf 1319063)) (node (lf 1810581) (lf 134155988795496) (lf 1810581) (lf 1810581)) (lf 2105567) (lf 819747500822282256))) (node (node (node (lf 7158066364012550996100) (lf 819740900531290140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351104630041640972) (lf 1004411581708681284) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 15906709733) (lf 3359031)) (node (node (lf 13624369291) (lf 11677728814) (lf 13624369291) (lf 13624369291)) (node (lf 1581243) (lf 97865930522636) (lf 1581243) (lf 1581243)) (lf 7584210991) (lf 3228009)) (node (node (lf 10537312403) (lf 1080977167783559246) (lf 10537312403) (lf 10537312403)) (node (lf 129207314800843) (lf 129753781469226) (lf 129207314800843) (lf 129207314800843)) (lf 16577880247) (lf 102265857007674)) (node (node (lf 4362346525) (lf 909832139095752740) (lf 4362346525) (lf 4362346525)) (lf 67626206978123) (lf 8658034801) (lf 138548129792016))) (node (node (node (lf 13221601413) (lf 102265856147500) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1062972120894373958) (lf 1466419) (lf 1466419)) (lf 16577798375) (lf 3547567)) (node (node (lf 1171471) (lf 131953610063926) (lf 1171471) (lf 1171471)) (node (lf 1564859) (lf 9932570644) (lf 1564859) (lf 1564859)) (lf 62129856913489) (lf 3252619)) (node (node (lf 10330428896601853558792) (lf 9127321608) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100949364644900102929465358) (lf 655416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389615675) (lf 12483584058)) (node (node (lf 1351843) (lf 1004411579695415334) (lf 1351843) (lf 1351843)) (lf 16980353243) (lf 3318163) (lf 138549740404760))) (node (node (node (lf 13355835527) (lf 105564391342144) (lf 13355835527) (lf 13355835527)) (node (lf 1351829) (lf 1099008066416705644) (lf 1351829) (lf 1351829)) (lf 15638241449) (lf 3293515)) (node (node (lf 1187857) (lf 12885688384) (lf 1187857) (lf 1187857)) (node (lf 1728707) (lf 111061680865316) (lf 1728707) (lf 1728707)) (lf 8255332435) (lf 107212047671312)) (node (node (lf 51129505521677) (lf 1004400582834143244) (lf 51129505521677) (lf 51129505521677)) (node (lf 50033618214931) (lf 127556637229126) (lf 50033618214931) (lf 50033618214931)) (lf 70926889492573) (lf 113260637192270)) (node (node (lf 100616656707719) (lf 12819251250) (lf 100616656707719) (lf 100616656707719)) (lf 843877) (lf 3326229) (lf 100063611633688)))) (node (node (node (node (lf 1106053) (lf 783718704608559132) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1004410480989077554) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8929278100447367282850) (lf 3162407)) (node (node (lf 5033271307) (lf 1135012667535654956) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023607) (lf 127552476479496) (lf 66524816023607) (lf 66524816023607)) (lf 13429734148749317144620) (lf 3408225)) (node (node (lf 14161191059) (lf 14630518874) (lf 14161191059) (lf 14161191059)) (node (lf 15637995657) (lf 129753513033766) (lf 15637995657) (lf 15637995657)) (lf 16980549875) (lf 878304192388087836)) (node (node (lf 1269911) (lf 1004396186398179364) (lf 1269911) (lf 1269911)) (node (lf 16443285653) (lf 115454224498744) (lf 16443285653) (lf 16443285653)) (lf 2056415) (lf 1134999474738790416))) (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 1004418178778546244) (lf 61026049777679) (lf 61026049777679)) (lf 15906676933) (lf 3359035)) (node (node (lf 24740957921293) (lf 7084387493895012302902) (lf 24740957921293) (lf 24740957921293)) (node (lf 2072763) (lf 9395896332) (lf 2072763) (lf 2072763)) (lf 16175194347) (lf 3244397)) (node (node (lf 1220741) (lf 131949449314400) (lf 1220741) (lf 1220741)) (node (lf 981897982089117834) (lf 11945836594) (lf 981897982089117834) (lf 981897982089117834)) (lf 66528440295481) (lf 11275624534)) (node (node (lf 6509830169) (lf 990896932388569124) (lf 6509830169) (lf 6509830169)) (lf 104576584825607806998102042) (lf 8657969217) (lf 819740897712504856))) (node (node (node (lf 1105927) (lf 11275272236) (lf 1105927) (lf 1105927)) (node (lf 12550856883) (lf 1062972121162809418) (lf 12550856883) (lf 12550856883)) (lf 16040911015) (lf 3260741)) (node (node (lf 5301723143) (lf 100063611977782) (lf 5301723143) (lf 5301723143)) (node (lf 1441187619047669792) (lf 9932767252) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 132507192107241) (lf 3539321)) (node (node (lf 6107144219) (lf 1004410478170505224) (lf 6107144219) (lf 6107144219)) (node (lf 999912930287337614) (lf 16375513144) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980599003) (lf 12886237248)) (node (node (lf 1351717) (lf 1004423674323501094) (lf 1351717) (lf 1351717)) (lf 1826911) (lf 3260681) (lf 360472))) (node (node (node (lf 13745036271621) (lf 1376342) (lf 13745036271621) (lf 13745036271621)) (node (lf 134152365310100) (lf 81372987424776) (lf 134152365310100) (lf 134152365310100)) (lf 7449976939) (lf 3244369)) (node (node (lf 10035389081661512728588) (lf 927847084408291392) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1459221259480481796) (lf 127554355527716) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16443662547) (lf 864780748316999696)) (node (node (lf 10478164982626875817996) (lf 860277698713649172) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12470512451469747699730) (lf 115462277578826) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 14020102025499227553884) (lf 119859854639194)) (node (node (lf 8486322024707362447522) (lf 1826872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 942183) (lf 3490073) (lf 981890277923356696)))) (node (node (node (node (lf 1597573) (lf 92369446502428) (lf 1597573) (lf 1597573)) (node (lf 1053944579064422562) (lf 1062972119552196658) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7047258181) (lf 3391789)) (node (node (lf 5033517067) (lf 786476) (lf 5033517067) (lf 5033517067)) (node (lf 1531963) (lf 74772159856648) (lf 1531963) (lf 1531963)) (lf 1135039063399416036) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 16107044960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1908873) (lf 11408965674) (lf 1908873) (lf 1908873)) (lf 16980549861) (lf 107212853395484)) (node (node (lf 1237135) (lf 860285396368900132) (lf 1237135) (lf 1237135)) (node (lf 12618104422856248672326) (lf 9003056050843736145988) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1958111) (lf 105562780467216))) (node (node (node (lf 2483200005) (lf 10469687324) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 1098986074036666436) (lf 96218744414351) (lf 96218744414351)) (lf 9003074085041038983332) (lf 3522875)) (node (node (lf 86321394720907) (lf 8043645207327418089526) (lf 86321394720907) (lf 86321394720907)) (node (lf 2072733) (lf 134149814779916) (lf 2072733) (lf 2072733)) (lf 16040943823) (lf 3457393)) (node (node (lf 5838659603) (lf 122608700391487) (lf 5838659603) (lf 5838659603)) (node (lf 1695823) (lf 115460666966066) (lf 1695823) (lf 1695823)) (lf 13872528070710259515496) (lf 13087604856)) (node (node (lf 10805813393) (lf 1098983323445657636) (lf 10805813393) (lf 10805813393)) (lf 9224371956933029675162) (lf 17248952513) (lf 85769960259608))) (node (node (node (lf 2617368583) (lf 864791195288076342) (lf 2617368583) (lf 2617368583)) (node (lf 133602945163411) (lf 120959097602128) (lf 133602945163411) (lf 133602945163411)) (lf 1908841) (lf 3211591)) (node (node (lf 11745239183) (lf 12482953274) (lf 11745239183) (lf 11745239183)) (node (lf 1597507) (lf 134150351650836) (lf 1597507) (lf 1597507)) (lf 132507124990184) (lf 3391869)) (node (node (lf 14698127515) (lf 1004418174752014344) (lf 14698127515) (lf 14698127515)) (node (lf 62128917192783) (lf 115461874925636) (lf 62128917192783) (lf 62128917192783)) (lf 16846250171) (lf 13826023502)) (node (node (lf 11342749829) (lf 12819185706) (lf 11342749829) (lf 11342749829)) (lf 778319) (lf 3375377) (lf 138546786959384))) (node (node (node (lf 1188963496369373188) (lf 1376376) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 65424633258023) (lf 7231871349203642138632) (lf 65424633258023) (lf 65424633258023)) (lf 8255266891) (lf 3277139)) (node (node (lf 720655664502898824) (lf 1135012667536113728) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1613957) (lf 8707745998485074772004) (lf 1613957) (lf 1613957)) (lf 16846315731) (lf 89619862126608)) (node (node (lf 10537312397) (lf 14966489108) (lf 10537312397) (lf 10537312397)) (node (lf 1810643) (lf 14093533264) (lf 1810643) (lf 1810643)) (lf 16980484317) (lf 702640708586242064)) (node (node (lf 92919941079177) (lf 14966898758) (lf 92919941079177) (lf 92919941079177)) (lf 1892581) (lf 3490077) (lf 13825064984)))) (node (node (node (node (lf 1204363) (lf 10469343260) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 122609103093816) (lf 24741897609229) (lf 24741897609229)) (lf 7315693605) (lf 3522863)) (node (node (lf 13624254603) (lf 131948912312364) (lf 13624254603) (lf 13624254603)) (node (lf 11585104751532957843482) (lf 90169349013516) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 138554371817700) (lf 3309923)) (node (node (lf 1243008891927830546) (lf 138554572243056) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 50033081278475) (lf 11409162282) (lf 50033081278475) (lf 50033081278475)) (lf 8121147479) (lf 107212853674012)) (node (node (lf 8191210140627507527822) (lf 882810541331480612) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1794139) (lf 1098999263142838352) (lf 1794139) (lf 1794139)) (lf 8658067577) (lf 119856431841296))) (node (node (node (lf 10000343173) (lf 10469965852) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260774) (lf 945864786217418822) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7047274567) (lf 3440961)) (node (node (lf 79174300680324) (lf 113261912113206) (lf 79174300680324) (lf 79174300680324)) (node (lf 516155) (lf 90169885884436) (lf 516155) (lf 516155)) (lf 16040714415) (lf 3178869)) (node (node (lf 12282159239) (lf 1004384089891045384) (lf 12282159239) (lf 12282159239)) (node (lf 44535523106831) (lf 134152364916786) (lf 44535523106831) (lf 44535523106831)) (lf 13872528070710125199416) (lf 11678277678)) (node (node (lf 303139) (lf 14966636582) (lf 303139) (lf 303139)) (lf 68725987057755) (lf 3195139) (lf 1376280))) (node (node (node (lf 9597689991) (lf 927843789094633530) (lf 9597689991) (lf 9597689991)) (node (lf 2007219) (lf 1062972121699680338) (lf 2007219) (lf 2007219)) (lf 1621361843598311524) (lf 3162443)) (node (node (lf 11745222791) (lf 1080966172667281466) (lf 11745222791) (lf 11745222791)) (node (lf 680003) (lf 97867541135396) (lf 680003) (lf 680003)) (lf 8255348851) (lf 3408255)) (node (node (lf 1286173) (lf 860277698176778252) (lf 1286173) (lf 1286173)) (node (lf 1513271052884099088) (lf 134153572876356) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 68727732084829) (lf 16107724912)) (node (node (lf 56628540137479) (lf 1004418177033715754) (lf 56628540137479) (lf 56628540137479)) (lf 12986944728738600452128) (lf 3178773) (lf 927841584031383576))) (node (node (node (lf 11342520455) (lf 1135020367070330958) (lf 11342520455) (lf 11342520455)) (node (lf 135801968418983) (lf 97865662087176) (lf 135801968418983) (lf 135801968418983)) (lf 15906726091) (lf 3424599)) (node (node (lf 87970662154376) (lf 131955220676686) (lf 87970662154376) (lf 87970662154376)) (node (lf 12027736550504384708614) (lf 9003074047650059616292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2007157) (lf 13087604760)) (node (node (lf 516123) (lf 1004411578487455764) (lf 516123) (lf 516123)) (node (lf 16443482323) (lf 16375513168) (lf 16443482323) (lf 16443482323)) (lf 115457138689183988937637950) (lf 9663873040)) (node (node (lf 92919873962120) (lf 14966997074) (lf 92919873962120) (lf 92919873962120)) (lf 1876131) (lf 3490079) (lf 16107044888))))) (node (node (node (node (node (lf 155655) (lf 8053850136) (lf 155655) (lf 155655)) (node (lf 127554691563656) (lf 15839518828) (lf 127554691563656) (lf 127554691563656)) (lf 1925283) (lf 3260709)) (node (node (lf 1138699) (lf 864793387331960876) (lf 1138699) (lf 1138699)) (node (lf 1107989974220062870) (lf 9127460872) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1941613) (lf 3539291)) (node (node (lf 10134659219) (lf 16107044950) (lf 10134659219) (lf 10134659219)) (node (lf 15637995717) (lf 108862791794726) (lf 15637995717) (lf 15637995717)) (lf 1675405039932162148) (lf 107213659275292)) (node (node (lf 1319055) (lf 1062972117538930708) (lf 1319055) (lf 1319055)) (node (lf 2007237) (lf 134156257230956) (lf 2007237) (lf 2007237)) (lf 2105535) (lf 864783497096069136))) (node (node (node (lf 872488965) (lf 8855256896282189807644) (lf 872488965) (lf 872488965)) (node (lf 1351139264859291660) (lf 909834881834975295) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 16443580645) (lf 3424567)) (node (node (lf 13624500363) (lf 131953073193006) (lf 13624500363) (lf 13624500363)) (node (lf 12953542813) (lf 9395699724) (lf 12953542813) (lf 12953542813)) (lf 7449960527) (lf 3309929)) (node (node (lf 1220755) (lf 119853210615894) (lf 1220755) (lf 1220755)) (node (lf 120410416439435) (lf 134151828045866) (lf 120410416439435) (lf 120410416439435)) (lf 16577781943) (lf 105564391891008)) (node (node (lf 6509830173) (lf 1004413778584485924) (lf 6509830173) (lf 6509830173)) (lf 51133398212635) (lf 8658034785) (lf 8043708236831480463376))) (node (node (node (lf 11074183301) (lf 105564391079980) (lf 11074183301) (lf 11074183301)) (node (lf 11289668611578869858322) (lf 1099000917913403462) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 15638257863) (lf 3178821)) (node (node (lf 3154255887) (lf 12214796342) (lf 3154255887) (lf 3154255887)) (node (lf 1564855) (lf 107762072190996) (lf 1564855) (lf 1564855)) (lf 62129722695761) (lf 3424633)) (node (node (lf 10330428900450345598984) (lf 12818907144) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 100949364644900102929432590) (lf 14764703800) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8255135803) (lf 13087752250)) (node (node (lf 1368227) (lf 1004413778718703654) (lf 1368227) (lf 1368227)) (lf 14832853149) (lf 3326211) (lf 100059182366744))) (node (node (node (lf 11208417415) (lf 105564391538752) (lf 11208417415) (lf 11208417415)) (node (lf 2007205) (lf 76974940848136) (lf 2007205) (lf 2007205)) (lf 16175145129) (lf 3359055)) (node (node (lf 9346855575561) (lf 131954281152576) (lf 9346855575561) (lf 9346855575561)) (node (lf 1613893) (lf 11006509092) (lf 1613893) (lf 1613893)) (lf 8255332403) (lf 1597475)) (node (node (lf 51129237020685) (lf 1004410478438940684) (lf 51129237020685) (lf 51129237020685)) (node (lf 63227757748243) (lf 129755660517446) (lf 63227757748243) (lf 63227757748243)) (lf 68727329366109) (lf 1080977171206242382)) (node (node (lf 127005875314855) (lf 14966734898) (lf 127005875314855) (lf 127005875314855)) (lf 942181) (lf 3375385) (lf 12482723864)))) (node (node (node (node (lf 1138821) (lf 819747501627588636) (lf 1138821) (lf 1138821)) (node (lf 90068884532266470469812234) (lf 1004411580500721714) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1876069) (lf 3309863)) (node (node (lf 2885804043) (lf 13825065004) (lf 2885804043) (lf 2885804043)) (node (lf 66524279136281) (lf 129751499767816) (lf 66524279136281) (lf 66524279136281)) (lf 13429788191944845590572) (lf 3440993)) (node (node (lf 14161207443) (lf 131956025983066) (lf 14161207443) (lf 14161207443)) (node (lf 1908933) (lf 134151559610406) (lf 1908933) (lf 1908933)) (lf 16980549875) (lf 10940022812)) (node (node (lf 1269903) (lf 11006369828) (lf 1269903) (lf 1269903)) (node (lf 1098999269451923604) (lf 120952453726264) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2056383) (lf 9664036880))) (node (node (node (lf 1409392645) (lf 864776896805077020) (lf 1409392645) (lf 1409392645)) (node (lf 11142112669538808283150) (lf 1004423676336767044) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 15906676901) (lf 3391803)) (node (node (lf 9887580933094851559428) (lf 8855274924974350483510) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16980074653) (lf 120955675049996) (lf 16980074653) (lf 16980074653)) (lf 16175194343) (lf 3211631)) (node (node (lf 3691192343) (lf 1135039055815114848) (lf 3691192343) (lf 3691192343)) (node (lf 1053955576127045770) (lf 107764085456946) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 70926621122665) (lf 131952670957680)) (node (node (lf 4362346513) (lf 1004423674189283364) (lf 4362346513) (lf 4362346513)) (lf 121510733373595) (lf 8657838145) (lf 864776894657298456))) (node (node (node (lf 1006706695) (lf 138549740404780) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 1099000918181838922) (lf 12282388627) (lf 12282388627)) (lf 16577781959) (lf 3293509)) (node (node (lf 5301985295) (lf 1080963974181027894) (lf 5301985295) (lf 5301985295)) (node (lf 11806492703664705568800) (lf 120956211920916) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 141303419347177) (lf 3187075)) (node (node (lf 6107389979) (lf 891817738707189768) (lf 6107389979) (lf 6107389979)) (node (lf 1071978770998050958) (lf 108864805060676) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846315739) (lf 13087801408)) (node (node (lf 10773348923200854310916) (lf 1044957720237375526) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 794719) (lf 3293449) (lf 6442811416))) (node (node (node (lf 9739988966106397196292) (lf 14631108698) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1499191) (lf 90169080578056) (lf 1499191) (lf 1499191)) (lf 7315742795) (lf 3293521)) (node (node (lf 10035389081661512728584) (lf 105561170116672) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1459221259480481796) (lf 129753378816036) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16443662515) (lf 10939924496)) (node (node (lf 10537361549) (lf 1004392886789505044) (lf 10537361549) (lf 10537361549)) (node (lf 12470512453668770955282) (lf 120959835799626) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16980599021) (lf 1135026965952036954)) (node (node (lf 8486285992611741450374) (lf 13154902084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 942187) (lf 3522841) (lf 105559559241752)))) (node (node (node (node (lf 1138823) (lf 1080956280015552540) (lf 1138823) (lf 1138823)) (node (lf 1053937981793255562) (lf 1099000916571226162) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 7047258149) (lf 3457325)) (node (node (lf 9597722763) (lf 16107044908) (lf 9597722763) (lf 9597722763)) (node (lf 32439015923739) (lf 1044909887320424456) (lf 32439015923739) (lf 32439015923739)) (lf 1135039063399416036) (lf 3539297)) (node (node (lf 1220629) (lf 983136) (lf 1220629) (lf 1220629)) (node (lf 127556637982856) (lf 107763548586026) (lf 127556637982856) (lf 127556637982856)) (lf 2072821) (lf 981891931620196380)) (node (node (lf 1826967) (lf 1004400584444756004) (lf 1826967) (lf 1826967)) (node (lf 12617996332616565440534) (lf 9003074065242245660740) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1958079) (lf 864770299735310352))) (node (node (node (lf 4630683653) (lf 119857237147676) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971431) (lf 1099000917779185732) (lf 131403384971431) (lf 131403384971431)) (lf 1892455) (lf 3350935)) (node (node (lf 86321394720901) (lf 864791190456238134) (lf 86321394720901) (lf 86321394720901)) (node (lf 138551351525532) (lf 882782497342423052) (lf 138551351525532) (lf 138551351525532)) (lf 16040943791) (lf 3482023)) (node (node (lf 5838659591) (lf 14965932095) (lf 5838659591) (lf 5838659591)) (node (lf 44535523139655) (lf 120958225186866) (lf 44535523139655) (lf 44535523139655)) (lf 13872528070710259515448) (lf 1335340)) (node (node (lf 12953329821) (lf 1099000915631702052) (lf 12953329821) (lf 12953329821)) (lf 9224371956933029609626) (lf 141304157569216) (lf 11274649624))) (node (node (node (lf 4764852231) (lf 12215189558) (lf 4764852231) (lf 4764852231)) (node (lf 8929061901273685835922) (lf 129757338239056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 66528037642343) (lf 3227975)) (node (node (lf 13892722831) (lf 12483035194) (lf 13892722831) (lf 13892722831)) (node (lf 565315) (lf 990873288056635412) (lf 565315) (lf 565315)) (lf 140753663541484) (lf 3416479)) (node (node (lf 14698111123) (lf 1098983321566609416) (lf 14698111123) (lf 14698111123)) (node (lf 53331750412305) (lf 120959433146436) (lf 53331750412305) (lf 53331750412305)) (lf 16846119099) (lf 1597526)) (node (node (lf 15369314469) (lf 14966669354) (lf 15369314469) (lf 15369314469)) (lf 1827035) (lf 3457297) (lf 11677319192))) (node (node (node (lf 1188963496839159814) (lf 16912810108) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 93696104730989123407855638) (lf 7305658325498614562824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7181262891) (lf 3293523)) (node (node (lf 79724123619464) (lf 13825130574) (lf 79724123619464) (lf 79724123619464)) (node (lf 1630279) (lf 9002893903664964468772) (lf 1630279) (lf 1630279)) (lf 16846315699) (lf 1080953530431176720)) (node (node (lf 14832345229) (lf 1004400583371014164) (lf 14832345229) (lf 14832345229)) (node (lf 1728709) (lf 14764703824) (lf 1728709) (lf 1728709)) (lf 9445872513900345131228) (lf 92368640606224)) (node (node (lf 128104447402149) (lf 13557555274) (lf 128104447402149) (lf 128104447402149)) (lf 1925349) (lf 3522845) (lf 704536)))) (node (node (node (node (lf 1335435) (lf 95667980976156) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 122609640030264) (lf 59926403964965) (lf 59926403964965)) (lf 7852564549) (lf 3162419)) (node (node (lf 11476787339) (lf 105564793733166) (lf 11476787339) (lf 11476787339)) (node (lf 12550824107) (lf 738667308461096972) (lf 12550824107) (lf 12550824107)) (lf 138554573168868) (lf 3342691)) (node (node (lf 1243006692703223812) (lf 16912449656) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12175256455500754599946) (lf 115460130095146) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8121147447) (lf 1135014318951071772)) (node (node (lf 1318945) (lf 1004410480049553444) (lf 1318945) (lf 1318945)) (lf 51133398278219) (lf 8658067569) (lf 9664462864))) (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260750) (lf 1004418178912763974) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7047274535) (lf 3473729)) (node (node (lf 85771571798154) (lf 12214517814) (lf 85771571798154) (lf 85771571798154)) (node (lf 516151) (lf 91269397528596) (lf 516151) (lf 516151)) (lf 8855513644349823500462) (lf 3195253)) (node (node (lf 100065692762246) (lf 860277697908342792) (lf 100065692762246) (lf 100065692762246)) (node (lf 61028197556295) (lf 13153894456) (lf 61028197556295) (lf 61028197556295)) (lf 2056315) (lf 13087653934)) (node (node (lf 319523) (lf 1004400584578973734) (lf 319523) (lf 319523)) (lf 53332555816989) (lf 3219847) (lf 113260972589080))) (node (node (node (lf 10134560903) (lf 1135009371954053178) (lf 10134560903) (lf 10134560903)) (node (lf 12013838485) (lf 1099000918718709842) (lf 12013838485) (lf 12013838485)) (lf 16175145191) (lf 3195211)) (node (node (lf 13892706439) (lf 113262583201856) (lf 13892706439) (lf 13892706439)) (node (lf 1614019) (lf 11006312484) (lf 1614019) (lf 1614019)) (lf 7852679251) (lf 3441023)) (node (node (lf 15944730714125) (lf 1004393985764278284) (lf 15944730714125) (lf 15944730714125)) (node (lf 1513271053890756624) (lf 13288210502) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 68727732019293) (lf 1335416)) (node (node (lf 10847144907794593103878) (lf 1004423674591936554) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12987084341976450695200) (lf 3195157) (lf 981884780365135896))) (node (node (node (lf 9731907717) (lf 11275272288) (lf 9731907717) (lf 9731907717)) (node (lf 135801968418967) (lf 9127264264) (lf 135801968418967) (lf 135801968418967)) (lf 15906726059) (lf 3490135)) (node (node (lf 1204243) (lf 13825409102) (lf 1204243) (lf 1204243)) (node (lf 15503843527) (lf 93469628776486) (lf 15503843527) (lf 15503843527)) (lf 68727597867123) (lf 105564055535640)) (node (node (lf 516119) (lf 1004413777510744084) (lf 516119) (lf 516119)) (node (lf 14832787605) (lf 127557442535506) (lf 14832787605) (lf 14832787605)) (lf 2105595) (lf 79171279847440)) (node (node (lf 127554691580068) (lf 14967079004) (lf 127554691580068) (lf 127554691580068)) (lf 1925351) (lf 3522847) (lf 983064))))))
set_option maxRecDepth 524288 in
private def p18914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17b2005c6370015182e31b860a8ba718dc2e945d18c6e1742311c6370c45170e34485c28cdf1a2433746778d1219da35ac6b70d69185e35b86168cfb1b2433e46c18dae1b52317c6d70c5d185636b86148d371b6c34d45c78db6171a340c6db0d0119e636d86788ccf1b6c333462d8db618b2312c6db0c491ac635886c08cdb1b1433646618d8a1982255c6d1095519ae368866a8c571b4431546998d9e1a622dcc6cf0b7119ce36786728afb1b8c2be46af8dba15f234fc6e10af91a7636f857c8d371b642be44ab8d5e12aa1f9c69b07e51a6634c83f28bff1a7c1f945fd8d3a0fca0c0c5fd030117ee2ff81808bf317ec0c045c78bf20602005c5c70015170e2e1800a8b7b16f400545b98b72002a14dc2bd05350a7615e829c875b0f441d643a987a20ea21cac3d307290e661e98398872f0f4c1cb439b87a60e6a1a3c3d5068d0c7e16d831e86470b6c191436f85ba0dba634c3cf07bd0f6e1e783da87bb0f3c1ee4c478366311a61fc1f7187d136e1eb84da90cf07d44334c39838e30e261ec1c9187930560d88c14973f16bc5cf4c1b8372306a5ffc2e317fd303627c8c0c97eb0b8c5fa42f185ae0bc20e9c41d03a52fa615e8be897f30b8c5fc4be185b22f825f9c3d717e52ed61648bb4847b0b2411e42438592090a1a9c3d906a5084e0e48212842f072410b4215839208521d8c3d707610cce1718332865b0b8c196432b85c60caa1a6c3d906990d2e1ec834a86a30f641a84283858e0a0a143c2c7050d0a26163828885470b1415141f1838e07c20f6c1c703d907ce0e381f28433072410c437385ca0dca0f5c1c703d50a061638280850b0b1c14242578396095a10dc1c904350c0e1708302865f0b8c197433185c60cc21dcc3d707710ed61eb83b487670f5c1d943b787ae0eda625c2e11895319e2178c00985f07246174c1182020924608812098cb03ec03181ee98c7050c630c68f0bd71b242f54c5f824230841774c5d8206310262dc6290cff1a5433f46278d92189a62cc4b309a5315e2838c5585de314e32786c298a304046204c4f8bc61b0a626c49109261032625c06908a60c0a624c0dd01b20092177c2d705dd311e1e785af07bd311616480d5176930fe0e28449180e00340f845f7834e1a5c0b586450bed21560d98c3e87c70f3c1f147bb895e12b420647b98d1e1b1e36486c68e531ca43dd828d0f711ca6148828f10a91bf637e82910e51310e2248468807b018401e8084809310cc02445898b0216242bb4c4185ae00dc08f8c2105dd216e42d87c2987f0f3c2d783df17da0b4261ec2e3090a1032433c03f00c2021242dc8670516216a61dcc37187301840f84c3788a211342cc42498386092261ac43d00a6117403a8c338d4e173e34485ce9863071c22481ec985f1214053821884830b241204c2d882a117225dc4bb096e1032175c2d705d5083e0e0808b041d30ae20a82ee9853071414281f2984f29fc0758aa6984b243c48e83bd12290bb601982ec8c9f1a2432745e38d12178a611c2d702ce0bc45f28c218ca2179631b85e4809301240614bab88a62eaa60fc4250892152260ec4a50582031c1184c1b81aa03e260cc4a50912132a60bc5a3059d30561e785ab06b60f82609c2d705db106c1764c118c3e1772607c2e107b20c0a30fc6cf0c3d03f644a8489123103de07e818701ed2e5e6078421083a2e5a607caf508322bda606c11306e509de15f8276981700b417680711813172c3244c078852030a5cfc2bb173d301601682ec80cb0b8403280e106052ca60e081c3165109560128bad04aa0a12601c4291803010c0614bff813a0cb23ccc35b06aa1e6230cc6db0c3117ce346854b8dae17ca2a4c54b0a9210325fec3bf11252fee0dc81d981aa03ea061c1c503b102fe05f800f018507be0e381ee97f302741974bab838e2eaa169c2c305a52fde17081b901f6019406b8302869f0f64070834e97eb02741984bf38a9e0dc41da4bf1884a11f424c4bef879e06cc5cf83e117db1904349c6950d252fae020810700492fa62a3814f05352f9e1628555095a1662355c3f30d56123a5f2c10102412f8e20b81d097c3110402d82fc97bf01cc5eec6030b971b442e54bdb8966135a5ecc5b10aed1816356860497af159c2474bd58b76191a5e9c57509352f461f986ab8d561b3c34c41d3837a00c411181d2979f11c4110848c979b0bb42478bcb8c961ab636286ac8b83170436085088cbb197436786469793059c05942f1883e00dc1784bc7820604825e2c1a703020f7c2fc86db0d152f0e0908bc18c0e178635885e0977f17b434a86ca977b12c426b4bbb830e06141208591050d2ed6259824089b715341da410985c6042226ac4d50b06136a084c485014e0cba002c00500062ed2083c109020e06725dcc61f0d9e1af21a7c4bd069d08fe164823e976f0f6425e8352976b13841244bb387b20d3a329c6cf0cb916ee2dd86529763194c36786a08c231b3c30846558caa197a33ac5c10ce91a8e21e82fa8ccb11742dfc5bf0d4519562df865484770b2411d45c58b8a1992306c6cf0c192ebe21f845c8baf1a4424fc6b70bad126e24f83f709352eb609e813b00492eae03481f085a30aec1684ba99546088c5924ba7953a2bbc1108ada974b088c55a41cf837a073a5d1cb3b098e2ce25d0c06300ce06725cfc1b3059d) (ReplayFast.packedGroup 6 0xb0c46f88fb117a23fc3fa81ad0b4e0a3467986250c720b3a45fca55073e2942451c28b051e23a215cc7f7058e26ec69888bf025e0b0c47081ab058a23546998903029e0b24451859703320ae41a8890911ee34dc6794d398cea196265cc4171972191269bc6291a6b0f5406781809a67163c0c8837707020ed2698c2c7059234be229806903e52f0601a8141178134b616382c906560cb4695c3ff002e07ca694c47d17e9349e01c8423195732ac17742e988460ba2692c64f05dd348e263848c9a4305dc15b4d1f82ba156415b4d1d858a0b1c479c11309f2095a45cc8f3051e22e268dc61d0af9222e0a08c34910b222c14588849a330b141648cb29a2f13840808d170492188430f85e30d7a047c14885069a2f0a341458d15823e313c2834d13811602ca688c09b04252f0608f8bc10c89343e21e8c2c9a1b1ac43034d0b89c2141a62dcc5b073507ae16382c900c207aa2ecc2bd0a8a1a6a27bc1af0bb10ba601c82e91952073a11ec1c9038e08f2279c4f709e515b62a2856c9a131474098839a97bb00ac210807517ba0742683c051005a01d4682cc0905d517b628e81310b4e06b40a185e70bda19e4365839b0a760bdc681c455062d34060ad85570769307e2d08c1e99ff0344069802499fb052c2a2829a997b06c41ab8cbc99f7082c65a40dd8372035406e8ce5047d33de1e1816c983704c428e8398982b0ac40604bfb877a244206ec2b10372035460d809b19ee08dc0e48c1501ba0b4c2c082a50432101467c803b17f533e65d68025049e0a1267bc2a51959305660a8c1b013603541528cad04320ffc0f8800d01812fae04d81c917d533d604d80c082230a3c0884cf3851e04bc28f827899e32ac41118aec99df2a9c1118ade81fb03f448a4ced835a051a675c51d0a6d04460978ce6821f0444087819c992705346494ce990020f0c3d84ce78b4e31860d68c6099cb160c1694ce3801a005c0604cc181be12c46604cc3842e12d46614ce186aa23fa66fc4bd01c20d4264ac21d132109de09c827698f7082c64a463b8416151c0a78c7b053a18bc31d4cdd813632de23f8216994f06cc63d45d78f46245c1ad891a81db03240d18357196e175c07640dd81ba07a412040ef8362329c0774cdb80a2078266cc23b032a0a2260fcc69183e15aa611c5a118453126624824099af0b9417183b284ef148c13b45e9869e30bc61d45db8bd205a22cfc59f0346122405685da99ab0edc0c78bb2999f0b4c2c08583199d186e317861a99a710541774cd1831e0eda1f9c5bf07e5333e0f18241032a0a1a61dc0e1187533362df86489997020c07d4cc9983e31a2663c18f01f533162f5863d059d330e2428bb299830c041a84cbf8bea190265ec0c901d932ee65482ee895b135c04d84ad042d054e33c868b07c505460a88153004930760ed82048d6b1294063868b0d22186424f86b5183a32ec076434589520d12279c4f30b3108c62548230997708842654cb988ba16fc3014c5988ce316265bc3c30b420f4265ac14b0a8a0a72659c47f042932c62da84d88cd319a434f4caf8d3a19f41cd4c6187c631840a34c9d8b5a3272656c23b048212dc10c4cab83a232a63058650994f175c1f14ca58c321752651c2cf18de051a1a3c0cf068d05ee1e1817a9943155c1dc4c7988ce136260ac08317f505ee0d3835b015a305463c869102f6127c07640bb808202ea2ecc2d10bb203b264fc0d301f5327664486bb0995326e04180f69933119c26a4c9781ae03ea64ac14f1927151c14e4c9180c207ba647c21f15fd323606b835109b20c3407d4c2398460f42645c44903dd0eae0a683c10a860eaa302c41d0446074c302848e98f3069c63c4c7198e2132a36dc5450db612941058c6d8d6618643168c6d046132260d28c80990f31ec642c64119071a4c1f14c818b5a0b422ecc5d90c8131fe06a823e98fb0b4411486170c7d31ee2d782d098f330542f9816c98d703546354c77829605b263ac09d018131ce2a683b68d77190c35d45e98a9617a2638c6b907c531be2f6864098db05ec14e46b98d261ae2635c4b3047d30ee25e823e9857150c1d44c238ada307e360868c983319043498c46982f193c2fe4c0b86060c5a02fc05d00be06722e1c5c30bf93016212846897df060434f45db81da132c2ed86ba97cb12c41a84be3802e02125ebc41f18ad134625884d0979b12c426c4bc58b422eee1e18c6890b7299c547822114f51cd65588b8304422c8a37ec4b30479095616382548dc70f3c5e246e185ae2f3236fc1c718751b7616b8c0a87bf169c1ef46db8b3e306236cc41917ad1b5e15d8bee8dab00b461546d18dfa1cd2367c72910b51b260e38c1e8d8b0aec60b46b785ae3012351c03718451a562da84d68d1306245dd468585b21a8a322c1bd17c50f8601b8be4848f070c1234231858208c2106c1c104190f461e783e085fb0b6417e4279857e09e20f0c1bf03c1077e0df81de84670b04119422f858208ba190c2db064107460de81d08497070c12542cf85760b3a166c2bb05990ba616b82e886db0b741b642fb85b20bea1b4c2dd06d10dae16e836a87570f441d5434587aa0d122fdc6450bf5190e32286428c6b191431a461d8c8a18722f7c6450bdd176e32285da83031a540c045f58d2a17d2334c6950cd118de34a86848bb31a542ec45ed8d2a)) (q (ReplayFast.packedGroup 6 0x4d40a24165866e294a0a2c37b13f903a622e80750a5614bc45f8c1a81cf105402780e7129502be019816501d202ba09acd4d026a293c51083eb14060fbc0a243698bde15f20a2c033082a0bbc32686b10a0e14c450e4135944235341f580331406105417786470ce6351409a8a1704be26dc328860b0066191209ac3ef1a9a28841f580331406105417786470ce60e7c1b78369026a194c046831f0c9a1ac40a285070a620f5c48685ed0ff105161eb806b0a0e14ac298890d0ff2339c0a283370bce19e41cd40ef86ae032407743eb940628a451b83eb0a622862004c39f05b627dc33185c50cea17f4004836e88770f6421f843d1386312c51243eb946e0dec51684df1406104c49a83cd141a267c0de843b07d6158e28386650d7d10ee1cf84df08260b6c4fb86630b8a1ac433a85fd0a060da41b78439087610f42ae8563026a32ba506c4131aa2097c5064d5189be351433986bd0a0d0e9e1d383a517dd291e1ec89d31896291a510cd4d140629846a88389145e104c17786490b7e354c2988a209aa7280c521841308b935460198389145d290e1ec843f087a27346258a429a9f194c47046b98d72132a0e7c4170062073a6a6c38b12e935161cf896c9a6b0f5c1ec8bfe8d0f016c22082fa8d0706b42d38c690c6b1ee429d43a987ae2f1c284815d1a89002e27085e5083e0b5c1f081010a12141c0d0814d1a6a092c12483c1075204bc34186870c4e18d42fd8cf3001632d2493c3cd07ae0f6449389230272306c065867d0bf1352e09881ad0b42318c63445c18b821932655c3f51955352620f8c408f4f03ac19b87a68db3088436c4d4787ae0f64196832b003a100c1b949ad935a1942199c3d707b2029c24283329a8b15641e5439187260e441a0833f17dd03361aa87fc8197032c06685b89a871b1c29d4d4187ae34ea627c11f189e142269fc7f9077e1ec269ec285050e09440f3840c92d30ef44004231819e08c2485c3d712060ef44854965821a0dca27cc3d701fe040c080896912ca13e41b94d3b85ca303269cc3d707b234de23e832a9a6b139c2a2824a999b333422d49f7811a27da699c3ef06dd34c614f8c2e8cef19dc3104bd197a2348a696c54d076134ae23f849c9a4b11f41974d21890a0cc2237c08d08de0c8267ec43d00a60bea49dc43d127528c61b78d390d09083e2388221041d26d621f8cda936710f422e49ad8bca047a4d4c01d018126962118bbe933b26444cccd2713dd265621084e103a2092430f860092db0414274836e92bb34d434f462388fa12722ffc6430d9917c631185fe89bb16a4167405598aa1422005c1bf011e0154005429b87da0922085c5f104b2042c12e89b4821717c468e82591352137c518895d133a1374085896d058a0b1c12b80ff132a141c01b8999134a1784090829b023d269632682f0932b00dc62a44dd9a3a26a426f840307f233f44d989951a42142435e867306de0e745fa89a5073e13744d64d2188060fe42ac849c9a1f16e42ee4995932a343a67eccfd1a1f096c4b64cfd9a3a26a426f8cfd0d8614242ac82c50586159c69089ac99fb193c1784c0982823102518c5f11462107c12c899c946317c412e8259136917c62f88423084228c214dc1a105352efe01c81d0915b005c05e45f1929e27ba26ec57509390a6e27e8d1d048a0b1416382c3051e0a44456814b071e0eec0b685f10c5a0a6c67e84dd0a112906028814100dd28d629885069463097451a46d988e21b624fbc39f064524ee029893a937710f44d8c4c708b5268603989479866116a49fc5bb05f524ee19b82fa91ab10f422d46558caa0c8215cc9bb058e0b2415c88d5186207dc0fc893b134226c44a38039005a24fa4a3c2c7059230c40fb8a4108460b1c1648c3103f20744304864f0d6e251a4f9c175018126c64d0893b04d228d24d0c9eb13de349c16382c9186207e40fb8d31134224fc4b6802d0282255c2e685e1023e26560808103132a34744d4493b93de0b1c1648c3103ee24ea4a5c02d05de3024039493b9322107c4a748d5857226ec46a89b08cb3170432c48d5940228c44f789eb1a622efc49d88d487e713841f94883851e0a44441493b805a27cc4ab814104ca25ca46ac26713ee252c49d88d5185a3494353493b93ee00dc132893a977f174435489f7177e00b401b88d5127609ac4a58c2c99570ffc24e4c83805a2efe2e8865105dd298e16282c705920854695821294632efc518841f04ce298a62dc5cf12ad2efe20a841304ce28d24fbc1f503d526c615c89f71362105c20a899c936328c421189b0892b0ffc24a49f7857227da52ac3f507fe1262085c2c5058e042c12b4a51977e050a520c269136928f635885068c0700e430181d092af014c03a494b92ae14c44a549f793ee27ba301c6030b7e343a4fbc991129f00e4655490980a6050403a40b1811602c2470c64705dd235669882c7059210dc21e81f300c2253a460c485014e086a45fc67f0d3d22f60158644914711dc19046298ffe189645188c6857326ec698859703320d4415c8d331a590ae615c89bb1a620b1c1bb83811a6627dc3128a41147a0e7c3fc8911118204c4679851d18b518964dd8d310332165c1a882c70586189447187f9121a244447c88c10b5206ac6798337190618a2312c9bb1a6206642cb83510c4a0cdc45f4625858e) (ReplayFast.packedGroup 6 0x169c0d6815318350c661eb83bf12050bf601a8bc303a1024e14f82848017024c0058d4c8127002c4ba80b11316105c17c89d3138214c430183891385002e18d89c305fa1054177864d0d6219442f2800b1396024c4e6838313a6137c1d4409385f20c6c4e182fd082a0bbc32885d30c8e19cc329800b13960c6449983d707b2024c4e38333065a34e45ff89b9010e27444af82211791024e1e683d707b20e7c1b5890d06de23e41f784e506461fe44888093035a169c1c8431f873e34cc4fb431b8016272c1c389d309be104c1c089cd05f20b6405783d707b2272418d89c7066634d44dc895f03820cac69c846b13a208845e8431b87ae0f6419b839f11f1002e00583771385002e17c82d9082a0bf4177864d0d6219442f286470c3e0f5c1728c0d137e070c1b0831912660f341ba8379139a274c270800a86330f5c0818101139634ec4df42fd806e00e4058898a82c300a4484400b87c2315c6208509049205840b1800b0786249a17cc3d913ea312c4de4263856a02fa0e7c03705de191c30f8101049233cc62041459a1a0742057c43f087a098c17e8d41015e0be40a28029039e040c18d41cf87b2272c6258a3e828b073c4ba40af887e10f413183e507da073c0a28319015e291c298831118ae10ea057c2fd039e051418c83e5062210ec65d831907ca09840e880ae863300dc188843a85fb10fc21e8263086e065c2c98285039e051418c89c505fa00d401480af067e254217ec43f087a098c0e78145063227140cb8593050a10dc17e80af063e0cfe0fa8c38863f073c0a2843d087e098c18c8a0f02020be418dc141087a10fc1f283ed1812047c21d85e3070e1b0c51a8a46863310fc1f283d918960c2c4df8943060a04040a08c4108750bf60e78145087e10f413183e5086e0f640e886090b9e0c64625830b1286050417e4319887e10f413183e503a2182432781cf028a283c080831917820be218cc3e506220bbc21d42fd981e013403a42f987b225446258942839f115408b80b1015e073c08b80b1015e10fc21e826307ca0fb45238531071210ec01c8c5684c70f6450d8c4b1381083e20183f9093902be1ec80ae841b026c10b41df8ba2196a0e7c975039e0e344f841cf9406105c4a740e980720bba059c19b031603ea058c26512e9022e1cf8a1c80b3016469c897501d2073c02c80b114060ccc4c68385135e022c1c4899e811711c4110808b08220b5c01982f9136e0dec4d582ed0c8e194432586730ba61ab413180b3091e265c1e0896c816303a402c83850712280c20883330162077c4ef89db05ae0dec4ee82ed0c9a1ac410784df0419083e199826b13c508362b3850283bf0e244f88a0307120dec0ef820f082208341358a5f09d2097c50b420f940610fc21e826b148d083616b8471038208320efc471038210440ef82d705f2290c52d84df041b305c17641df88e208840e08411145a10ec0ef8a2e81630e24501841106660dec13580b113b628b421d8a2f146e0704110847103bf0b742b384df0d5502c619983190162278c29889d881630bf418d84710442022c0198411079a0f5c1ec86e103be0bbc2b2855f0a36191c328864b0c22174c356820f041a344c0588d23091a0af41e083c3018e130c491866906890c6e1358a6085fb0884019837b05f2296c26f81de85f30b5c36c8bcb05d9077e23881c108220b5c17786470c961a643568457091903a6501898701d210541c48a3281d3280c02c89871a8e297419989e101d20f5c1ec832b08d60e24519803311c2070418d41cf80b2280c0ef82f9130e03a40e78d4714b903a61ec843f087a03a20e7c1cf082e06f41eb83d9063611ac19541cf86660bf430081ce86370b7434c84e909be28541318a6485f30c6c238808b00b20ccc0ef82fd0062280c20b81bd07ae0f646a3832d065627f400b83ff181e27d421e82dd07ae0f64449888f11220d9417c83630b850c6e02c833313ad0bf6111821d13c1077e69c805882cb0cdc343405980b204ce1c2897481d3291462589d081cf11fc10c40af887e10f44c58c4b134502360d985af18320b3a02cc0ab1406062c0c983cd07b23534073898512fe24c40bc898905b6023420980e912f600cc17786470ca2192430686530ba2174c2df814500b20c8c1f8847308ea05944be8c4b061625c449e8051015e16e4616807503c204cc29585310a5e0da40a14165931226144bd841300660bbc3238653011a02ac0c5819302f2016418f8337130101660a2841300660bbc32686b10c8e16ec16d8931079a0f5c1cf83a513060b94606897703861384685852b0a5e1a64239831b0d3e19fc0b283950732016417d416587b224841df8840828b0f6421f843d12e2312c4be4135907a0efc48b40e986ee260c1cf89810156066c0c583d707b20c14188897d127a03d43d340e7871228846a68a0306f60fac16b8415006604d40738a4b149e137c177864701d21a640de81c3134e097c50840e987b210fc21e89c7189628e2073c0331406105416b837b079a0f6404681651272297c0a286d501ce191c32886490b76183432985d10ba616fc1918321015e0e940748a3f1896272c21f8051136a077c683845d08b6147c252812f0a5e0e9a074c43d00a60cfc07482fc82cb00cc6a789f6828b280c20a837b12aa0c2c1778a3f0c8e194c0b28320826b))) (q (q (ReplayFast.packedGroup 6 0xf1427d882f048a28943f088550c7a190409c86c70bea236c2d686d702da20923e5c4bd0f960e0451947cb8f96081a455caed1646087c5c1436981060da244fcb17043e2b8244ecae3043e2c62417cb7b16a62c74573821f05d11ece3d9882e900b0a443fd4369856a0da21edca2507b51f2e2c5858313ed15e62bc87ca86d3273407b85830dbe26c42c5859119c60da42bb825d04ce28d21b4c2ad07760f141b488048fa71864118461b90aa186c49481a5191232fc0b647c7851e22ca3dac5790f8e1f4a3d6c7ad0f69201615682b5105e239447488e70b4a31a4345862d1112227c41688d311c6082c64943698fc218e43168855100905b61b4816d029a2362402c895121a235c63d88a487b723a447385a511ca0f6c34586191112227c46f880511a5186e49588dd113a22ac466861b18f520be517882e9253215441c45ff8b5217fc16747ad85221eb2492c013003e0302466c8ab11ba249444e8805841608c23f0c7b3125a16a41684345868a233414887e082d705341df816a8273201449488cb11ba04e449549978b1616444cb4bd18b5a0b3a3edc28d05221f6a5e5cab10a622ad24d8cbcb08f212cc4d844cb8b5a132a5e5c2b51796124c26684790b22020c10389cd01ee075444280c114ca005c5068204900b232c1458804979711e44d8c49903ae10944d84bc9838e071410146b98b5631c21eec6b907b92f0e0d98bc18b5e321a5dfc5ad09912eee2d684c90d763202532c9c31a7924b63d98ca7190224b2414c3b706e50e5628e83948f6728bc0d581a50f651ed6414828b0f69236e2fa883d11b605b2466c34511992986670891a8dab169c36a833e8bff17fc29c4a5b86ae1fd2528c05b03c1293e2ce8bba9497179435448f18b5223c23ecc2910fb118d62d38634948f0c540fe4a458a3e0a343f84a4386b6239a51fc2d3030a0a1a516c25109f51eb63d7828d0f5923c62ce88f08adb0f0c2b640a3814628b251cc3bf11c528d61428a0d03f928ce18b88cf88960c0a421c0d706991fc62d488428fc71f8c14687f09173233c45c49098b522422517c1b3034e06b43d743eb87d633e2516c481043512fe1fa84be945330a4102425587d6095209ccbe9027218c24e6c185139920be3f781a1105d289647388e506aa237a25fc3f7097d236e0a6814b11b5288620d894a941b165c2c585950b06283250ec3cb071d286e04c80970339285628187889423120410b4a0f81460672506cc3703e527de13385768307060c66349dd810627724e5c18513951b8e06b8cca8be70efc0a686e28b8b0f0c2f985c493eb120410a49e384b2081a458c28f1161265e28784fa8c6b265c28e863493c307240e381cb19b1277e0e381c503f92776233820693b706c41ab83e293b30c5407b49d7878a2fca4e9cc01018600fc07b49d1852222224e7c285050604f40f749cd832a03ea4e5c19501f1272603985cf8b9e18824e3c479092d271604182049387071c0e582829383110c23444b988f212621cdc4b90735221600a80210181220e0ad82b68d13078c12882828af3220c442452384a2093425d8021195909de66781e30d1104e629181390b16164433e862704ed14f60e481c70d7d09de1cc827706c2091427d45398a7a15e429c49bf8a3a14ea071c0e3033926364c6878e937b027c10b49bb8262257a4dcc00d002e06d406049b585221b122b6ccc90ad926c60418206935f118c26a49a7992231924d1ca510a6d265e2d383e2931b0d5c44743b986ea0ee22fbcc91124e0c5a1e8c5f707a117ce2f98c6883bf077c039498b8566126a467c2910516233a36bc28d0dad26260f181fe8b7b01cc2e585bc930f16ac1f145db8342176c0a14985887a32e24c1c0530dc223524bfc51f051e14ea21ac515086925f614f826c80cb312c032823a92ef16a44af497184b20a124afc1ab1945253e04e80bc927300ec4454935891223aa499c3c3011924c60ad82a2924f01a40f74923891221da490c051129524260d588429207147c0978bee91c3169c0d683e2917f05d405f48918a861a6a445c09902de03023e3c28d0f8d1af606586bc90870b3c6a1863c9083318c1f14807887e116a3d3c1b30f4d1ee6421884d051e1eda3d3c5af190a2e7a370cc3300e51b7e0dc82d28db30b4c0b880be82ef05dc05f46d78a3e14ea36ac7b907c51afe06a823a8d5703540da80fa8cff026c05e46759a1e0482334c03b0179198e0988c608cb71384080824a8c8b3334177461182020c6a301c2370429102620a8c0884ab102412a45fd882628d22f7c411136117b620a86028ba733c45c145c5834e33da0f5c1eb0dbd0fbe22183ee874b069c1d245c3806a07422b2c41113750f7e1e783de81d3108c074455f8b6a0b4a1f5c13d07d50bb616b82ec88af00fc22b452f81ae2f92005c00b139d14ae20a86b68a37011463a450390d60d5c438448f995a084a246c415177d11d622184450b3111ce04d8097047d115e0fd8c06887705541da43f1831a06140bc43ef88f2109420643eb83ca0a1a1f2c1b501a6067217ec10105f90ebe1ec80d703390ea60d58142874f071c17084530a910e961df8c68873712d420643918b5e1b5a1b5c0a5075e0cc210cc09b043105ae0d3816a86d3069463b4345851a0a2c403433f8b4e33aa199c33711f90c8e209853111150c6e270824882a7) (ReplayFast.packedGroup 6 0x27ca54fc10306df137c1b74a4b8786069c60f48f18c062fb45e848b5830a0b4a0acc7bb09b1055e0ac81568fdb00ec47847df8fda0a4414687de8fdb1fb414788b49483154c2068325076d13ae27584ed0875055e0ab802494630d2c1a6858b19a1056e0ad8ca08aa7153c2a9840c945b12c45d949f781ae0d424fac0a50661249e043815d0171197e335865e8fc301043f0491187a60f3c48248f1813a0092442c097013a2eca338c0730ba219c23f0c17518e91f2e27482488dc727d435cc8c117651a260dc86e28cdb029c69044f58026007c05e44e5974207ca262c4f509e2166206ccd250212036411f43a9889207c20d1c1a103461df21d0c66d0c950b3e2d781b3059e18f4363851d0a76190434983e302621a24148851d0b5e06cc1e782bb06aa131404682cf0c7a18e42f5867d0d360ea46848c1b09ca0e84081805314611a2614885af03663314676463b8c7a190433e86931a12276c46a8bb10d09186e2338cb08c0b292c09046038b5606c41ad83e280f30a445cf4077896216c40da8c8c800301e400080768a47113c2cc400989be002228acb471696159c5a6450f838e090a168c1af05a108ce1ea82c10952346c11944d3835e17fa24ac3f5092912de23d84968247162c2bf84d2823b0eec1ef40038246000c08e444d9562087459144438052290221ac1b30c750f6e21187ca86d3121c1b443478b4e23c2190c5250d1109162548346846f120430141eb88a6249a0e9c57304d905b65a58b3f154e2b7c20d816d1952074a0b6c2ef01d200cc54f4139856604e42c881eb046e05b4367825d050505b611b851502da0c4403f813901862e4a11bc1eb02da110c18a84d506220acc09c858b0b06164415a8577055a0eec11b86cf0da2270c141828704b209440ca89cb086a148c055839b078a186c1ed42378ab22d2c59f8b4d08362e4c12c8265165a2b1427085c105e107ae0b68443062a0c2c03d82b30272071c226882f096e12f40f585150a1e103417186d1048907ae09c816d00f620bc25e858b0b0616540f58443062a1354185831100fe0acc2ac8591056a15dc1dd823704b2099414289cb18ea09141908a2515f6215443f432196fa2de429889f6848b13545a58b4516922d041228b42846f162c2c18577056a20bc11b81c70ab210d419086d106ea1f82190cb4b0c0a31d4190444382da0c4409c8443096628442578af90566164415a86b90d9e2e4a35cc9c305060a1c1288c4d110a272a221c479145a04e435c8443180904d609a89108d7304e4159816d00f62be418886b9139615642c88ba90d9e0a14143825b105e12f457d89af13ed2ea60b68ba786222e4e59f8b199a4e2b7a190cb3f16822b7c58a8b45168603a423b8095066e0c8235cc16d02720c2c243807f0566128415a8c75108626bc35c4afb935e2de42988b7c95f300fc4d84a35862a1352496cba7125a2ea410e8ab2911f223c44a8355112d27de5be8b5313ee2b32519c425093128b628a8498859b051c63782cc9423018441749f7883e00dc62a850a936310bc06149af90d621ca35dc6bb17a10f762d583dc9353105c426c05303a11ede42387b705222132302cb1515be2a9c2388604925b2e9c10f8ba890d721c41aa886a8d771aec5df44cb99021aec26548a3812a228a40ac42111651ae615a88150f6621cc35c8c9d10c9205e54e8abd02ce2baa0b6c16d01ed20563d48815102e204c0d683550d7124a621684b891b3040c6a445f7883e2bea144c7bd10ea0a44430416d82da0a2409c89af1802273415980e50b2217dc09c816d139a060c25988d9105d0a260b684b3095e04e4072859118ce13341598183139a2364496882f05be0a24494492d899a12c4519492993521b3c5a4841715bd23662cb859507ca338a469c92d16050a2614481cb04a23132467c421170d1f862c58591089a07c44178a2d097505b63f0858b0b0605b428b88d88f97106c20a8af886ff105c20e8423172505b609c816d06fe27043f08591056609743e5482f889a07ba1bfc13902da30043f082b50b06162c2bb8885124a338c1bf82b301ca16444e685f686ff04e42c58591089a07bc0f884bb04a213ec1bf826c8fc305b425c440f898e2a3a0b6c2f30b2205b4214840f04b20acc09c87cb862e03944e6828517561b3c25fcb0314fe2d2c59f819f80a228820b6c7cb081e160c2c585150aee0fdc469819f02da12fc421809d078a0cc20b6c3f7055a08642c1858b0a2a15dc1dd82b5056602ac25e83c5105e28943f088550c8217d40b689288f97103c18484348bef1f2c14386ce881f10b4212840f097a0c5c46981b519c6233a207c2b3084a10b409c8c67081e0fd40728591139a17dc14389a98d9e2c0c53f892d91662b7a008c011135124ae26f85088643197419048dd951e29bc10f8a7a8f972d2c5818a7f0f962b7a46dcb7b043e2c7246cc3810aed234e4e681830b2e03ec1d780d5097d233625a8bf510851f7614687dc916701440e847cb80a21f2a412c23714211f2e20e81d180562f7c0e8432380520c8a36bc03717ad1afe0298051160d0da620d8b96827304e44d88c988273020c09c433395ce088c5564245898e0cca09cc2b50b061b7c3d983690a7a12f425b89b10b16164407b89cd0156221467187cb08aa119418784bb14ca143c2bb82ad0776086435f81f706ea)) (q (ReplayFast.packedGroup 6 0x6e2d383a4802b005400d817d0eb10326148897680371d6c00a85170262056c28e82df05c20b942d381ad00361dac064811d02fe0fec0a1411d80d6020c67682b30da103260d685a702620f4c2f385eb0cf21a3c60d8d0907be23841d283a305aa1c4c19e85f88037056c00a81ad0b4e04c41e9811d022e006c47080c9029a0f4200dc21b00361ba210dc1ad0b4e04c41d2868f0bd605fc0a1411d835a169c28b813107a60b7c172838f07760f7c347867d1a12032408e821b05c20b8c062833d069a1d52064c68b0dd20b5418e85c70192031c3898c610e150c760a782ad0e190b5615d82c10b3e1c2a08ec1ad05be145c172838f07760f7c347867d18360d941b185a70262047410dc5f305760af4160859f0eba0a9439d411d835a0b7c28b82e5071e0eec1ef868f0cfa34242ac87cb0dca04740bfc2910de1047602b81ad0262147416a811d0daa18d408c841302fe1af4284417f88261964342417d878a1c620b5c5b30dbd056e00a83c905be0b9428b8c62823b0b7c17285a7035a268c0a184fd0bd60e3c347811c80370d6c1ab801b0e35008e58a8adf043e2d2a010cb1515be0874553401b8e561c4a00ac75b14a21d8c00a83c30b42069c634868b0c5a0d4c17182e5003600842cf873f0eb2056c3a38cfb0e71008649982910ec1006e0ae82df05ca0e7400d81171439006e1e185a1034e31a4346854b02d50056011801b004200543818761035a1d8c2d08353079e0b7c17082e305ca05f42f385eb0cf21a3c4708c6907760e3c09584a90e2e056c518870d0e26176419d8d090e2905f63b1835305be0b9410d840502560e3c1dd83c702fa14743ab417d8dce16840d68c690d1e1b1c29b850109fe14ec33e82d502fa05fc6768143063a306c3ab431d805210e40818bc70bba16ec339869906da129c67e8d0882ff04c43ab417d8b4206b4634868f0d8e14ec29b868b0d0219f434983cf02fa15ac18e814702fe04c429f456b835a1684634868b079e050c6a5817f0a7f22443b4417d98361da42a18c2b02fa1a7a18ec02909fe1a3c33e869305aa0b7c1718103178e17742f085bb0ce619341b7836d0a56150c684869f00a633f4513831d0b7110160d685a105be0b8417284a90e2a04c4676814300d60fee08b838f077631a434786c71a0614ea10dc1ad0ec60d4c1fd8021080a0a442cf875d05621c2c29f86e90dbe16d438d82a50e1a086c384849704161224592453f8e161c1c0108405054a1c3410d8709041616ac38d8b270a62119c59143538ec613f42b5838306a6167c2d1871105c60b9449983c3183e0a4429f854307621c122d1c2e305ca1c741e18c1f0a7e150c1d8876c86a715ac1c184fd05c60b941a983b10e3e1be43ae8a2f188e1a3434b86c10c8631bc36285a305221c1237cc4fd0e910d4e27e853f06a6335c38f8c1e8953147438a43538b1614fc2d083cf05c20b8c0a4818f06a61d3c1e186f90e3a1c2c38a8713035a0b04098851d09511d3e29f84fd183d12a6254895c8e930b8c1728c1f0a7e15142a183b1054a1d222b5c4fd0706315c632856b188e1d3a2b5cc570b421a3434b86c10c8615ac0d6874f136a31be2d1876c8ad7315c38285430ad531961de8758983f292c60f81ad0df1316656f82e9167d1f2e06480c70f952946011801b0042005438145a38a86168c2b5465d8c1a1dba237c337181a197423745c58b4217123e5c73f18c21d523b9cc8300e91dbe2208a508ed70b8417188428e570b841718c5a8e3f1c5c395871e8b3f167c06e875d8046006c01080150f951d3e158874e879705741e546f185661d3a2cfc6f10e9e0ac42cf874e8e571cac3b940ed815a03b2395c3bf0edd1c6617182e51a59167e395859f0e320fec20282b309391c663ae85b518b1167e2cf82b30ec5167e63087390eaa1c4406483590946167a38bc71707820f0c3b547178e320ef438b4c6382560e3a630c4bd05c20b8c070835298ab082c62a4c5b89620d2a62bc15519ad315665e8ca504612ede0708bb69847308c4384c29885608fa1d0c3a106b9308e408893310ed30662d88caa87a30efc1e84c178786069c611447988f211ec2cc40e39436038a607c4b317d108fe25d840d08fe08fa57ac151036a067407c80b51759211e23c847f18fd0f6e4258847101624cc427432981b60ca21bfc37f07b62bd42088af2981b00cc177409f88fe027a125c4e1049530160198bf5882a10fc3224be98b621362120c473018108562c0859109b1027e0738215013e0902194c329176528b606b8a2c843311fc10c424989c209225efcb87156a088459345558aaa0a8a218c43101852f460f88c3100c608fa371cc5b0c110c6e10980db0dc5077630f81bf09c2040434c85b903ba0c6a5dfc42f040d2ec626f81031a292ea645c88088bf70afc09785fa941f1fec066c0cd0fe91ad62da86de8c07084c04f8a0e8b5716ac301835b0d691f2e3a7874d00491c0e38187010049041608287ca866311f419847b5880e0ff424e45798f6a15e25d0c1c9125a1cda2fbc4150bed2bee1ff83f708d127ce4448899137f0a443e6450f8392143a478c24f05011ed616587b48eff06ac0d7877e8c7718f4363867d0bd60a440d988f10b4e342409889bf067e33b420980530c75092621f827108ba1a84306861f03c2001c12441458842051449540418082) (q (ReplayFast.packedGroup 6 0x23ec48283cd0a3a16a426e86410c7218dc316869b075a31ec14e833906862294104821718d61e7a0a7c0b3011635041b083d7121a17ac48c82b10556239446b814f02ce1fea0c9c1970b260a340c9416785760f5c486854307b223ec4828197079a164c09881ab02ce1b141458193850a230a0b3c63d0c8219f431b8181072e0d041d6408b811602cc1eb890d112a24140cb859306320ad4159883911ca064c08b825b02ce1fec14281310bb60a2c461419381160eec02c85170975022e05983d7121a01641dd81970316064c2c983d90bd604ac158817911ca2ffc25d825d122e0a14461828d0116287a25dc5950b0a12ec1c745238ae6127218cc14d029e20e415788d682cf066c0c580ab015a03e43cf40b381660c641eb8d3f026217ac29180590336062c15984a30b5e059c4af87a700d60d5c2bb80fb0f3915de05985230bd60f5c15984a3063234fc02c81670f4e0d5c2d7813112be01ac0cd818b077e03ec3c044a3947220b20b3c5eb0b0a16341dd85170aee124c24883d705160a440b3886f077e20420b3c1970b26152446340b387ae02cc15a8167056205a414884a2816702cc15a83d7094502ce02c818b0abe01642ca858507ae0ad4485816702d214740d680b30fe10ef63d283bd0f39132e02882f889472fec48f416991c60ef4475416390ee0ef443740b388aa136202cc16302ba17ac29180b3022e0eec2c6858507ae16cc48689150ff6053425181a10bda239464486410bea145c0b48577099601622f6c16302ba0acc2f545b382c60574291858503160f5c2d983bf034e243c4c386970c86322416988e282c702cc0958162899711542438bba823b04c408e416792d21fe20b1c3d70a4620e42d988390bda2f0c41640b3877616342c2818b03260f5c05981790a4617ac0b385b302c620ec25185f30aee121c3d881ad09960b4c41645f38a2e17aa2f6c58503160b4a0b1c3bb0326062c05981790bd6145c1dd8193031602cc0bc852307ae059c1df890f094625d40b185b30bd616342c28577090e132c15988e282cf25d41dd8193031602cc0bc883902ce258a2f5c3d70b8b171448c890d078220e22e2c5ed107e0ef441b40b381660eec2e285eb0be603f450345f387ae0eec05985c50bd630941eb85ed07b217cc1de88f9106e0d541588bc311c517ce1ec8901107e0d541588bc311d517b61df83c3122517ae2c6858506f215da2e2c0b307ae0f645ff83bb0b1a16142f58a4d0bda0f5c1ec8bff01fa30942e2848912020d5452445eb816617ac1eb83d9073e243c48688f911260d542f989130912295a2f9c3bb0b1a16142f645eb877616342c28a5d0bd617b628b85768bd70f5c1ec80fd184a1714244890106aa294a2e2c893077a226a059c49b056a15b41dd801107ae16ac1b9838f062202cc05f45b386aa20ec1df890e8b57100c1fc84988adb15cc24d452387ae0f6447c88fb077e20ca27bc42d093113d6028805305f112ee18784d886330c6441a43219312078c19081d503ae0e8c25d856c87a3269c4dc81ee82fb1ad436740b982822ec202ac4230072015200fc41f0ace170460940138dde0f4415a870f0e6e0f441568745015a0f4415a801f002602e40d781c902f90f463da84f507a112162588c78859b04bc1664217815a13da053c0a7090a085a225c0df004901de04e8045017a146c216847d093a01dc24c423f8896148a00ac015047d168e00a8af48b3f0054614456d802a31222b5c0150fd9154e00a8a408a9700542a94157802a055a0acc01502b1054600a81508a93005453243eb802a0faa1cdc01507350fbe00a83ee8a7f005467f4537802a33e2287c01517d512ee00a84ba8a03005462644ff802a1eea254c0150d91129e00a854888df00545d64025802a0092206c01508190b360d582cc881719ac1ae44058d9e00821fdc58b09b10d960d3836487ab069c2e243d3883611ba1e8c1c5174109562058254879f108c2fb43c98b6a2f6a1e2c4170b850e960d9877e874704ec4784329896a0ca21cec2bf12050d962d0856c86c723344fb42cb85961eb21a9c291121109562928254863b068452740659876019214cc8db15cd09d618a8a7a84e7035c5d9423d82621cb211dc661114506be39e81af047614f41a9827306ae0d8c37b423b835e1cf413a81c7039214f411e86fd047612842c186f7030e0b4c0e281c90dda06cc3758b1d15ce087c265427584ea039439e81c703921bf414c8727038a0ff400f84070392004c15882b301721c8424b892c85331cf413a823d0b2227840e481c70476061c2c1829905a61d0214cc73d035e09d414c81c7038a07f403586ff02221d4a14cc23d0392071c11d8297830e339213ac1af03622f02139c31d038e072437e8766835f1cf418e876506c61dc425183d50396071c0e4853d047a08ec37a83530b22160c2c580c5031e061c4f082a30e861d2c0d782d30ea106be15f81cb038e07242d681af16662c745858297053209cc13a8bee86c7071c0e486fc86a71cf418e836306a61bd21b1c73d063a0d6c1ac876486a70d54379431d81c212f428742e585060a042c088b485c7082c2528c6d09910b86530891685bf11240fc8c3885ab0d6c3c7421b883e0bba0bfcae70bda2d4a0bec20b1545056e2d08c68828700b43b94015802a1d8208ec1ad108100563ab801514a1) (ReplayFast.packedGroup 6 0x1a320c9c2c7081a14940c989ce8d3f0cdc287435390c21ef41a988748d2f2584502822313211a3644f8b5a888b1114294468b9a321a2a253c4910926129c2d9447b8ade11ec24e466199361984635808313ba071402184671116158c4e684d5033a10bc4f185cb075632ac20186290b020562345c9d5192a2582342cb17155208845ad4681928e000233cc41508222d6a338cb151696088455346619936326466e808308fe119c1038c0f0755197601b8abc8c5328a41034625883a233a1d6c629075a1f6c3f443ad875a189232cc1a90f05191614787848c6f109424e462d815a0f522afc1b70abd17d62fa81fc8c07308c43045f980f6327a2a8cbdb139a16042d885508bef24e40c1459d8b4e16744974369883e108c1b48afc8beb11240fc45f386a628922a8c285049a0ada087c99d021d04ce162812102661542093c12700490cb6298828f11962344413832d115d17b62ab89308bd70a3406043fd880e0ff424b45e7858e06340ca89cb063233742ed413f802e04fa2edc2a3056d172e2d8813909b10fee2bf83fa8b8f30041fa89ce8b87298c0c389bd07fe07e2115c4b3045606bc16484910b62124c2b785b38a4a04822d1c139056d166611581af059203540da8c4501ea019c0f8846f016e272a17cc2f90f0d059e09081670a4a07c22a8c5510819150e2a188f48b2b0d5c46f4577916e15dc4774593835a1dea1d6c3ad1161149e0b981ba8a4b149c292840c82af055c1db458f8a5204822c6c311040d04fe00e813e8b0b15bc2b881208aef0a3c3f745638312066407d42498a62104c12443d582960f522a3c0a51a49150e45d828f0fe50d060ed82b9032609f41a0840c8a1f106c1d086b689f301142598473017a1aac06044f5827e03d2205c649066e102a279c43d09cb105432244dd882a333460640f9837203e2265c051087e2682262caf1174a2e1a199c33316f5120e0ab83b488f3152c1d844758b02164426b445b91721f8c5d4428b91da0a2c46444318b1e0eda1f2c89d16cd0f665758b21043e2e021ebc4210b850f366778b4a87972ab4573821d16390eb61458291118d06760ce8ce28757075c24e413b827604521c9c8e117da01e200ac42d0029019e033806301e90df62098bae86df00fc218436d87c2308410d434381c22f92196c545149508fe197832d09060ed2005c00b047d038e00580e28683002c23c43198016168a167c00b0c050a360058a1a842f002c26241f9801613920cec00b07c9066e00584748327002c279418b8016143a087c00b021d017e005805e82cf002c61b413380162f9a083c00b020d0486005859881eb002c0ce4077813a01dc69240b1866e014c338835c80b3104c2b1400b8016016409989fe815f2f540b24057898e2f3a005c0f5006e002c0c58cd31405002e0c581210c9216fc323861f033603d450180af082a116c4c980b100b227fc02b81f5141627b4005837d04c227f40b389e680af0f644358056828f0a441674121831619242df80f5140602bc616853113d9015e07a80b1062a280c20a830b147624dc035805913fe0f341c28981006e064c1c1837505de296452986470ca2193426f81030b7619cc2f286b106da0dbc09085fd12560e4c0a681a1028e179c34085c70756015c1a086848337349c07a406180c207e4645419791fe1e8c1ab891681eb03d44f8418b862a02c60c580f5129a349c058418b8632062c058805913fe0e141c08d2712f628dc0a080b109ea2f7202ac4df00a902c6058805913fe065c1c2896e832f02c44a0818b00b227fc0a08319136e0e041ba899f11b226aa0c9c05913fe3174529837d1a8229641cb8a12831702c44cd80f51a4e286207ac059070227fa058c0b100b20dd44ff40b18162287c02c89ff07ae0c640588a2309be0e0450c841f070a064c10d864d0d6214242ac83ad12f102c61e5805913fe0e041a18217063203d450180b1051a1f0c2e885310ca214ac51b40f5842e16540cb85850316164c21480f518ce0b4c26b86cf18860a1a07ac31900b227fc1c08375070a0f2c2658343042e066c0c580f509ba03ac3bb44dd92b6259c4b584f90975132e4c08a5914a6236451543cb8686050405843438632256410b805913fe066c2c2818b07b20e041ba8385032625344aa893d083e040c26f82d318820d0c07d895305221e1c43282f986ae218a10bc2f903ee0f2c4a1831912b201644ff838106ea0e141848193129a255449e89510206137c20f821b1882085c36b43cb80b227fc09983cb00b227fc1c0837513fa27c408184bb883e30221e5c31914150be618c805913fe280c05882f90a620e041ba83ca85f302c418c8593032e25240a08029097609641428a170fca0404138811f05f2177c2e58160897702c44a481410052280c2098c35183a0be2223c4e104e218445dc85fc8797256451b8a5f020610221d6c1030ca217941e58120872f107c6284343929a2f5c4ac431980b20e0c4ff42bd8202047a146c02900ea058426542178c8e0a3c32e41a585e2191c30f810109c2184420f82f11a9219341478a3c8327064c01b802d1279064e4bd80291299059e1388104829f111c18140b398420baa045c4e1003d01661eb805901662254486808b06c235040a782ad056a0acc18c88d7107223940b38193122d059e48b81a507ae24342a382bd07b2))))) (q (q (q (ReplayFast.packedGroup 6 0x7aa01ec015046619a401e4111942a0f2a073c7950b2a239201ec311062a085400a806b007a16d41698cb1030a12c41898287022100f618a84c1007a0c4c144822a807b28d418a84d90b6232ac107801515f208cc00984c105122124010822b196e039c11a829f007a167c13641118f12140c0884233801e2f8a0f6cae116b6088c55441e9957a2b4c1118a9a833b00ec4568084832300dc4d682ea831b2a9c5a28b3f16822d2c1e98b4282fb2b8c5728ad915ce11dc56d410592da19dc082413b91d60f0c4164129850a270c237412590ca21fc14887c0821f0d142bb40cf842e11e205ac1ad0fd10186067810e802b04942e580b5188a1ad403080150af2078c3db4015816a3114030801503c6212200ac0b5002a311416f80b50d6a018423386ab07b5005605a8c4501aa14f416486b500c21354423820f1956127400a812903c607a40be83da8253135421780b5188a04a418b8083187104a61858207175502d605a812580c2119c42440b5831a085409d81db0572071c35a80610322020c0f381e5139a03dc31480ab049e093405a8129024a274444c4125824a1f3a0c8c4d50276064407b8cab07a1064626a813b195632420c6c13b09aa076c15c818d0106273407b8183195606740f9418d995607b209dc9c5027505f6355807f0631058e16385b1094e135a094c4d5090e018444a8129111a206c1b288868277018442440b784da0ab412b40b5816a02dc0124129913624cc40e41258faa1f241ea87aa821f15141194093824a04a401240618cc20184049842f13a502a60c8843080bf0634054846e803b0074052805e815f058c438405f80be13d2049c17d0276043c04982c701ee08540c189cd09f2067414380610cc220bc1e88c1909b1024e35a817d0276043c0494017802e0c0a049c3170cc2085407b89cd050e07ac22980af181e31ac04982b682fb19840be813b021e13040728a7f16922b7c20b802b04ea132c5a08bab16050d761dc83b686a704c406443138966284210ecab515e20874593422b954e2d2459f8c05160504ee188813b00f617dc08783fb01e203cc01d806106a6160c2cb84b301ea08ac18987b506321b7c2f3824d0b4508ae1858353095e043c1154353827601ec2fb810f07f603c4079803b00c219842608cb109b2161c2d880f50f6a32ac1a9817d18720cee5818b4915be0cec59f435388de0c6423982b7049a179a115c661098205f461c8b0316822d2456f8b3f08820d7209dc3110276272c259866114221644143813b095e043c185822a8627043c2e5413b86160184330810f042a272c65884d90b6204ec216807f00f632ac3da868b04560a1c64880d506320a24301430d955a2d4c5be8acd16661a8c5bb422b8cc213040be8c3916922a9c5a08b3f1606110426e413b99561274695884719221012088c8750f7a215c0888870821f018408784cf0dbd043e03084cd099e109422a866108f6043c2b181210a320d4a087c9d9075202d411580610f6a02dc0da8661084a12742fc8025195605bc2cc83d108fa34ac0ba80f106260c340878521049e04ea1d4c06113b208ac18a8183056e109433080e508f612746558d2b0546211c1e8824d04ba05f453f8adf160620545a6422b85660ad44ec822b18d601842ba85f70ade13342678661124a338c64583a90ac6066c09084a70a0213c41da8d29145a0c0c290c66102fa143e58a8b4516062d0c23b8b408753276411580610bee24940088ce318d6198407980f10922133426784250512117c0c989eb09e908ae030866104323374157822b188a338c1d44405850e1012205caa915c2087458b406180c213520e4c17503910e8620b88b286cf0adc12682a286bb00e4272433d991e2b6219dc03917e909d620b802b1305072612d85da817300a405c40b18742304a030c30900c1024619b835d0cbe228a030c09116ce14bc18780910cc227646018aef16f613040728b5b01d21924335835d066e2dcc0588061021231aa030c0910cc227646018aef084603940308c8b151e01344a540b181222dec07284c10cc227646018aef01d21924335835d066e2dcc32885d10072311458680a700b601cc13a40918122117c33089d9016231ac1e840b181220c544ec809b104a1a5422f8661015e02c40068c8b0aa20ea2058c091062a19844ec845f19ea02be35583d081230c3c205866113b2300c05880af039213040728adb0d1a2b644c78471083600b428786b700a2191c324864b0dba19ac356835f091616840d683090b761a3416b81c112220f94220833d06762f8434c81310a4215045f7869d012219f42dc83670731102e057827593b21984601831511b902c6057866113b2300c07286bd015e087c13a40af815e07244ec831501620c2462280a70cc2300c26080e515c22b8c34f8ae48163198432a40af839202bc1848c45014e1304072802b0816067c5a780b116a1102e5828b070d3e2c22057c1c9062a0c2462280a7098203942058a81150a2a0c01c80af1825102e53a8a7714f200e42058c12839319844ec8c03053227643308c03188a3444106846b039203945438b0b00a228845a941c98136072401d80f301e20c3403d8ae716a62c2c5af8025037a03a420e82d708820a7c08786470d322ccc2748b748cab300c537447788ee025419b865502c91af610f8aff033e) (ReplayFast.packedGroup 6 0xa2426780150db1058e5698ac104422a6a092ca8102822b1a03fc00f002a119c22f846308ea0c24092816300fe096414186cf0b6a0ac41598bbd072101fe23a8163002a24b41998289009a01fc50a4125801e11d46008163002a049414c8a15177a16d414441638f6e1ee42da8a3e824b30041968475002a004c0b186cf024a0a0c128827f187a03220b1c5b5079212b2007c00f02c608141224163801e08141438c6709820cea007c287052e0a34233845f02c61bf42678425099a115400a80130612003c287847d03260b2a007c28708ce117c0b182970612133c00a82d3030e2f9419e850f004211f4197800f180d0a5e2338287002a319c1848b45142a0cd414b4163850e10942668455002a004c157828d1a56027c0b182a905950abe23f8425002a086405f82af09390a1e14384d485971e543d182cb0f250a1e143828d097d0b2e1d28a44850f119c6018b92849b0b2c41087af051e20c2122c01509820e4c1d4878880bf0a0c1408525032a11f402f40ed856603b415282b3049a0db414380ad06b209141b2885c850f2064147880e848b0d5c65e85d5093e199c3488345048a0a1c42943a9876e0ea40758a93180a29ca1d4ca69156e00b41d48aa0876f2a5c0758aba81eb028407a43a9887e2aec2728ab686b30acc152835887272e445c48b11180a2ae21c8c2590506090a077c5a701dd0dfe4728805122d0dbe4c6889486db19143c5435d8362069c3ba435990a6217c3c6887d18aa22021a9c50d0a2610321a2c813048a203217cc87110c2204443783bf072109fe13f82f906ae0db443d4047808e26c219ecb45184e1e3a18cc2b105660a9421842cd86a2037c645428d984e2d12070c4bd01c104ce2928132848703b443a828f10ad0386070824284ff1ddc3c582910f0d093642c828f10fd08f66938a6e81db1f043bb87a90f8a03b43df41d388922f42005c121001614a20c8c007032107265478a6f0446299a038c02d00e1067649a88e68317142c1f38504830b06146254127825a049a0b7c39b04e5019e0338c8a827f12245a5410781aa26f2079c92310e503261cd834a813330bc1a7407b88060fe201ec34f1895008e18a802280630cf4586402582e205bc07a402386220264018819d00f600f407880f3002a00ec06482c30566062c08382650046009409f828c80470ff401140c98d9e2cfc1328b18813300c40ce80f301e200f4163810700f6062c00a803b0192037415986df0b0215fc2c1826504b6270c1268885139e15ac04c8495070a0d740578b7707b2223a064c06b03921c9c39986fb047a03220e4c19d002a09fc0ce8031007603cc078803d058e041c03d80250ad607240c58015093604e44428a5519220c0c144850e839300c407980f1058e041c0c5803b04ae31fc012858b027202640e440c1806e317a011c7210e661bec391828f004500f6018819d007a0b0c06e82b305621b7c2c08583054a34440e980f300f600ec0608015049a221416682590b8d0b3642489af05310306060813f0bd5074e00a849a807b0674018801500d600f43678b49167e2d140e98b4b098e231447382cd0ff9074e6338b18807b067403d803d002a074c13fc06b06320a2423941d386b200c4079803b18ce00542f5849b068a09fc0e943199236239c3fe8353120d00f60358031007603c41ac8015056a126c01e86cf16922d145a584c710e500f600a83190e661cbc37d872d007a1c9a1acc2c70d9e27aa196cb530627349c573419d833a00c2167c02118b10a5e59f8adf16822c0c22980e881f303e41ac416d87b600dc0198a9a81f31e643d0835711f901fe1a682970695017657d8a3280af1df43fe835b0ff501361ea80a6807f0b1c2d9403d8b5a0c4a018c31100620dbc18a805705860edc01f80dd0372272c15282cf109200f4338403f80ae0a94018803f10ce0edc026836f062a017401ec8490e6a2f7c298887480630c2c18a805705620acc16183b7007a00c40b683a9091e0e4c1bf807f00f61b7c06e81b901f2272c2c082cf01a20934496832d0fa10e4e152805686ff0e4c50a884919be0c6c49640b192e606944f2403187520dfc24780b1031a2aa40188ae0831b00e41e940b188f20bbc32886490c1616fc2468459087a2b8a02bc3b7062a0c44185849701ca0a245a58aa7167e2d145a4818d0066304c263864b01621ab402b4497876e0a24026448f87520e4c26382fb95de02166938b5a809b0c2c188831516962a9c59f8b45169206345a0816d0066304c21e803f0c8e192c04285bb0d5a013417d805780ae0cd40848b1488f32b844c28b4e88ef27dc4d7447396962d142638b4887ab337c08443598f3e23ec1ac891485ab225c16a889487270ccc1ea423391321f34444839311290176119808500ba123a237c5910b1613ec1cd445397aa1a1a1d4c5d307510dc61b884788883342c28384df16690fe61fc84968863202c425884f06ca2112202c39b06a10f6e554802f158d0f5657382e916a50f4e0198a9c87a321cc3c4835b10e10ede1db803d13150ede57c83b6877320ec419835510710ede1448ba687532d641748aec86db0a443df43458272161202bc41100ad0c4e14889ba846b08d42e142eb806e0db216fc5a50b390a1e0d38bc484af14f4009407d810201f40418013004909364e185368457220c1b34185869e)) (q (ReplayFast.packedGroup 6 0x50408d4105820a269a08ec1b1035102a633f8015023902660d6815a80ff01fc424403f97e2109423e801508ce13340098023007e003c04c866d03a502660cd84250026103423384cd001e085c01f80a91862340404c419988ca0cd208ec1b3023a126a0c4c5ab17e20fbc1394185951a03ac5bc416f885a188a0abcbf30aa5015601d894e8033005400984930b62061419d8467090a0acc2ba82ad056a062415784d902b2303c00c823702ae05bc02a802083130ad415685750566145c2d884850926061419d846704ca096426c8015002612cc27f830d02ae054c1b780e706fe015442a418588ce124c1bb85b1002a004c154815909b209644cb416f903a2ff444a40a98a9e02a410b85470769055e2008bf30a8e0dc209ecc4b0505048659f8121169904ce09e8280817702ec1328990817726640998175017504ce0ab8199031206aa05dc1330b2e02ec442828682af0c4415c81db061e0812099c5970b0e136415c81db062a0c3c007412d95d62abc1118b808243115c53f802d0852107c17382d704ca2b1417886470ca2187c2f2812108d207dc58181bf00a2252c072828d00860964596810107c2249c2dc412188ae003c61f825904de1844596410581aa06aa07ac045129d02de1a580f5069901ee087824d077e1f7a02ac13506fe128c14883d88023020c07b800b80160e2415a8011002a16ac03d82c7016e0ad400a82c719c6295416481f300aa020c1028c6680f7002c15a80110aea0acc3d980150b5610b424c840707c60bd444582e318e602ac243812d039a09641b9807b04de04845ba8b6b16662ddc1cf81048243289409085a905c104b600582b50aea0acc17a888b002a0b8c6398055002a16ac2168499080e0f8c0418207002a0a244d782f880170ab402a80ab090e020c00a8a550b56002c18b82f7025a04cc21783e3056a338c1814133802a2954101813301ca2fdc11e828911a5002e02a8083062e076c15c81c7002a16ac02a85710ade312c1f1842f02ae1f841a48585001609f413641578106081c0c2412d835e2f2439087250e5a1ccc37d820b044e3422090c88f18fa289202ac571010603dc00a80550242020c2ba81fd04ca075415a888b0022109418783d3071d048600a805c80ab00542d58425038e1124206847d02de12a40ed82b907de048428c857508aa156400a82b3055a072c2228c4303ee0794136812d02ae2594187805505c217cc5074421802a283c1fcca2505220b820e5c449084a096c0e588f3061e0e3a1f1c01507f10b8e23e84f68327244424485a5094a15140c9852d05c5064e2a285a50bb21acc36984c90a6215a20c8c1931a6d01c60c8807084330b9447240798c7601e20a9cb47158a2a9c59f8b2d0d462d3208ec2ad043101b62d081ad07c61a3c33e8d090d8e054c3318635023a0cfc036841311aa040c30241b39936008c07b41ab804603ea05ac0b511ca06ac3fd40b5836602d2205c083192d03b61a58351032a03b217ec41705f903ce079884887fb01cc61989b287f3126423e816e87cf026c66143db96f22b9c54389a916bd0f663f387f9086a1f5a1eac91f0912246a1e9c5ab093211ec23e8828879f00a461a43c985b2014c2de43bd883210445c241e1887e0782070c6e108b9028e0c780a30d7102c64f580b11411026604c80e0876f17d4103436986d22e5a052c0a5065d01c60168d0500e10e96140828508a2269a1c9c41f0b8109163128aef08222bb203dc245138e125403d41b1874a06c20d4c3a5072606a43cb43a9832a04540db4393874a06c43f74391834608e441c437d889a2bb21b6caed1a4e2d621b2cb5d1a4e2bc20bfcb7902fe2d7a122ca550b5612e42948584844f19ec30a8226836306c42c9401980322d5a11ec23d150100666938aea801b003400c824486bb1f743f5435987861e921a7c30506990d1618a800e81b7036c5f24321877a1e7a180c31703d6003a145c3010515018e5db806284af095c19043418d161a5a11ac18f046903d624080f4867b004c00a872e8397072c1a0433b802a098a03dc07b096e16dc2c7433588c21032180c2910f8d09161808244866708e41ef433191421f64454431986160c24103405580aa2b9a172ca430f2908e60d6835c81eb08e44de40ed81da03d419842cb8a620df2157ca4703fd0aa6187858c819f14942a440a9880202a406740df869e07ac06f406386960d340318a0c852f137c2708b34850f03e44fc4251951603ac557413382660f3c57b841315e509160db83508107020c011405596fa2d4c02a8b74807b00f418b40df869a0d2c06f882e848734bc18b41b781b6112a0c9c35101b60cc2099c3cf0842105c5ca40ed88fa27d2070ccdf1756038205cc531082602e200bc329002d01fe40880ad0f11003e03f800f01da081414441119a4e2d4a076c111090e01fc102831900fe04442da82d3030e2ed40db8487040a003c00a8215062e32c451f82f7096203b2088c4d500ff119c03f409f953603ac566407f80fe121c00782890632003c03f84cf05120c2404f800f002a0ac416982b304b2061c1728be50485027e122830908be01fc2678425099a003c00a801302221b3c04f86fd0816064c693847d02f9027e00a801308fe04cc04f4111899e133400a82d3030e2f94128811084ff349c54e4251854a027a122c07f001e) (q (ReplayFast.packedGroup 6 0x10ac291412183ea2b9a08ac025056d043620f821b17ae19241f6866481fb03f45e1819c8217048c5ec40ff866e03fa033c309061e019c1a24005800a03ea083c48907b903fe67e805303bd03c645e802b0dc5016656a853115a100fe02c803e803b016400e40ed80b203b2077c059076d009602c802481c701642f540d580b2038a069c059075d03463c0883d106603bc41c40c386b62f0a060c05902cd02de547814115a5029e08080c0812b337c05380b680cf12c466f82cc808307dc621403184ca0714021853f031e065412c811506ee010c0688c15032a09640188c0303ee0a0400280f103ee03942bc84be8063010c06980f101ae00c410281af018500c601880f101aa090a018c259038a010c29f80d301e2035c06a8195030e0e8c1d281e71815001606b80671896034402080e501aa035c0788031038a010c29f8067020e0414127826f04ce001407f8095151a10f454140ff96f210f45af409581ca02545c28ad116ca2ce4014861100a6272204ac015087a2d9c5a08b691592131c0a0853110110016082809508d603fc0e183e916622ce4599800514f903fe08680ff151e2a1c5418a9114fa0ef42b282d907e503fe0858b7b16be2d145be8acd077a03fa086cb83170a071c5688b6516720ef430882d90be1042e08583bd08262e1a085c00516ce2d0456484c702821a02002c00516962e1c56980ff828214c41e74005898e17bc4c186a10052187c56a80051585025610680ff0129041e02c8267020a03fc0c3818f046a07e469783ff086e099412c8095812a2a3c5468a8715062a4453e8a7b077a11c416c856503860fca04ac09516f22dec5af8b4516662df45948b1d077a11c416c83f302bd02565fc810716e22b445b28b23012a00a40e083c8820f041c2638b4b170e2b4c1918b66820f042c0838b15168202445a1410b970e2b4c5b384130359041e1de85ef0d021a840a085bb159624ec564410583ee300a033c03104ce00c402180d301e2035c03380c3040a0c3c018804301ae03c4069806701860814230812100620714021853f0746034460a83ac80cf0fd42198429181500c600a80670062041c0788afb03fa041406b80f100ce034c072814f02162a1c5bd810d16bd042e03380d701e2034c0a7810501ca042c53f8b4b1682043620e884c821700c40ca823502160a142c0818705a6035c210410b81aa00c4068829f0425041606a80d70062034403380a7042608240698195030e03145738aef15ca04140ed8235053e2b7c05582850b02053c11282d315c6184c19b8619045e0cc2082c0f114de2b6402880e514420c3c5704067806203c4055806715ce2bbc57684c701aa082406b8015020a0894100861310a21f4c43c406780e606f406880d501e200c4083846b014e084c104891101ae00540728067128a2a3c5468a87150a131c16d829f020a29f41008a7110a221e421f880704620ce435086a70d4a187434c866f0d5a139c271835f091616842be4073883a105c5c14067806203c4039810b00ce01440828b0c821703c4072810b020a22cc585410b898e0054082820110e5041608383ff030e081c082407381a600c408383ff01ae019c029830316c9019e07281d0806303c406b80d5030e039414c88dd0362019c4558031020a07ac1ff83e500a6042c015827500e6131c2e485bb12762fe45b9410b8362035401881eb07ca061c08283ff0532019c45580d701a203945778adb098e02441978ae4806303c446e829900ce22ac0d8801501ca00c40df843f00a2042c5778adb1442131c20885ef08e21a34398833d09961a8402286990a7e00a455e825b021a2b742748ae8821703941d0406780b206c407888dd0532035c06a80d1030e063c00a80e500ce00c4028810b060e0f940e5817d005601cc2e485bb02ca2c6c10f8b728217016407888dd0d1a06c406a8187031e019c07283090d7e042a0e5cafb065d06c607888dd01ca06c40e5868d0216014c18483e483970c3c0d8c0f1040d042e510894b08462bba05dc53115a902c6145835d100501664f5805914020c3c05840598176279412e80bb13ca34744fd82b9087e282429884df00b102ee15c80bb0492282205dc387016302ec4b9810b015602c44f782c50586347412e89fb1412040c20f82f10c9a1ac40608d1f125502c64f780b113220d0417440b1816227ba085c9ef02162674058c267016102ee13280bb0682264417489ee81c301440168415087e03820d0c1010235057e29889b282970b740818674825f2acc0758b7a809f1064270802903960bc436b85610ab6191c0278648811300dc16b84e1020206c41768d49018215842ad86470c9a06840af861f0d62184432d8d0b025e32d428f86310c6618bc31381810d5e09e4044846d03b9032e01b81ca811f010c67a404f85d60e5c0d0861f0cb6052c30884e10202070c01b82d701960a742388699009e074c21c839c809f013c04785b88197147c15f812f0202070c01b82d70c6218cc31786270d8e060435781cf12fe032c21c84c308da08b4255421796fa03ac55a420389c230420f9c02f005200dc53541d38bf61b344bf41cb8726086a0e3cb8509c22ce20dbc05307f906c620c850918a60bb20d7c31707ea0c0a0d6c029130506ae2c489708353223c00a836e814302840db832e833704042708c4e82b7) (ReplayFast.packedGroup 6 0x11ac00a8013041e13fc0d48d37090e065c2608cb1023a039c1a38087064200ec0048ab51536024c63e400981d606145418a91150a104c21e8008810f09445b18b2101222dba040c2f3002a020426a8d2b00db01b450a407980f223da040cc5b06860202031c30500ee03e4043800b070e0ddc1c482f505e6004c16a8095125a018c1a8818f04b20ea2031c0f90026018a043c2e312520d2a03bc00b062203da031c25908dd011626a83fb07620ed40c78be50a8d002e188800b02ee002c009830f008a02ac182806309aa121c2168389015201dc1bb8c5b017e02f40ae802f056a157c0438ac5041e04740ac859b012e081c0e6809d16562e2c54a8b8d0382014c014814a813b039c63e836e812f0c3c03184d506ee01dc1fd809680c7002c07a80b900c60ddc04bc3b1060a002c06a8387061e0e2406d8263015d018e0058013061e01141828207040a10cc04e80f9069e0324031809704a902761878387013902e60058387061e0c142c5834b01f202761c4837700f72b345a28b79150e2df405c8b748017002c1c3830f060a27340c1810b07120e041bb809d06c6044c07f804501c606e403d842101b501ee2e28135035601ea07fc113030602741b18bff002a03945628b45141e0ee408c8b4316922d0407f8a7e822706d407dc03101f5042e187830502260ad4103801501ca146c421810a82270c3c1c3820700160054072830501e609145a580d115de2e0c5b38a8f005606da005c387001502761da83b30b1602744fb823e821726bc1ed403b96fe2dd45b68b61151200ec58f40db95ae2e3c5cc8a99173602e45ce40d5942a316c1e840a3923a0d6c48c40818cda340446080a30765002e00a800b0935017e2e480598c1a187c14d8cda807724ec19b823b0cad00be2af802f111200ec01789be80772264017c11309aa04840898081021604cc155825704de00540ae8487196604fc06a8b850a6600bc055817500b2017c01d8b7c80bf081c54881cd04b205040148229167a185c080863f023617742ef861f0c56091c149820b05a21de2017c12101aa044c040810b02660aac12b8cb3027e09bc00a801302ba2f2c10e81d503ae099412c805900be2cf4017886702022a440a0811b0bba187c123820b042e1de206ac10b022604cc09082ab04ae32cc040826f002a004c0ae853101aa2f2c1be81d503ae099412c80591672017c01781010c22219c3108a8d0bc6056a06ac113010214c4090813304de042c0ae817500b2035401d8b7881ab081c54682590052080c59c403b8abe005401d830b129e316c05040d1970e14c45c140818216044c099812105560344103808103fe079412b8015002608541f5813d04f60c6406d80150026081c040815101aa005426a8cb3032e0f2a09ec12b04d90346085811302660ad409081d503ae099412c80d102aa04f40a281f5042a0a0a09ec303089e04f20aac0150026085426a83eb065212720a2c145029f2b345438b7d16f22d7c0a08029082630d20a2c1d5002a004c10a84d507d60eac1948196827f2c8c2988b268267157c1d641218abe0eb4095812104ba044c10a828507060fc2090c1130216099c1038015007602f408982670216081c12e81ff0abe0ad40ae84d5002a10ac24e832901422ccc0908acd05fa2de2094c7c5052221a2089c4670217157c14440d183ca04ca036c46700d901864088835107a0184416883901a220ec0a387b081a30184416883d106a20e400a878100f21ec2036c01902150186030881d00da1e0400a816b107620fc24d813e80db20d441e87b100c2034441d85b510720acc41f848500da0d5c41940d18982044a030c83d028a20b4068882300c220ec4088277054a207c415881d032604a2068c83d051e1ec2030c061028a20b42da80151022119c242820500d60342030c1db028a20b42da883d106a14744088277054a0acc41c8485103e20ac41f85a700c220ca0a2c83d05221ec2089c11302530acc41f4113907620e41ad84890ab2126c5bd40d582e20352084c019041d03b61a3853a814b2d546938ae8812700d404940898a960222049c3d70c12178c3008673028a2a7c1e08bc681130c8421d878106b21e7a03ec015002613fa02ac5e90635013e488804e809b2444044404b9222060201cc9110d350086010865d15c1008601c8035158d007603e80150096015405280130616064400e8155004233041938351030e024c0bc4021814a012c185847d002a013402a849d085e18dc6588021079608ca010c1a9004202861bf80e7032e0a4452d877c803b053c00a804b00fa11f431b80a5002632c40dd847d01020adc185804d01da155c2f6822b1a02044c00e407d809611f400a8637014a004c1b5810906160134094814f1962020415b83670a4e0a8c129801d80fa028400e414f8046012a094c04b061602940b983c701d9042623e863707f5012e0b7847d093a18dc65580a5009503660b488e480970c5c00a800f00d210bc23e814f042a0fec5df81ef03e203642f48c3b04220a84336829f0252012c1da837b12f9012e0bb83850095029623e84b1096613340848bf902de053c24e842f014a2efc18040a5899a12c4185836d06ca029429882ce814b00540cb817e807f11f400a8013092600fc25884ff065602944eb403f8ade15d426c830f007d03b60768d36829f)))) (q (q (ReplayFast.packedGroup 6 0x10bc5c94009802e133400e8035001e00540048099032e042403e842f085600661b683650a622e4a00bc015017e00d400784c10066119c30d8009002e005400e803501ce065c1488018806700d400e80151429007600784b118b6027426c85b10039005e5538b3f0066024a007c0b3061601a4182800f017202d42c08305001e0bfc1848069002a004c5df82071a56127403280171a5e07541f540b9803a037a05ac309179901a600a8013092616c42488305016612c4185800f00d20e9c24280c081670c14625830b001d0266011831681272d045a484f3167d022610e853106f9019e5698a6d14422b1a030cb83151e2c340708b5a80af060c0ec80ee8097020c0fe401b862a0c2401a8067017a012c00d8057001a119c21383ad07f227dc2c884b513862734067401b8096019c05e8035062a006c02bc1b90d1200140d4401b8096019c23380350612109c27e8455016a006c47488e5144a1d3429c89f701261b2c27684ef0d260f7c4cb83bb11ca04ec27580d88037012c05a806708ce00d4184842709fa11542ff891b05c21d7c4fb8093094213b427786bb132e006a025c06708ce00d427e845500ae012c2eb85390d9a190c10c84d3173e1e7a025c06700ae0acc2338035061203e466f80b3084e118422a82b1001a0b0427e85d70a721b2c34980f906f2004c0308383072202e404481310146031c18e804b029205340ab890c80af015c159800d084e015c009806708ce00d418484fd08aa175c07c82df19be02cc16080b90a2204c428e8199080a032429a8325018a1b2c158869300c2030c2e2804b06660534486405780ce119c02b803480cf00d404c801500ce285204cc03507a2109c4e08035061211da044c79b0f3e026428e80890d0502663d2879f06420262061c1a304721962001c5e5000502f6233856c8173241c3cd835b120902ce45288a706b61e42058c40f151902be1fb840308fa0322008c0150022126a055c00b062d005e1ff801680bf110c080827100bd0166080827100b102a65ac8ac716ba2c142238b2e8143104c0af409d88ce019a04bc26504ce2b52008c5730021023607c803480732f2c553402f815a1e8424487a480370f5444c400d801a1fec00d87e9005e33a442a402f803200e40da802f00361fa45e187fa80731df43fe801b0fd2030c3fd401b8f9a1fec006880100321ff400d877d02f60ac4030401b81ba023401c8061001a200400c87fd0f9a006c3eb408d837200ba01cc1b9001a200400c87fd0f9a1fec01781a707861224083857b182d00be3fd80190816033200dc6db0035001600280f680370a9c3f3400d80321ff415987e90ff60034061877c801b1ffc15a80610ff60acc3f480190ffa32243208693003621545e187f9077603342a682b30fd200643fe82b500c2322431e867d0ffe145c380813919aa00344fb83270fee0bdc093839506c200241c74019803200543be87fb05660ac415287cd1002018431687e6803300e404b82890ff61fa400a802f003216c426880a1178500be01c87fb0fd221540178ce880731fa43fd85af012e00543be8b9f0c821a4c4ed87f509622fa43fd87e9173e16bc31e86c7007213f43ff8ceb0fed00e63fd87e9011a0eec5cf86410d2600543be85af13b633a44008081126618f4363867d0c720aec3ff87f7067e14742ae80ed007210e4095851d071e0d8456283950732000c09b893f0bb9025e23387bc80af015c2eb829105ca0dfa049c39b13ed0206004803480f70ad4017849a807f11f424e84990ae200fa036c10f01620d5422d4063887a131c2724035806a2b341bd806c806b00d4543806302822d12031c06315ce01b41bb811080c7024c2f08035150e00a40318261023e04045994063806a2a1c0148b7d022e025c03d86510ba202040318b78812f2df401a8305061e2d145bc8531029d024e04b864d0c0e00d45438ae7013a22f4049409d81d22d4a04bc64d0b9a00d4543802904ce2df403d830516be05845a2407b84362d4a036c035150e2dd40368b7d07160e1c5668b530052040c5a281410166047c566406d813a01b4573807b07120f5c566407b865a01b627e803500f602045bc806d012d01ee1878035071213f403d409d89fa00d404e8389061e01ea04ec6090c9e00d45438b53005a086a04bc2651599018e1848063150d024e1878b78806b0c445a98093159a0c545bc80370069024e1888b5301262df4135831281270c545bc8097008a2c2c5a282490125025e188832c8127097c599408196a62a1c016803596a602045668d2715ce2d140438b7d04c22ccc0808409150e008c02280351615021e298810c81032d4c20a82ef1a4e193457386b104be09ac5998b7d09c217f45a2406d96fa0c545a98b7502062a1c25d8b4480c7255c5af4035966604041388035150e00a40a0805100b2172403a4035966609c4080806d15ce00d44ca8b7d070e09c45a989a500c61802036c1fb16f22ccc036824916f901b622a81db04ce07fa031c60d0ede0c2c5af40458106219a01ec317007a34ba020c429008100ee1118ae48013018c1c08377060a0c3c17a82f300122f9462d84b1031e00ec0c884d48077330400a80130906136c0ab8cab0245002618283770702018c187804500c60c3c26a830500160e1c1bb83890702018c188830f01020bcc00a806d093a) (ReplayFast.packedGroup 6 0x4a00fc05714d9004e0a0802d15aa2b0c0458ace800f000c12c82670016004c00c800716ba2cbc54084190052007c5ab85670335007e0258002800f000c12c800b0026001c00c401384ce00645368ac715aa2b0c01684e1003e012c5674007883631040038101028629f2001c003061e000c00d8023002605b40158259004d00ae020801900560964026402b80820c2435f8141005501360a08aa9165e2c1402c80510b92177403780ad0341000e011801304ce000a013c0571501008e00984570045004e013806b08ae004a013c25900320154568826700f2009c0268ad480ab29b40208abf00a229b404f830f00cd004e02a801304ca058a009c30b012a004a02ac01914da2a341358259004e2a44298804c8007009c001825900ad000e08b8055004e006404081f300062ac40438ab480070bb43288003015a01c202bca7d034a2a42013c019077a02040f68a8116b22aa45ae802704b214c45978d0b0d8609942f18ac702820af202ac1410102008c540825914fa06941338a90804702040b6801904ce008c0fa803504b202a402781a500a7021c59c404f970a0194587404d88320134361864f05da0bbc0168a66809b1064685818b0882159c1ba8b368093020413f8aa8808f121c1328269098a07b4096837b04ca096c0c68297003d00965368045004a2b1201dcadd04462a92019c03b155500be00082ad0a2e0ad4008800d005e0154009402f925a099412c867102c62f7c0198141034a216c1888684802f005c0174005802e0012021c01701f9010600b8040807f005c079403d802e067201cc01700ee0f52015c41b0285004e00b8012803300ac5778019151e0c440424019803200ae1328038803300ac5a5801901a22bbc01f80848057006401e8aef00e600ac5c1804316ce04bc0db404395de0c14042403f871a00e201ec061007100661878455061200645b3403980722b4c01e8a8f16960504014804316b600fc32885d100ea001c25d8267170d010e021830f1705010e569803d151e0504014830516ce255c2e886a901420e1c5c3403995a600f45478b4b02822bbc0218b83078a03c45b38305007a00e45474043807a2a3c569814100362e1c5ee805306122d9a01ec31100460bec5ad8ad3062a2e0c0218b8703ea2d2c586830b16ce00f4307864f007d00f601e82611675010e17886510c92182c2df802307ae2bbc0fa8b4b05962c3201fcb5b15a600dc1788b8700362e0c33c82ee80731824327852b16b500760ae801080332e0c0298b5b00d6006c5c3841f0286252c5a580b700c204ba00bc01d006a005c02b401580be00740d4400988320132002c0a300290006004800f056a004452a80390002006418c803500be010c0278005012a28cc02d8089059d00e600082a900310006040803504ca003c15a8011001e099c0048575071e15bc2b8842f007e12e4021804f001a2ecc66a81871a760b4c0a982910001006600785730032002402e40198032319c43a803900120964023804917a6054c03d8068803321d4040801880f302ec562401d813a007203bc2b50021001600280ae8003000410c406d800219a2017c001005d01a6000807e80c3000445f405f80020b5202dc00506a5015e0008a14809f000407c404b800205da021c0010bad005600087a4802700040464011800202fa002c0130003001402180010022013c041801501ca03dc4ef82070096078c02b80d707ce06244f988dd0036002c1b4868d1a4e252c18c805315c5015e0348005806a020c0dc816b001e27340c1800501a606a2021c001009e020c02181b900ad010e1d68011810200440278043172607dc59f808316062d2c03e8a7e8087020c021804f802a21cc02781b9001a21c44368861028e21d2027c0350106005464b89ae80870004103403d84e2016c0f0403196b209245824025957e2b441248ac28003020c07b800104ce15641328259004a2b145968b4d09c2032c0058b3e804b0044012808301ee099c000816b04ca09640278043056a039401880490e5231d401e805f00c100c60088025010603dc133800102d6099412c8139009e010c15a8205048200c2027c08301ee0414187804f0122017c5698b3b016e0e5c5ad405f8122020c20c805f158e2afc04c8a6c80bf020c072806d15022c1402f8b2e80db024420c80830166026405a4031806a005469789f700d90096000808301ee273415a804304b204e4140810518ea09cc62580830155000604180f7002201e403b82670062020c4e68115052a009413282590126060c07281c50172075c00080b1019e023c2aa400195a62a3c59d8b87016e040412585cf000102c601a8083002a0ef42bc845b01622e8c263848915a22e142a180291a2d02e600a88730f6e21d406884890251024e0418105061e0244049841f0166026453680b5834a29f2059cabf034a2c0204cc0e51241024e04180e5165e2a045828ac70202092c2e784428123020c5c38a91161e2d7403ec0e5033d01de03b82590022099c132804f958a2d2c0418b4d165a29fc0278b3e80f3004404181b901f606ca034c421006901962638bf480672cec55282211625007600484d4802f002464c400f8936002600b8035003a002403d800f168200540cb855f01ce0ad4260849d1a5611f458a8b43066e0034048807911f5005e004807b0102)) (q (ReplayFast.packedGroup 3 0x7b40c68c130031000e0008007098a062c0008007098a000c29883150ba5001e000826903d202040f6818d0032106c496838306f204b46098d270c8e2a7440b8ae90ca619cc0538103063e00ec69880328007000400181e9070a02040238018800700040e48019001a0504677400184ca099c0408003158a2d3459f800104b22cb400e82ea8003000c0408b3f154e099c0018b4d158a27a412c8b2d0002006411080088007000400c800304ce002c0038457006a01ac12c80450026008c012801f006e014a011c097006e013a00fc1a50049004e5ae8031165d001e001800b000e0494003800304ce096400c801f0096) (q (ReplayFast.packedGroup 2 0xc01c8043000a1454148800c8003006c000800300160e2c01080090002000c00c8207061600d400388ab0d1a018c1f24009803200bc01f4007813601b4103400380020f34004864d0d62000c00080090ca2179400c8007098a02040f6818d005e159c096838506ea07a40528049002e2f1a004c0010102) (ReplayFast.packedGroup 0 0x6a0054017800f0006012c000800300220ac40178019007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18914 : (runProg 6 (evenMask 217) (s18914,get4 s18914 0) p18914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h20 h24 h38 h86 h88 h90 h92 h94 h100 h102 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1019 u88 88),(R (R Z6390 u24 24) u88 88),(R Z1019 u88 88),(R Z1019 u88 88)⟩,(R u113 Z2531 113),Z3488⟩,⟨⟨(R u100 Z183 100),(R (R Z5309 u20 20) u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1388 u92 92),(R (R Z6796 u24 24) u88 88),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u113 Z2739 113),Z3733⟩,⟨⟨(R u1 Z414 1),(R (R Z5795 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u100 Z1798 100),(R (R Z7307 u24 24) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2976,(R (R (R Z4086 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z741 15),(R Z6144 u104 104),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z7562 u24 24) u88 88),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u127 Z3249 127),(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5116,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1086,(R Z6480 u92 92),Z1086,Z1086⟩,(R u49 Z2550 49),Z3560⟩,⟨⟨(R u65 Z233 65),Z5456,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1481 94),(R Z6920 u92 92),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2806,Z3793⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5824 u107 107) u112 112),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1894 u38 38),(R (R Z7407 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3030 63),(R (R Z4190 u20 20) u86 86)⟩,⟨⟨(R u15 Z759 15),Z6198,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2301,(R u63 Z3267 63),(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5166 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1180 u88 88),Z6586,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2610 49),Z3618⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5620 u38 38) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7068 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2859,Z3847⟩,⟨⟨Z579,Z5964,Z579,Z579⟩,⟨Z1990,(R (R (R Z7503 u24 24) u88 88) u92 92),Z1990,Z1990⟩,(R u63 Z3125 63),Z4426⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6248 u92 92),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2358,Z3324,(R (R (R Z4933 u20 20) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5259 u20 20) u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1323 90),Z6700,(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u100 Z2683 100),Z3665⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7205 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2921 49),Z3885⟩,⟨⟨Z678,(R (R Z6046 u24 24) u88 88),Z678,Z678⟩,⟨Z2083,(R (R Z7533 u24 24) u88 88),Z2083,Z2083⟩,Z3188,(R (R (R Z4616 u38 38) u102 102) u124 124)⟩,⟨⟨(R Z941 u20 20),Z6344,(R Z941 u20 20),(R Z941 u20 20)⟩,Z2478,Z3417,(R (R Z4987 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5054 u76 76) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z6398 u24 24) u88 88),Z1023,Z1023⟩,(R u113 Z2537 113),Z3495⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1393,(R (R Z6800 u24 24) u88 88),Z1393,Z1393⟩,Z2768,Z3756⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z7312 u24 24) u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R (R Z2990 u26 26) u42 42),(R Z4128 u86 86)⟩,⟨⟨(R u79 Z745 79),Z6168,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z7645 u92 92) u104 104),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u127 Z3253 127),(R (R (R Z4775 u20 20) u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5125 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1102 u24 24) u30 30),Z6540,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,(R u113 Z2571 113),Z3578⟩,⟨⟨Z244,(R Z5486 u124 124),Z244,Z244⟩,⟨(R u94 Z1530 94),(R (R Z6949 u24 24) u88 88),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u63 Z2826 63),Z3800⟩,⟨⟨(R u90 Z502 90),(R (R Z5857 u107 107) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1913,(R Z7416 u104 104),Z1913,Z1913⟩,(R (R Z3068 u107 107) u124 124),(R Z4212 u20 20)⟩,⟨⟨(R u15 Z763 15),Z6210,(R u15 Z763 15),(R u15 Z763 15)⟩,Z2318,(R u63 Z3271 63),(R (R Z4904 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5199 u20 20) u38 38) u86 86) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1259 u26 26),(R Z6604 u104 104),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2624 113),Z3633⟩,⟨⟨(R u15 Z309 15),(R Z5630 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7086 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2881 u24 24),Z3861⟩,⟨⟨Z618,(R (R Z5976 u24 24) u88 88),Z618,Z618⟩,⟨Z2015,(R (R (R Z7509 u24 24) u88 88) u92 92),Z2015,Z2015⟩,(R u127 Z3151 127),Z4496⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6268 u104 104),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u106 Z2393 106),Z3351,(R (R Z4940 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5267 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z6719 u92 92),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,(R Z2695 u124 124),Z3686⟩,⟨⟨Z364,(R (R (R Z5723 u38 38) u102 102) u124 124),Z364,Z364⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z7209 u24 24) u88 88),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u49 Z2932 49),Z3980⟩,⟨⟨(R Z692 u30 30),Z6080,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z2104 u42 42),(R (R Z7538 u24 24) u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R Z3199 u30 30),(R Z4676 u107 107)⟩,⟨⟨Z960,(R (R (R Z6353 u24 24) u88 88) u92 92),Z960,Z960⟩,(R u49 Z2513 49),Z3433,(R (R (R Z5003 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5064 u20 20) u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1063,Z6420,Z1063,Z1063⟩,(R u49 Z2542 49),Z3517⟩,⟨⟨(R u1 Z211 1),(R (R (R (R Z5384 u38 38) u86 86) u102 102) u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1413,(R (R Z6805 u24 24) u88 88),Z1413,Z1413⟩,Z2781,Z3761⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z7336 u92 92) u104 104),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u106 (R u90 Z3001 90) 106),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u79 Z749 79),(R (R Z6178 u24 24) u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2203,(R (R Z7670 u92 92) u104 104),Z2203,Z2203⟩,(R u127 Z3257 127),(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5146 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1153 u24 24),Z6558,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2576 113),Z3593⟩,⟨⟨(R Z270 u38 38),(R (R Z5599 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z6956 u24 24) u88 88),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u127 Z2840 127),Z3823⟩,⟨⟨(R u15 Z519 15),Z5882,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1922 u102 102),(R (R Z7492 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3086,(R Z4243 u20 20)⟩,⟨⟨(R u15 Z767 15),Z6222,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2342,(R u127 Z3292 127),(R (R (R Z4912 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5219 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1265 90),(R Z6630 u104 104),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2635 113),Z3641⟩,⟨⟨(R u79 Z328 79),Z5651,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z7092 u24 24) u88 88),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R Z2906 u104 104),Z3868⟩,⟨⟨(R u79 Z645 79),Z5996,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z2028 u104 104),(R (R Z7523 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3163 127),(R Z4538 u112 112)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6288,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u63 (R u15 Z2417 15) 63),Z3359,(R (R Z4949 u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R (R Z5281 u20 20) u38 38) u102 102) u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1343,(R (R Z6765 u24 24) u88 88),Z1343,Z1343⟩,(R u49 Z2707 49),Z3696⟩,⟨⟨Z380,(R Z5749 u112 112),Z380,Z380⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7214 u24 24) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2952 113),(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u94 Z711 94),Z6108,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u106 Z2115 106),(R (R Z7543 u24 24) u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u94 Z3218 94),(R Z4710 u112 112)⟩,⟨⟨Z967,(R (R Z6364 u24 24) u88 88),Z967,Z967⟩,(R u49 Z2520 49),Z3451,(R Z5009 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5071 u20 20) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u86 86),(R Z6456 u92 92),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u49 Z2546 49),Z3536⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z5388 u38 38) u86 86) u102 102) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1465,(R Z6865 u104 104),Z1465,Z1465⟩,(R (R Z2802 u86 86) u102 102),Z3765⟩,⟨⟨Z470,(R (R (R Z5813 u38 38) u102 102) u112 112),Z470,Z470⟩,⟨Z1871,(R (R Z7402 u24 24) u88 88),Z1871,Z1871⟩,Z3018,(R Z4176 u112 112)⟩,⟨⟨(R u79 Z754 79),(R Z6186 u92 92),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2212 u44 44),(R Z7819 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3263 127),(R (R Z4868 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1171,Z6572,Z1171,Z1171⟩,(R u49 Z2595 49),Z3614⟩,⟨⟨(R Z294 u86 86),Z5605,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1553,(R (R Z6975 u92 92) u104 104),Z1553,Z1553⟩,(R u127 Z2849 127),Z3831⟩,⟨⟨(R u15 Z531 15),Z5930,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1980,(R (R Z7498 u24 24) u88 88),Z1980,Z1980⟩,(R Z3095 u44 44),(R (R (R Z4280 u38 38) u86 86) u102 102)⟩,⟨⟨(R u79 Z792 79),Z6236,(R u79 Z792 79),(R u79 Z792 79)⟩,Z2347,Z3317,(R (R Z4924 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5243 u20 20) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z6652 u104 104),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R Z2668 u36 36),Z3647⟩,⟨⟨(R u79 Z340 79),(R Z5698 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7174 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2910 u88 88) u104 104),Z3880⟩,⟨⟨(R u79 Z659 79),Z6028,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2040,(R (R Z7528 u24 24) u88 88),Z2040,Z2040⟩,Z3177,(R (R Z4604 u38 38) u102 102)⟩,⟨⟨(R Z913 u86 86),(R Z6304 u92 92),(R Z913 u86 86),(R Z913 u86 86)⟩,(R u127 (R u79 Z2447 79) 127),Z3397,(R Z4958 u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z5289 u20 20),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1366,Z6771,Z1366,Z1366⟩,(R u113 Z2727 113),Z3716⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5791 u38 38) u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1783,Z7290,Z1783,Z1783⟩,(R u113 Z2958 113),(R Z4052 u76 76)⟩,⟨⟨Z719,(R Z6124 u92 92),Z719,Z719⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u63 Z3233 63),(R Z4736 u76 76)⟩,⟨⟨Z1006,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1006,Z1006⟩,(R u113 Z2527 113),Z3460,(R (R (R Z5024 u38 38) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5034 u76 76) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1020 u92 92),(R (R Z6392 u24 24) u88 88),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u113 Z2534 113),Z3489⟩,⟨⟨(R u100 Z186 100),(R Z5341 u86 86),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1389 u92 92),(R (R Z6797 u24 24) u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u113 Z2743 113),Z3737⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5802 u38 38) u102 102) u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1817 u107 107),(R (R (R Z7308 u24 24) u88 88) u92 92),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2986 u42 42),(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨(R u79 Z742 79),Z6148,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z7564 u24 24) u88 88),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u127 Z3250 127),(R Z4764 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5118 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z6492 u92 92),Z1095,Z1095⟩,(R u49 Z2551 49),Z3561⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5475 u38 38) u102 102) u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1499,(R (R Z6932 u24 24) u88 88),Z1499,Z1499⟩,(R u63 Z2814 63),Z3794⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5828 u112 112),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1896 u38 38),(R (R Z7408 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3037 63),(R Z4202 u20 20)⟩,⟨⟨(R u15 Z760 15),Z6200,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2302,(R u63 Z3268 63),(R (R (R Z4874 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5195 u20 20) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,Z6588,Z1181,Z1181⟩,(R u113 Z2621 113),Z3619⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R Z5621 u38 38) u102 102) u112 112),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7082 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2860,Z3848⟩,⟨⟨(R Z588 u44 44),Z5968,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1993,(R (R (R Z7504 u24 24) u88 88) u92 92),Z1993,Z1993⟩,(R u63 Z3127 63),(R Z4454 u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6256,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2364,Z3325,(R (R (R Z4935 u20 20) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5260 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1324 90),Z6706,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u100 Z2685 100),Z3666⟩,⟨⟨Z349,(R (R Z5720 u38 38) u102 102),Z349,Z349⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7206 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2927 49),Z3886⟩,⟨⟨Z684,(R (R Z6048 u24 24) u88 88),Z684,Z684⟩,⟨Z2095,(R (R Z7535 u24 24) u88 88),Z2095,Z2095⟩,Z3189,(R (R Z4620 u38 38) u102 102)⟩,⟨⟨Z948,Z6348,Z948,Z948⟩,(R Z2479 u44 44),Z3418,(R Z4988 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5057 u20 20) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R (R Z6400 u24 24) u88 88),Z1025,Z1025⟩,(R u113 Z2538 113),Z3496⟩,⟨⟨(R u1 Z200 1),(R (R Z5371 u86 86) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1400,(R (R Z6802 u24 24) u88 88),Z1400,Z1400⟩,(R Z2774 u38 38),Z3758⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5806 u38 38) u102 102) u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R (R Z2991 u26 26) u42 42),Z4132⟩,⟨⟨(R u79 Z746 79),Z6172,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z7653 u92 92) u104 104),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3254 127),(R (R Z4782 u20 20) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5129 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R Z6544 u104 104),Z1129,Z1129⟩,(R u113 Z2572 113),Z3582⟩,⟨⟨Z247,(R Z5503 u112 112),Z247,Z247⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z6951 u24 24) u88 88),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,Z2829,Z3810⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z5863 u112 112),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R Z1918 u102 102),(R (R Z7427 u92 92) u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3073,(R (R (R Z4220 u20 20) u38 38) u102 102)⟩,⟨⟨(R u15 Z764 15),Z6212,(R u15 Z764 15),(R u15 Z764 15)⟩,Z2319,(R u63 Z3272 63),(R (R Z4905 u76 76) u86 86)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5204 u20 20) u86 86) u112 112),Z87,Z87⟩,⟨(R Z1260 u26 26),Z6608,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2632 113),Z3635⟩,⟨⟨(R u15 Z315 15),(R Z5647 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1606,(R (R Z7087 u24 24) u88 88),Z1606,Z1606⟩,(R Z2883 u24 24),Z3863⟩,⟨⟨(R u15 Z621 15),(R Z5982 u92 92),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2024 u104 104),(R (R (R Z7510 u24 24) u88 88) u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3152 127),(R Z4498 u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6272,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R (R Z2398 u102 102) u112 112),Z3352,(R (R Z4941 u76 76) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5277 u20 20) u38 38) u102 102),Z141,Z141⟩,⟨(R u90 Z1334 90),Z6721,(R u90 Z1334 90),(R u90 Z1334 90)⟩,Z2700,Z3690⟩,⟨⟨Z366,(R (R Z5724 u38 38) u102 102),Z366,Z366⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z7211 u24 24) u88 88),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u113 Z2943 113),(R Z3986 u86 86)⟩,⟨⟨(R Z694 u30 30),Z6100,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z2105 u42 42),(R (R (R Z7539 u24 24) u88 88) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R Z3200 u30 30),(R Z4696 u112 112)⟩,⟨⟨Z964,(R (R (R Z6354 u24 24) u88 88) u92 92),Z964,Z964⟩,(R u49 Z2514 49),Z3434,(R Z5004 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5065 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),(R Z6424 u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u49 Z2543 49),Z3527⟩,⟨⟨(R u1 Z212 1),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z6819 u92 92),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,Z2790,Z3762⟩,⟨⟨(R u65 Z452 65),(R (R Z5810 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u100 Z1860 100),(R (R Z7398 u24 24) u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u106 Z3008 106),Z4160⟩,⟨⟨(R u79 Z750 79),(R (R Z6180 u24 24) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2204,Z7766,Z2204,Z2204⟩,(R u127 Z3258 127),(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5157 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1154 u24 24),Z6564,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2577 113),Z3595⟩,⟨⟨(R Z272 u38 38),Z5600,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z6957 u24 24) u88 88),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u127 Z2841 127),Z3826⟩,⟨⟨(R u15 Z524 15),Z5890,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1923,(R (R (R Z7494 u24 24) u88 88) u104 104),Z1923,Z1923⟩,Z3089,(R (R Z4246 u20 20) u124 124)⟩,⟨⟨(R u15 Z768 15),Z6226,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2343,(R u127 Z3294 127),(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5221 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1267 90),(R Z6632 u104 104),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2636 113),Z3642⟩,⟨⟨(R u79 Z331 79),(R (R Z5654 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z7093 u24 24) u88 88),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R Z2907 u88 88),Z3873⟩,⟨⟨(R u79 Z646 79),(R Z6004 u104 104),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2029,(R (R (R Z7524 u24 24) u88 88) u104 104),Z2029,Z2029⟩,(R u127 Z3164 127),(R Z4546 u124 124)⟩,⟨⟨(R Z889 u26 26),Z6292,(R Z889 u26 26),(R Z889 u26 26)⟩,(R u63 (R u15 Z2420 15) 63),Z3380,(R (R (R Z4950 u76 76) u86 86) u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z5282 u20 20) u38 38) u102 102),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1355,(R Z6767 u92 92),Z1355,Z1355⟩,(R u49 Z2712 49),Z3697⟩,⟨⟨Z390,(R Z5750 u124 124),Z390,Z390⟩,⟨(R u106 (R u100 Z1752 100) 106),Z7254,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,(R u113 Z2953 113),Z4018⟩,⟨⟨(R u94 Z713 94),(R (R Z6114 u24 24) u88 88),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z2135 u107 107),(R (R Z7544 u24 24) u88 88),(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u94 Z3221 94),(R Z4720 u112 112)⟩,⟨⟨Z969,(R (R Z6366 u24 24) u88 88),Z969,Z969⟩,(R u49 Z2524 49),Z3452,(R Z5011 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5077 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,(R Z6460 u92 92),Z1075,Z1075⟩,(R u49 Z2547 49),Z3538⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1470 u30 30),(R (R Z6887 u24 24) u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2803 u86 86) u102 102),Z3767⟩,⟨⟨(R Z480 u26 26),(R (R (R Z5814 u38 38) u102 102) u124 124),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1885,(R (R Z7403 u24 24) u88 88),Z1885,Z1885⟩,(R u63 Z3019 63),Z4180⟩,⟨⟨(R u79 Z755 79),(R Z6188 u92 92),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2214 u44 44),(R Z7827 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3264,(R (R (R Z4870 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5162 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1176 u88 88),(R Z6576 u104 104),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2596 49),Z3615⟩,⟨⟨(R Z295 u102 102),Z5607,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6979 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2850 127),Z3832⟩,⟨⟨(R u79 Z550 79),Z5958,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1983,(R (R Z7499 u24 24) u88 88),Z1983,Z1983⟩,(R Z3096 u44 44),Z4324⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z6238 u24 24) u88 88),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,Z2348,Z3318,(R (R Z4926 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5245 u20 20) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6660,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R (R Z2670 u20 20) u36 36),Z3651⟩,⟨⟨(R u79 Z341 79),(R Z5700 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7188 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2911 u88 88) u104 104),Z3881⟩,⟨⟨(R u79 Z660 79),Z6032,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2050,(R (R Z7529 u24 24) u88 88),Z2050,Z2050⟩,Z3182,(R (R (R Z4608 u38 38) u102 102) u112 112)⟩,⟨⟨Z917,Z6312,Z917,Z917⟩,(R Z2475 u44 44),Z3399,(R (R (R Z4982 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5290 u20 20) u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1381,(R (R Z6779 u24 24) u88 88),Z1381,Z1381⟩,(R u113 Z2731 113),Z3718⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z5792 u38 38) u102 102) u112 112),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1788 u36 36),Z7291,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2961,(R (R Z4054 u20 20) u76 76)⟩,⟨⟨(R u15 Z732 15),Z6132,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u63 Z3238 63),(R Z4740 u76 76)⟩,⟨⟨Z1012,(R (R Z6378 u24 24) u88 88),Z1012,Z1012⟩,(R u113 Z2528 113),Z3463,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5051 u76 76) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z6394 u24 24) u88 88),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R u113 Z2535 113),Z3491⟩,⟨⟨(R Z188 u76 76),(R (R Z5350 u86 86) u124 124),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1390 u92 92),(R (R Z6798 u24 24) u88 88),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2745 113),Z3739⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z7310 u24 24) u88 88),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R (R Z2988 u26 26) u42 42),(R Z4104 u76 76)⟩,⟨⟨(R u79 Z743 79),Z6156,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z7565 u24 24) u88 88),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u127 Z3251 127),(R Z4771 u20 20)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5123 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z6536,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,(R u113 Z2568 113),Z3572⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z6946 u24 24) u88 88),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R u63 Z2815 63),Z3795⟩,⟨⟨(R u90 Z491 90),(R Z5832 u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1911,(R (R Z7409 u24 24) u88 88),Z1911,Z1911⟩,(R u127 Z3057 127),(R Z4206 u20 20)⟩,⟨⟨(R u15 Z761 15),Z6202,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2303,(R u63 Z3269 63),(R (R Z4875 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5196 u20 20) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,Z6596,Z1235,Z1235⟩,(R u113 Z2622 113),Z3620⟩,⟨⟨Z300,(R (R Z5622 u38 38) u102 102),Z300,Z300⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2865,Z3854⟩,⟨⟨(R Z589 u44 44),(R (R Z5973 u24 24) u88 88),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z2001,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z2001,Z2001⟩,(R u63 Z3128 63),(R (R Z4478 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6260,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u106 Z2380 106),Z3326,(R (R Z4936 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5264 u20 20) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6712,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,(R u100 Z2689 100),Z3668⟩,⟨⟨Z353,(R (R (R Z5721 u38 38) u102 102) u112 112),Z353,Z353⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7207 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2929 49),Z3894⟩,⟨⟨Z686,Z6052,Z686,Z686⟩,⟨Z2096,(R (R Z7536 u24 24) u88 88),Z2096,Z2096⟩,Z3191,(R Z4634 u112 112)⟩,⟨⟨Z951,(R (R Z6350 u24 24) u88 88),Z951,Z951⟩,(R u49 Z2509 49),Z3420,(R (R Z4989 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5058 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,Z6412,Z1046,Z1046⟩,(R u113 Z2540 113),Z3498⟩,⟨⟨(R u1 Z201 1),(R Z5372 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1401,(R (R Z6803 u24 24) u88 88),Z1401,Z1401⟩,(R Z2776 u38 38),Z3759⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u100 Z1854 100),(R (R Z7318 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u106 Z2997 106),Z4144⟩,⟨⟨(R u79 Z747 79),Z6176,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z2182 106),(R (R Z7667 u92 92) u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3255 127),(R Z4783 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5139 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z6548,Z1148,Z1148⟩,(R u113 Z2573 113),Z3589⟩,⟨⟨Z261,Z5587,Z261,Z261⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u127 Z2834 127),Z3813⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R (R Z5869 u112 112) u124 124),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R Z1919 u102 102),(R (R (R Z7489 u24 24) u88 88) u92 92),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3080,(R (R Z4230 u20 20) u107 107)⟩,⟨⟨(R u15 Z765 15),Z6218,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2321,(R u63 Z3273 63),(R Z4908 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5206 u20 20) u86 86) u124 124),Z88,Z88⟩,⟨(R u90 Z1262 90),Z6624,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2633 113),Z3637⟩,⟨⟨(R u15 Z318 15),(R (R Z5648 u112 112) u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z7088 u24 24) u88 88) u104 104),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,Z2886,Z3864⟩,⟨⟨(R u15 Z622 15),Z5992,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2025 u104 104),(R (R (R Z7511 u24 24) u88 88) u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3153 127),(R (R Z4518 u38 38) u102 102)⟩,⟨⟨Z864,Z6280,Z864,Z864⟩,Z2401,Z3355,(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102)⟩⟩,⟨⟨⟨Z152,(R (R (R (R Z5279 u20 20) u38 38) u102 102) u107 107),Z152,Z152⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z6734 u24 24) u88 88),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,(R u49 Z2701 49),Z3691⟩,⟨⟨(R Z377 u24 24),(R Z5730 u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7212 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2946 113),Z4006⟩,⟨⟨(R Z695 u30 30),Z6102,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z2107 u42 42),(R (R Z7540 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R Z3201 u30 30),(R Z4704 u124 124)⟩,⟨⟨Z965,(R (R (R Z6356 u24 24) u88 88) u92 92),Z965,Z965⟩,(R u49 Z2515 49),Z3437,(R Z5007 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5069 u20 20) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1071 u86 86),Z6444,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u49 Z2544 49),Z3528⟩,⟨⟨(R u1 Z213 1),(R (R (R (R Z5386 u38 38) u86 86) u102 102) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1447,(R (R Z6822 u92 92) u104 104),Z1447,Z1447⟩,(R Z2800 u102 102),Z3763⟩,⟨⟨Z455,(R (R (R Z5811 u38 38) u102 102) u112 112),Z455,Z455⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u90 Z3009 90),(R Z4168 u107 107)⟩,⟨⟨(R u79 Z751 79),Z6182,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2210 u44 44),Z7767,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3260 127),(R (R Z4850 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5159 u38 38) u102 102) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,Z6566,Z1167,Z1167⟩,Z2593,Z3596⟩,⟨⟨Z275,Z5603,Z275,Z275⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z6958 u24 24) u88 88),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,(R u127 Z2846 127),Z3829⟩,⟨⟨(R u15 Z525 15),Z5914,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1977,(R (R Z7495 u24 24) u88 88),Z1977,Z1977⟩,(R Z3092 u44 44),(R (R Z4248 u20 20) u124 124)⟩,⟨⟨(R u79 Z786 79),Z6230,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2344,(R u127 Z3299 127),(R (R Z4919 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5236 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1277,(R Z6638 u104 104),Z1277,Z1277⟩,Z2647,Z3644⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5674 u38 38) u102 102) u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1659,(R (R Z7094 u24 24) u88 88),Z1659,Z1659⟩,(R (R Z2908 u88 88) u104 104),Z3874⟩,⟨⟨(R u79 Z648 79),Z6008,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2038,(R (R Z7525 u24 24) u88 88),Z2038,Z2038⟩,(R u127 Z3165 127),(R (R Z4592 u38 38) u102 102)⟩,⟨⟨(R u90 Z904 90),(R (R Z6294 u24 24) u88 88),(R u90 Z904 90),(R u90 Z904 90)⟩,(R u63 (R u15 Z2421 15) 63),Z3392,(R (R Z4951 u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R (R Z5283 u20 20) u38 38) u102 102) u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1356,Z6769,Z1356,Z1356⟩,(R u49 Z2717 49),Z3703⟩,⟨⟨(R Z401 u104 104),(R Z5752 u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z7255,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,(R u113 Z2955 113),(R Z4034 u112 112)⟩,⟨⟨(R u94 Z714 94),(R (R Z6116 u24 24) u88 88),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u94 Z3223 94),(R Z4733 u76 76)⟩,⟨⟨Z999,(R (R Z6368 u24 24) u88 88),Z999,Z999⟩,(R u113 Z2525 113),Z3456,(R (R (R Z5021 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z6464 u92 92),Z1082,Z1082⟩,(R u49 Z2548 49),Z3543⟩,⟨⟨(R u65 Z227 65),(R (R Z5412 u86 86) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1471 u30 30),(R (R Z6903 u24 24) u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2804 u86 86) u102 102),Z3773⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z5815 u38 38) u102 102),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1886,(R (R (R Z7404 u24 24) u88 88) u104 104),Z1886,Z1886⟩,(R u63 Z3024 63),(R Z4184 u124 124)⟩,⟨⟨(R u79 Z757 79),Z6194,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2295,(R Z7829 u104 104),Z2295,Z2295⟩,(R u63 Z3265 63),(R (R Z4871 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1177 u88 88),Z6578,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2597 49),Z3616⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5617 u38 38) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7039 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2852 127),Z3842⟩,⟨⟨(R u79 Z555 79),Z5960,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1984,(R (R Z7500 u24 24) u88 88),Z1984,Z1984⟩,(R Z3097 u44 44),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6240 u24 24) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2351,Z3319,(R (R (R (R Z4928 u20 20) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5250 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6668,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,(R (R Z2671 u20 20) u36 36),Z3661⟩,⟨⟨(R u79 Z343 79),(R Z5702 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7202 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2917 49),Z3882⟩,⟨⟨Z671,Z6034,Z671,Z671⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7530 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3183,(R (R Z4612 u38 38) u102 102)⟩,⟨⟨Z937,Z6328,Z937,Z937⟩,(R Z2476 u44 44),Z3412,(R Z4983 u76 76)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z5291 u20 20),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1382,(R (R Z6793 u24 24) u88 88),Z1382,Z1382⟩,(R u113 Z2732 113),Z3719⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5793 u38 38) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1789 u36 36),Z7292,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2965,(R (R Z4056 u20 20) u76 76)⟩,⟨⟨(R u15 Z733 15),Z6136,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u106 Z2168 106),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 Z3247 63),(R (R (R Z4742 u38 38) u76 76) u102 102)⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R (R Z6380 u24 24) u88 88),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,(R u113 Z2529 113),Z3465,(R (R (R Z5026 u38 38) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z6396 u24 24) u88 88),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,(R u113 Z2536 113),Z3493⟩,⟨⟨Z194,(R Z5352 u86 86),Z194,Z194⟩,⟨(R Z1392 u92 92),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2753,Z3741⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5804 u38 38) u102 102) u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u100 Z1847 100),(R (R Z7311 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R Z2989 u26 26) u42 42),(R Z4124 u20 20)⟩,⟨⟨(R u79 Z744 79),Z6164,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z7566 u24 24) u88 88),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u127 Z3252 127),(R Z4773 u20 20)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5124,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1100 u24 24) u30 30),Z6537,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,(R u113 Z2569 113),Z3575⟩,⟨⟨(R u65 Z239 65),(R (R Z5478 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1529 94),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u63 Z2820 63),Z3799⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R (R Z5853 u107 107) u112 112),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1912,(R (R Z7410 u24 24) u88 88),Z1912,Z1912⟩,(R u127 Z3062 127),(R Z4210 u20 20)⟩,⟨⟨(R u15 Z762 15),Z6204,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2304,(R u63 Z3270 63),Z4878⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5197 u20 20) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1256 u26 26),Z6600,(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u113 Z2623 113),Z3632⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7085 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2871,Z3860⟩,⟨⟨(R Z590 u44 44),(R (R Z5974 u24 24) u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z2002,(R (R (R Z7508 u24 24) u88 88) u92 92),Z2002,Z2002⟩,(R u63 Z3140 63),(R (R Z4480 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6264,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u106 Z2381 106),Z3327,(R (R Z4939 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5266 u20 20) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z6717 u24 24) u88 88),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,(R u100 Z2692 100),Z3680⟩,⟨⟨Z354,(R (R Z5722 u38 38) u102 102),Z354,Z354⟩,⟨Z1712,(R (R (R Z7208 u24 24) u88 88) u104 104),Z1712,Z1712⟩,(R u49 Z2930 49),(R (R Z3938 u38 38) u102 102)⟩,⟨⟨Z689,Z6064,Z689,Z689⟩,⟨Z2099,(R (R Z7537 u24 24) u88 88),Z2099,Z2099⟩,Z3194,Z4638⟩,⟨⟨Z952,(R (R Z6352 u24 24) u88 88),Z952,Z952⟩,(R u49 Z2511 49),Z3432,(R (R (R Z4993 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5060 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1048,Z6416,Z1048,Z1048⟩,Z2541,Z3505⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1404,(R (R Z6804 u24 24) u88 88),Z1404,Z1404⟩,(R Z2778 u38 38),Z3760⟩,⟨⟨(R u65 Z447 65),(R (R Z5808 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z7319 u24 24) u88 88),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u90 Z2998 90),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R u79 Z748 79),(R (R Z6177 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2187 106),(R (R Z7669 u92 92) u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u127 Z3256 127),(R (R (R Z4790 u38 38) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5144 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1150 u24 24),Z6556,(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R u113 Z2574 113),Z3591⟩,⟨⟨(R Z269 u38 38),Z5595,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u94 Z1536 94),(R (R Z6955 u24 24) u88 88),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u127 Z2837 127),Z3820⟩,⟨⟨(R u15 Z518 15),(R Z5870 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1920 u102 102),(R (R Z7491 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3082,(R Z4242 u20 20)⟩,⟨⟨(R u15 Z766 15),Z6220,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2330,(R u63 Z3274 63),(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5207 u20 20) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1264 90),Z6628,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2634 113),Z3639⟩,⟨⟨(R u15 Z320 15),(R Z5650 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1629 u30 30),(R (R Z7091 u24 24) u88 88),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2896,Z3866⟩,⟨⟨(R u15 Z634 15),Z5994,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2027 u104 104),(R (R Z7522 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3162 127),(R (R Z4520 u38 38) u102 102)⟩,⟨⟨(R Z887 u20 20),Z6284,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u63 (R u15 Z2411 15) 63),Z3357,(R (R (R Z4948 u76 76) u86 86) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5280 u20 20) u38 38) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1341,(R (R Z6750 u24 24) u88 88),Z1341,Z1341⟩,(R u49 Z2706 49),Z3694⟩,⟨⟨(R Z378 u24 24),(R (R Z5748 u112 112) u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z7213 u24 24) u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u113 Z2947 113),(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R u94 Z705 94),Z6104,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z2108 u42 42),(R (R Z7542 u24 24) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u94 Z3212 94),Z4708⟩,⟨⟨Z966,(R (R Z6362 u24 24) u88 88),Z966,Z966⟩,(R u49 Z2518 49),Z3439,(R (R Z5008 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5070 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u86 86),Z6448,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u49 Z2545 49),Z3531⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1464,(R Z6826 u92 92),Z1464,Z1464⟩,(R Z2801 u86 86),Z3764⟩,⟨⟨Z459,(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),Z459,Z459⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z7401 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u106 (R u90 Z3010 90) 106),Z4172⟩,⟨⟨(R u79 Z753 79),Z6184,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2211 u44 44),Z7768,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3261 127),(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5160 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1168,Z6568,Z1168,Z1168⟩,Z2594,Z3613⟩,⟨⟨Z284,(R Z5604 u112 112),Z284,Z284⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z6972 u92 92),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R u127 Z2847 127),Z3830⟩,⟨⟨(R u15 Z530 15),(R Z5926 u104 104),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1978,(R (R Z7497 u24 24) u88 88),Z1978,Z1978⟩,(R Z3094 u44 44),(R (R (R Z4278 u38 38) u86 86) u102 102)⟩,⟨⟨(R u79 Z787 79),Z6232,(R u79 Z787 79),(R u79 Z787 79)⟩,Z2345,(R (R Z3316 u112 112) u124 124),(R (R (R Z4921 u20 20) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5238 u20 20) u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1287,(R Z6648 u104 104),Z1287,Z1287⟩,Z2652,Z3645⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7154 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2909 u88 88) u104 104),Z3875⟩,⟨⟨(R u79 Z657 79),Z6026,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2039,(R (R Z7527 u24 24) u88 88),Z2039,Z2039⟩,(R u127 Z3166 127),(R (R (R Z4600 u38 38) u102 102) u107 107)⟩,⟨⟨(R u90 Z905 90),(R (R Z6296 u24 24) u88 88),(R u90 Z905 90),(R u90 Z905 90)⟩,(R u127 (R u79 Z2443 79) 127),Z3395,(R (R (R Z4957 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z5284 u20 20) u38 38) u102 102),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1364,Z6770,Z1364,Z1364⟩,(R u49 Z2719 49),Z3704⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z5790 u38 38) u102 102) u107 107),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1765,Z7256,Z1765,Z1765⟩,(R u113 Z2956 113),Z4038⟩,⟨⟨(R u94 Z717 94),Z6120,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3224,(R (R Z4734 u20 20) u76 76)⟩,⟨⟨Z1000,(R (R Z6370 u24 24) u88 88),Z1000,Z1000⟩,(R u113 Z2526 113),Z3458,(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5093 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1083,(R Z6472 u92 92),Z1083,Z1083⟩,(R u49 Z2549 49),Z3553⟩,⟨⟨(R u65 Z232 65),(R (R Z5455 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1478 94),(R Z6905 u92 92),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R (R Z2805 u86 86) u102 102),Z3774⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R Z5816 u38 38) u102 102) u124 124),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1893 u38 38),(R (R Z7405 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3025 63),Z4188⟩,⟨⟨Z758,Z6196,Z758,Z758⟩,Z2300,(R u63 Z3266 63),(R (R (R Z4872 u38 38) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5164 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1179 u88 88),Z6580,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2598 49),Z3617⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z5619 u38 38) u102 102) u107 107),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7054 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2855,Z3843⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z5962,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1989,(R (R (R Z7502 u24 24) u88 88) u92 92),Z1989,Z1989⟩,Z3124,(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6244,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2352,Z3320,(R (R Z4929 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5257 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1322 90),Z6672,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u100 Z2679 100),Z3663⟩,⟨⟨(R u79 Z344 79),(R (R Z5717 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2920 49),Z3883⟩,⟨⟨Z676,Z6040,Z676,Z676⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z7532 u24 24) u88 88) u104 104),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3185,(R (R (R Z4614 u38 38) u102 102) u124 124)⟩,⟨⟨(R Z940 u20 20),Z6336,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2477 u44 44),Z3413,(R Z4986 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R Z5308 u20 20) u112 112) u124 124),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1383,(R (R (R Z6794 u24 24) u88 88) u92 92),Z1383,Z1383⟩,(R u113 Z2733 113),Z3722⟩,⟨⟨Z406,(R (R (R Z5794 u38 38) u102 102) u124 124),Z406,Z406⟩,⟨(R u100 Z1797 100),(R (R Z7293 u24 24) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2966,(R Z4078 u76 76)⟩,⟨⟨(R u15 Z736 15),Z6140,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u106 Z2169 106),(R (R Z7554 u24 24) u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3248 127),(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R (R Z6388 u24 24) u88 88),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,(R u113 Z2530 113),Z3467,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18914 ok18914)
