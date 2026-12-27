import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s22559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119859854442586) (lf 57349) (lf 57349)) (node (lf 855780147877691534) (lf 131949449314400) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6778560549) (lf 7748569336651822268428) (lf 6778560549) (lf 6778560549)) (lf 3506479)) (node (node (lf 86321394720907) (lf 7600815248872875294748) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816351084699) (lf 114362027737124) (lf 102816351084699) (lf 102816351084699)) (node (lf 139104127590573) (lf 107763548586026) (lf 139104127590573) (lf 139104127590573)) (lf 3252619)) (node (node (lf 6107389979) (lf 819747496795750440) (lf 6107389979) (lf 6107389979)) (node (lf 1908945) (lf 14965768248) (lf 1908945) (lf 1908945)) (node (lf 68727329169461) (lf 936846584397103154) (lf 68727329169461) (lf 68727329169461)) (lf 1134996726765027356)) (node (node (lf 6715398561535624495238) (lf 1135001672419835948) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 186924762046546) (lf 11140382728) (lf 186924762046546) (lf 186924762046546)) (node (lf 2105583) (lf 1098999268914397258) (lf 2105583) (lf 2105583)) (lf 1080971125033140276))) (node (node (node (lf 1204363) (lf 8855139796094808195088) (lf 1204363) (lf 1204363)) (node (lf 133603213631667) (lf 108864469516296) (lf 133603213631667) (lf 133603213631667)) (node (lf 15638257831) (lf 13556596772) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 3154255887) (lf 774704905868115996) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860061) (lf 1004413778718703654) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175194319) (lf 491576) (lf 16175194319) (lf 16175194319)) (lf 94568939282476)) (node (node (lf 1279055281468424204) (lf 92367030321192) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 7315480589) (lf 120959433957444) (lf 7315480589) (lf 7315480589)) (node (lf 7986667575) (lf 120959835652152) (lf 7986667575) (lf 7986667575)) (lf 1135014319756378152)) (node (node (lf 1384614) (lf 837768492375031860) (lf 1384614) (lf 1384614)) (node (lf 8191345281055680184474) (lf 14764441608) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067521) (lf 107214866481210))) (node (node (node (lf 1543577607) (lf 6862963493724590800912) (lf 1543577607) (lf 1543577607)) (node (lf 64325524332597) (lf 12818939916) (lf 64325524332597) (lf 64325524332597)) (node (lf 16175145189) (lf 111055640952868) (lf 16175145189) (lf 16175145189)) (lf 3359063)) (node (node (lf 10035389081661512728584) (lf 1134992876326518812) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1564847) (lf 1564728) (lf 1564847) (lf 1564847)) (node (lf 141303419347177) (lf 15838576700) (lf 141303419347177) (lf 141303419347177)) (lf 107212048072720)) (node (node (lf 1826971) (lf 6641611587432091074604) (lf 1826971) (lf 1826971)) (node (lf 8781650092566125297806) (lf 1098987173548294214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980599003) (lf 1098992666072973372) (lf 16980599003) (lf 16980599003)) (lf 1080971124496269356)) (node (node (lf 8633859947400709554314) (lf 981883680853770292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1585337444088922192) (lf 8560036924712169029644) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3482023) (lf 113262784528448))) (node (node (node (lf 10403029131) (lf 1134986279256588304) (lf 10403029131) (lf 10403029131)) (node (lf 31339772813353) (lf 122606686879780) (lf 31339772813353) (lf 31339772813353)) (node (lf 15772246187) (lf 134155183489060) (lf 15772246187) (lf 15772246187)) (lf 3162467)) (node (node (lf 14161240211) (lf 783718698434543656) (lf 14161240211) (lf 14161240211)) (node (lf 11953940565910645915652) (lf 15571083368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443662547) (lf 127556905664586) (lf 16443662547) (lf 16443662547)) (lf 783715955829489692)) (node (node (lf 88253503491431971867082756) (lf 8855274919476792344620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 132505178595473) (lf 1099005865245966440) (lf 132505178595473) (lf 132505178595473)) (node (lf 141304224719085) (lf 9002947964452679057476) (lf 141304224719085) (lf 141304224719085)) (lf 1080959579020197934)) (node (node (lf 11611226252) (lf 102262634971194) (lf 11611226252) (lf 11611226252)) (node (lf 1892547) (lf 936825693676175372) (lf 1892547) (lf 1892547)) (lf 3359007) (lf 113260637192270)))) (node (node (node (node (lf 286727) (lf 131952334995552) (lf 286727) (lf 286727)) (node (lf 8781505959233624260750) (lf 12818087944) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443613413) (lf 9002956940865608237068) (lf 16443613413) (lf 16443613413)) (lf 3277107)) (node (node (lf 95117487743109) (lf 756690507358601244) (lf 95117487743109) (lf 95117487743109)) (node (lf 1126004372998078618) (lf 14967078948) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135039063399415980) (lf 127554758180906) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3187075)) (node (node (lf 14698127515) (lf 9297978760649094119464) (lf 14698127515) (lf 14698127515)) (node (lf 7181295691) (lf 14967078968) (lf 7181295691) (lf 7181295691)) (node (lf 139104664576181) (lf 8707773027779420438578) (lf 139104664576181) (lf 139104664576181)) (lf 837761900606865448)) (node (node (lf 8486322024707295297670) (lf 837765193840148526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248672326) (lf 11945787400) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056431) (lf 1098999269317050448) (lf 2056431) (lf 2056431)) (lf 927848737836482614))) (node (node (node (lf 7158066364012550996100) (lf 6641584550441164013584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929061901273753084066) (lf 114362027737096) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16577781927) (lf 15570108452) (lf 16577781927) (lf 16577781927)) (lf 3342661)) (node (node (lf 9731956871) (lf 810733702887145500) (lf 9731956871) (lf 9731956871)) (node (lf 35738221912093) (lf 12819185706) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911055) (lf 13959299128) (lf 16040911055) (lf 16040911055)) (lf 734172510832263184)) (node (node (lf 121506572230797) (lf 8855364989270316662824) (lf 121506572230797) (lf 121506572230797)) (node (lf 7315431437) (lf 1099000917779185732) (lf 7315431437) (lf 7315431437)) (node (lf 66528440295481) (lf 1062963868517138488) (lf 66528440295481) (lf 66528440295481)) (lf 837764099630121004)) (node (node (lf 15570641062) (lf 98961684168756) (lf 15570641062) (lf 15570641062)) (node (lf 139103053766813) (lf 936859778536783880) (lf 139103053766813) (lf 139103053766813)) (lf 8657969249) (lf 107214866661434))) (node (node (node (lf 13355835527) (lf 774698307187736592) (lf 13355835527) (lf 13355835527)) (node (lf 16376045746) (lf 105012756185100) (lf 16376045746) (lf 16376045746)) (node (lf 1925227) (lf 134148203708452) (lf 1925227) (lf 1925227)) (lf 3391835)) (node (node (lf 114358941237388) (lf 6862963506918730334248) (lf 114358941237388) (lf 114358941237388)) (node (lf 11806492703664705568800) (lf 13154902084) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1085498367919587536) (lf 114362363281476) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 89619862126608)) (node (node (lf 4362346525) (lf 810742495222071340) (lf 4362346525) (lf 4362346525)) (node (lf 6510223439) (lf 1062960575552520266) (lf 6510223439) (lf 6510223439)) (node (lf 16846250203) (lf 134155183489084) (lf 16846250203) (lf 16846250203)) (lf 810743601377476654)) (node (node (lf 33538124898341) (lf 981883682867068980) (lf 33538124898341) (lf 33538124898341)) (node (lf 12987084341976450596896) (lf 9395732492) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3293449) (lf 119859854393408))) (node (node (node (lf 13624270987) (lf 9298086833846011674640) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136297) (lf 105015306240036) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389501035) (lf 11140530214) (lf 8389501035) (lf 8389501035)) (lf 3342691)) (node (node (lf 12147990675) (lf 783718702192640040) (lf 12147990675) (lf 12147990675)) (node (lf 12027736550504384708614) (lf 122607492333618) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315731) (lf 14765654096) (lf 16846315731) (lf 16846315731)) (lf 878304192388087836)) (node (node (lf 88255274414894044026257412) (lf 94566053576748) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 63227757764691) (lf 747674506507681800) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153060609606975724) (lf 1044956072983199812) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 1135002774548742190)) (node (node (lf 129753983303820) (lf 1080977167783411776) (lf 129753983303820) (lf 129753983303820)) (node (lf 1925283) (lf 882782497342455820) (lf 1925283) (lf 1925283)) (lf 3260709) (lf 113262784872526)))) (node (node (node (node (lf 1138821) (lf 138551552344160) (lf 1138821) (lf 1138821)) (node (lf 92487031319406406334308386) (lf 1564680) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7047274567) (lf 91263223513124) (lf 7047274567) (lf 7047274567)) (lf 3522875)) (node (node (lf 702640716170477700) (lf 6715389547731715719196) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35738222026797) (lf 134153237332004) (lf 35738222026797) (lf 35738222026797)) (node (lf 7584211047) (lf 8707800044979138199594) (lf 7584211047) (lf 7584211047)) (lf 3441021)) (node (node (lf 14698111115) (lf 837761897721184296) (lf 14698111115) (lf 14698111115)) (node (lf 1053955576127045770) (lf 122608834625596) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554908754100) (lf 14764441656) (lf 138554908754100) (lf 138554908754100)) (lf 927833887449874467)) (node (node (lf 57727112241189) (lf 1080959575597416494) (lf 57727112241189) (lf 57727112241189)) (node (lf 1794139) (lf 13288128520) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 1099005867192123496) (lf 2023647) (lf 2023647)) (lf 981891933365026870))) (node (node (node (lf 4630585349) (lf 7600815242275805528080) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 127556167467016) (lf 1482805) (lf 1482805)) (node (lf 66528037642281) (lf 97860561813540) (lf 66528037642281) (lf 66528037642281)) (lf 3375437)) (node (node (lf 13892706443) (lf 837755298235498524) (lf 13892706443) (lf 13892706443)) (node (lf 68723570810909) (lf 105014769418282) (lf 68723570810909) (lf 68723570810909)) (node (lf 1974385) (lf 15838576696) (lf 1974385) (lf 1974385)) (lf 810737552788455440)) (node (node (lf 270359) (lf 1134999473396285480) (lf 270359) (lf 270359)) (node (lf 1695823) (lf 1004417079401119814) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259417144) (lf 936856480001851452) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 927836092177694764)) (node (node (lf 90068884532266470469812234) (lf 98964100087860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138553297944732) (lf 120960372588552) (lf 138553297944732) (lf 138553297944732)) (lf 17249042672) (lf 107214866743354))) (node (node (node (lf 1188959098322862084) (lf 783705505637187600) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 30239992635415) (lf 1004411577950584844) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040960235) (lf 909835981346619428) (lf 16040960235) (lf 16040960235)) (lf 3318163)) (node (node (lf 5570224147) (lf 774711500656181288) (lf 5570224147) (lf 5570224147)) (node (lf 680003) (lf 13557555274) (lf 680003) (lf 680003)) (node (lf 1990771) (lf 129755526299716) (lf 1990771) (lf 1990771)) (lf 107212048367632)) (node (node (lf 6510092321) (lf 810742497369554988) (lf 6510092321) (lf 6510092321)) (node (lf 53331750412305) (lf 1098992671106433104) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329366077) (lf 7674755369545411149892) (lf 68727329366077) (lf 68727329366077)) (lf 107214061174830)) (node (node (lf 59927477723179) (lf 1135006070466347060) (lf 59927477723179) (lf 59927477723179)) (node (lf 106994141370981130044981282) (lf 114358605185036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457297) (lf 131954482479168))) (node (node (node (lf 1155085) (lf 1080943083460100112) (lf 1155085) (lf 1155085)) (node (lf 66524816023593) (lf 12818284580) (lf 66524816023593) (lf 66524816023593)) (node (lf 7584194605) (lf 127554489745446) (lf 7584194605) (lf 7584194605)) (lf 3285391)) (node (node (lf 12147990661) (lf 7600869298665473605672) (lf 12147990661) (lf 12147990661)) (node (lf 14027382981) (lf 891817741525762098) (lf 14027382981) (lf 14027382981)) (node (lf 2007157) (lf 14765670482) (lf 2007157) (lf 2007157)) (lf 107212853379100)) (node (node (lf 88859811120682653817520134) (lf 1080958476085788716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361344659) (lf 120955674394632) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153060609204256988) (lf 7748569370736682729546) (lf 1153060609204256988) (lf 1153060609204256988)) (lf 107214463828020)) (node (node (lf 61026049810471) (lf 8053850176) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929278100447367282850) (lf 7453367388276404027404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559) (lf 13087014996)))) (node (node (node (node (lf 1138823) (lf 6198808649475800924176) (lf 1138823) (lf 1138823)) (node (lf 133602945179827) (lf 12818251784) (lf 133602945179827) (lf 133602945179827)) (node (lf 7986798631) (lf 11945787428) (lf 7986798631) (lf 7986798631)) (lf 3473729)) (node (node (lf 774704907479523460) (lf 774704903452196892) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33539064504349) (lf 1004400584578973734) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449927759) (lf 111062620389426) (lf 7449927759) (lf 7449927759)) (lf 3383707)) (node (node (lf 10478020867438799962124) (lf 92364748619816) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7315529803) (lf 134155384815676) (lf 7315529803) (lf 7315529803)) (node (lf 2023543) (lf 909834881834975288) (lf 2023543) (lf 2023543)) (lf 92369916264488)) (node (node (lf 31338833158153) (lf 819754092523339828) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510733439131) (lf 15838576648) (lf 121510733439131) (lf 121510733439131)) (lf 2105473) (lf 1080971125167358006))) (node (node (node (lf 1155205) (lf 756683910288834576) (lf 1155205) (lf 1155205)) (node (lf 33538661834789) (lf 105012755988492) (lf 33538661834789) (lf 33538661834789)) (node (lf 13282196226605860044840) (lf 114354578456612) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3408207)) (node (node (lf 7600842263877932630150) (lf 85767544635420) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516151) (lf 1062954526829281322) (lf 516151) (lf 516151)) (node (lf 13577380161132323209296) (lf 13556596796) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 89619861864464)) (node (node (lf 188431) (lf 1134999473396383784) (lf 188431) (lf 188431)) (node (lf 100949364644900102929432590) (lf 122610312069190) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255332411) (lf 120959835652156) (lf 8255332411) (lf 8255332411)) (lf 981891932693938220)) (node (node (lf 129205167038635) (lf 927840487338524724) (lf 129205167038635) (lf 129205167038635)) (node (lf 778327) (lf 882782497342259212) (lf 778327) (lf 778327)) (lf 3219847) (lf 107214866939962))) (node (node (node (lf 1188972292932182020) (lf 810727105817378832) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 135252682399922) (lf 1044940126306500620) (lf 135252682399922) (lf 135252682399922)) (node (lf 16040943819) (lf 1098992666072973348) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 1269907) (lf 774711502937882664) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 14966997074) (lf 1728707) (lf 1728707)) (node (lf 7986896947) (lf 129755660517446) (lf 7986896947) (lf 7986896947)) (lf 878294296783290396)) (node (node (lf 417827) (lf 819749694476828716) (lf 417827) (lf 417827)) (node (lf 7583965201) (lf 1098993770618060882) (lf 7583965201) (lf 7583965201)) (node (lf 14020102025498824900668) (lf 9002920942854914785348) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 981880387217866798)) (node (node (lf 59926403915789) (lf 100063611879478) (lf 59926403915789) (lf 59926403915789)) (node (lf 1876163) (lf 129751768203276) (lf 1876163) (lf 1876163)) (lf 3375389) (lf 138551552344128))) (node (node (node (lf 1946296333) (lf 6641584557038233780252) (lf 1946296333) (lf 1946296333)) (node (lf 67624059232299) (lf 108864469516324) (lf 67624059232299) (lf 67624059232299)) (node (lf 139104127639725) (lf 936839987327369254) (lf 139104127639725) (lf 139104127639725)) (lf 3506545)) (node (node (lf 5838921751) (lf 810740299956912168) (lf 5838921751) (lf 5838921751)) (node (lf 15638077639) (lf 1062954527366152242) (lf 15638077639) (lf 15638077639)) (node (lf 68727597867061) (lf 16376365172) (lf 68727597867061) (lf 68727597867061)) (lf 107212853477404)) (node (node (lf 127005875314855) (lf 8855419034664868462636) (lf 127005875314855) (lf 127005875314855)) (node (lf 1089990970752647314) (lf 107756703219720) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 974959) (lf 8560235117180634153034) (lf 974959) (lf 974959)) (lf 981883680853491747)) (node (node (lf 91277957943849737030778894) (lf 113257751511118) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7047258149) (lf 7674755338759085572108) (lf 7047258149) (lf 7047258149)) (lf 3244331) (lf 119859854393430))))) (node (node (node (node (node (lf 90117) (lf 1080983770423492698) (lf 90117) (lf 90117)) (node (lf 1071961176664260774) (lf 1135039055815114848) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15906709733) (lf 990906276626694156) (lf 15906709733) (lf 15906709733)) (lf 3162419)) (node (node (lf 95117487743115) (lf 756690504942682140) (lf 95117487743115) (lf 95117487743115)) (node (lf 138001260109979) (lf 122609505796132) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135039063399416036) (lf 111062083518506) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424633)) (node (node (lf 10537361555) (lf 819747497601056808) (lf 10537361555) (lf 10537361555)) (node (lf 127557309087940) (lf 122608700391480) (lf 127557309087940) (lf 127557309087940)) (node (lf 112434676557187077582389300) (lf 1098976173398360114) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 1135014318951071772)) (node (node (lf 8486322024707362447522) (lf 810743596075876398) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 186924762046532) (lf 91263491948552) (lf 186924762046532) (lf 186924762046532)) (node (lf 2105567) (lf 990907380701741136) (lf 2105567) (lf 2105567)) (lf 98966986227764))) (node (node (node (lf 1335435) (lf 9297861653864642740240) (lf 1335435) (lf 1335435)) (node (lf 133602945163411) (lf 122608834625544) (lf 133602945163411) (lf 133602945163411)) (node (lf 16040911047) (lf 13959299108) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 5301739535) (lf 9297933718055750565916) (lf 5301739535) (lf 5301739535)) (node (lf 35738221977645) (lf 1004418176765280294) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175194287) (lf 13153894456) (lf 16175194287) (lf 16175194287)) (lf 13086752803)) (node (node (lf 1279055281669775372) (lf 1134999473396121640) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 7315529797) (lf 1044942878508122180) (lf 7315529797) (lf 7315529797)) (node (lf 16577880247) (lf 1062960569982206008) (lf 16577880247) (lf 16577880247)) (lf 783720904101576748)) (node (node (lf 15570641062) (lf 837768493180338228) (lf 15570641062) (lf 15570641062)) (node (lf 9224371956933029675162) (lf 127550328635400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658034801) (lf 927843788759089210))) (node (node (node (lf 2617319431) (lf 774698305040252944) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864357) (lf 14966423564) (lf 64325255864357) (lf 64325255864357)) (node (lf 15638241449) (lf 114354578489380) (lf 15638241449) (lf 15638241449)) (lf 3408215)) (node (node (lf 10035389081661512712200) (lf 6420241649148895789096) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11806492703664705601592) (lf 1826872) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132507057856721) (lf 16375513148) (lf 132507057856721) (lf 132507057856721)) (lf 107212048089104)) (node (node (lf 1564815) (lf 783720898799976492) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125265038) (lf 1099000917913403462) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980598971) (lf 120960372588604) (lf 16980598971) (lf 16980598971)) (lf 94568939716652)) (node (node (lf 8633913990596238000266) (lf 98962489655348) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1585320401457250336) (lf 93467883945996) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3383707) (lf 13086916672))) (node (node (node (lf 11476770955) (lf 927820694518611984) (lf 11476770955) (lf 11476770955)) (node (lf 66524279136309) (lf 105014769303588) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224444023324234301610) (lf 93469628776486) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195235)) (node (node (lf 14161436819) (lf 7600842277067709333544) (lf 14161436819) (lf 14161436819)) (node (lf 125357547602052) (lf 15839256684) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443662515) (lf 129755928952906) (lf 16443662515) (lf 16443662515)) (lf 878297595318222876)) (node (node (lf 88255274414894044227608610) (lf 837764096744439852) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16174948497) (lf 1099008064269221996) (lf 16174948497) (lf 16174948497)) (node (lf 141304224719069) (lf 990907379896434756) (lf 141304224719069) (lf 141304224719069)) (lf 1080971124630487086)) (node (node (lf 15839109290) (lf 1135009369000771642) (lf 15839109290) (lf 15839109290)) (node (lf 1892515) (lf 120955674755084) (lf 1892515) (lf 1892515)) (lf 3490079) (lf 113262784675918)))) (node (node (node (node (lf 155659) (lf 131954482479200) (lf 155659) (lf 155659)) (node (lf 1466419) (lf 14965571592) (lf 1466419) (lf 1466419)) (node (lf 15906676933) (lf 1044956069225103372) (lf 15906676933) (lf 15906676933)) (lf 3309875)) (node (node (lf 95118293082253) (lf 9297915703657241051164) (lf 95118293082253) (lf 95118293082253)) (node (lf 1126004372998013082) (lf 127556167467044) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1135037413930598572) (lf 129753781469226) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3219847)) (node (node (lf 12550627475) (lf 837761893963087912) (lf 12550627475) (lf 12550627475)) (node (lf 120410416439435) (lf 127556167467064) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104664461493) (lf 990906279176831026) (lf 139104664461493) (lf 139104664461493)) (lf 878304193193394216)) (node (node (lf 1384489) (lf 95663149285422) (lf 1384489) (lf 1384489)) (node (lf 12617996332616565440534) (lf 458760) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056415) (lf 1044956073922723922) (lf 2056415) (lf 2056415)) (lf 107214598209590))) (node (node (node (lf 1089541) (lf 6715371526736136437776) (lf 1089541) (lf 1089541)) (node (lf 8929043885775664726162) (lf 115461539381256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15503777959) (lf 15838576676) (lf 15503777959) (lf 15503777959)) (lf 3162439)) (node (node (lf 11745239183) (lf 819740898383806492) (lf 11745239183) (lf 11745239183)) (node (lf 68723839311917) (lf 11409285162) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911023) (lf 14093533240) (lf 16040911023) (lf 16040911023)) (lf 878287698908119056)) (node (node (lf 14832345229) (lf 92365419872296) (lf 14832345229) (lf 14832345229)) (node (lf 1495254455284219972) (lf 909835989198389318) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 66528306077753) (lf 1098992666072973368) (lf 66528306077753) (lf 66528306077753)) (lf 878304193461829676)) (node (node (lf 1900713) (lf 98961818386484) (lf 1900713) (lf 1900713)) (node (lf 16913244378) (lf 1062960569982205960) (lf 16913244378) (lf 16913244378)) (lf 8657969217) (lf 981886984287633466))) (node (node (node (lf 13356032135) (lf 8855211853688846254096) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 122604942229516) (lf 1499191) (lf 1499191)) (node (lf 7315742795) (lf 891820483057057828) (lf 7315742795) (lf 7315742795)) (lf 3473755)) (node (node (lf 114358941237388) (lf 774711499179786280) (lf 114358941237388) (lf 114358941237388)) (node (lf 1597507) (lf 14966882372) (lf 1597507) (lf 1597507)) (node (lf 1153054011731837136) (lf 115461874925636) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 107212048171024)) (node (node (lf 6509830173) (lf 810742496564248620) (lf 6509830173) (lf 6509830173)) (node (lf 7583965263) (lf 945870283775557712) (lf 7583965263) (lf 7583965263)) (node (lf 16846250171) (lf 7453376426261984362564) (lf 16846250171) (lf 16846250171)) (lf 819750800632234030)) (node (node (lf 24741897609229) (lf 1080962874132398132) (lf 24741897609229) (lf 24741897609229)) (node (lf 843877) (lf 107761535320076) (lf 843877) (lf 843877)) (lf 3326217) (lf 10939531328))) (node (node (node (lf 11476885643) (lf 1080943082923098128) (lf 11476885643) (lf 11476885643)) (node (lf 35737953542185) (lf 122607492284452) (lf 35737953542185) (lf 35737953542185)) (node (lf 7584194661) (lf 11140562982) (lf 7584194661) (lf 7584194661)) (lf 3178857)) (node (node (lf 1286277) (lf 6715425583125804515368) (lf 1286277) (lf 1286277)) (node (lf 15503843527) (lf 105015306321970) (lf 15503843527) (lf 15503843527)) (node (lf 16846315699) (lf 127557308317776) (lf 16846315699) (lf 16846315699)) (lf 89620667170844)) (node (node (lf 1368103) (lf 1135001672419377196) (lf 1368103) (lf 1368103)) (node (lf 47834460741651) (lf 9395339272) (lf 47834460741651) (lf 47834460741651)) (node (lf 1153060609606975708) (lf 1062970471492714564) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 1135014320159031342)) (node (node (lf 15839109260) (lf 8053751872) (lf 15839109260) (lf 15839109260)) (node (lf 1990851) (lf 909804095509331980) (lf 1990851) (lf 1990851)) (lf 3309861) (lf 1135020368882270286)))) (node (node (node (node (lf 1204357) (lf 131954482544752) (lf 1204357) (lf 1204357)) (node (lf 92487031301390908245950482) (lf 1826824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7047274535) (lf 91263491948580) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 774698310208405636) (lf 6862963500321660567580) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35738222026781) (lf 134155384815652) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584211023) (lf 11945836594) (lf 7584211023) (lf 7584211023)) (lf 3506557)) (node (node (lf 14698373275) (lf 9297996775047603634216) (lf 14698373275) (lf 14698373275)) (node (lf 1053962173196812426) (lf 14967078972) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 134706416615604) (lf 127550328635448) (lf 134706416615604) (lf 134706416615604)) (lf 927833887450095656)) (node (node (lf 31338833174537) (lf 95665565368366) (lf 31338833174537) (lf 31338833174537)) (node (lf 12765696389844703002650) (lf 13959299080) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1958111) (lf 1099008066215379052) (lf 1958111) (lf 1958111)) (lf 100066497658934))) (node (node (node (lf 2483134469) (lf 756683907872915472) (lf 2483134469) (lf 2483134469)) (node (lf 33538930286643) (lf 129755190755336) (lf 33538930286643) (lf 33538930286643)) (node (lf 13282196226605860044900) (lf 936846584397053988) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391821)) (node (node (lf 11745222791) (lf 8855274910680699322396) (lf 11745222791) (lf 11745222791)) (node (lf 68723570745373) (lf 105014769451050) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129722695761) (lf 16375513144) (lf 62129722695761) (lf 62129722695761)) (lf 819744752043212816)) (node (node (lf 270351) (lf 1080956277062549544) (lf 270351) (lf 270351)) (node (lf 61028197556295) (lf 945864786217418822) (lf 61028197556295) (lf 61028197556295)) (node (lf 2056315) (lf 120959432949820) (lf 2056315) (lf 2056315)) (lf 927848737165393964)) (node (node (lf 102816082665643) (lf 1135006070465888308) (lf 102816082665643) (lf 102816082665643)) (node (lf 16913244316) (lf 127558113624072) (lf 16913244316) (lf 16913244316)) (lf 3162371) (lf 1080966176089964602))) (node (node (node (lf 9740061023700435124228) (lf 810727103401459728) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 65424633258023) (lf 909832137485139980) (lf 65424633258023) (lf 65424633258023)) (node (lf 16846266603) (lf 120959835652132) (lf 16846266603) (lf 16846266603)) (lf 3375457)) (node (node (lf 5570256915) (lf 8043555127638289121320) (lf 5570256915) (lf 5570256915)) (node (lf 1614019) (lf 14966931530) (lf 1614019) (lf 1614019)) (node (lf 7986913395) (lf 134153572876356) (lf 7986913395) (lf 7986913395)) (lf 1134996725959720976)) (node (node (lf 303139) (lf 8855247897879028072492) (lf 303139) (lf 303139)) (node (lf 62127843434513) (lf 1044950575089516626) (lf 62127843434513) (lf 62127843434513)) (node (lf 14020102025499227619436) (lf 7748542345840383574084) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 927837191689322542)) (node (node (lf 59926403964941) (lf 100061195796534) (lf 59926403964941) (lf 59926403964941)) (node (lf 1892581) (lf 115458116829196) (lf 1892581) (lf 1892581)) (lf 3490065) (lf 10939727936))) (node (node (node (lf 1140957195) (lf 9298239956233342550032) (lf 1140957195) (lf 1140957195)) (node (lf 1531963) (lf 14965768228) (lf 1531963) (lf 1531963)) (node (lf 8389500973) (lf 134151559610406) (lf 8389500973) (lf 8389500973)) (lf 3375473)) (node (node (lf 98966516678788) (lf 810740297540993064) (lf 98966516678788) (lf 98966516678788)) (node (lf 1630405) (lf 945860937054306354) (lf 1630405) (lf 1630405)) (node (lf 66528306159701) (lf 129756465823826) (lf 66528306159701) (lf 66528306159701)) (lf 107212853395484)) (node (node (lf 100617059377319) (lf 94566053740588) (lf 100617059377319) (lf 100617059377319)) (node (lf 133055538421954) (lf 1044912086343319560) (lf 133055538421954) (lf 133055538421954)) (node (lf 1056879) (lf 990906280787443786) (lf 1056879) (lf 1056879)) (lf 927848737702264884)) (node (node (lf 11142112669538808283150) (lf 138546787385408) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1876069) (lf 7674728317161321299980) (lf 1876069) (lf 1876069)) (lf 3227943) (lf 131954482479188)))) (node (node (node (node (lf 1204359) (lf 6346382602065745772560) (lf 1204359) (lf 1204359)) (node (lf 102816485367955) (lf 12818284552) (lf 102816485367955) (lf 102816485367955)) (node (lf 16040927463) (lf 458788) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 1171471) (lf 774704903586414620) (lf 1171471) (lf 1171471)) (node (lf 68723570860085) (lf 122606687027238) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449731119) (lf 114361155321906) (lf 7449731119) (lf 7449731119)) (lf 3408255)) (node (node (lf 1279039888305635340) (lf 981877083783823400) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5436432397) (lf 1004411581708681284) (lf 5436432397) (lf 5436432397)) (node (lf 8121147479) (lf 936856480001851448) (lf 8121147479) (lf 8121147479)) (lf 107213658783784)) (node (node (lf 57728185999397) (lf 819754093865517108) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510733373595) (lf 16375513096) (lf 121510733373595) (lf 121510733373595)) (lf 8658067577) (lf 1135007172595253302))) (node (node (node (lf 13221601413) (lf 9297915697060171284496) (lf 13221601413) (lf 13221601413)) (node (lf 64325524299827) (lf 122604942032908) (lf 64325524299827) (lf 64325524299827)) (node (lf 13282196226605860028456) (lf 14764408868) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3457359)) (node (node (lf 1187857) (lf 1080949679992602652) (lf 1187857) (lf 1187857)) (node (lf 516143) (lf 1062972119015325738) (lf 516143) (lf 516143)) (node (lf 13577380161132188991568) (lf 13959299132) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 107212047908880)) (node (node (lf 86441664369572614215221262) (lf 1080956277599633448) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 114912858300559) (lf 1044943978019749958) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255135803) (lf 1062960569982206012) (lf 8255135803) (lf 8255135803)) (lf 94568939520044)) (node (node (lf 102816082649227) (lf 98962489638964) (lf 102816082649227) (lf 102816082649227)) (node (lf 778319) (lf 909804095509135372) (lf 778319) (lf 778319)) (lf 3285391) (lf 1135009371618508858))) (node (node (node (lf 2885787659) (lf 927820693310537744) (lf 2885787659) (lf 2885787659)) (node (lf 135252682399910) (lf 1062954524816015372) (lf 135252682399910) (lf 135252682399910)) (node (lf 16040943787) (lf 120960372588580) (lf 16040943787) (lf 16040943787)) (lf 3490145)) (node (node (lf 1466515) (lf 9297933724652820332584) (lf 1466515) (lf 1466515)) (node (lf 1613893) (lf 1802431) (lf 1613893) (lf 1613893)) (node (lf 7718199347) (lf 114362765934666) (lf 7718199347) (lf 7718199347)) (lf 774704900767768604)) (node (node (lf 1368227) (lf 8855256905078282829868) (lf 1368227) (lf 1368227)) (node (lf 62128917192721) (lf 127558114336872) (lf 62128917192721) (lf 62128917192721)) (node (lf 139105067245805) (lf 7748569367438147846212) (lf 139105067245805) (lf 139105067245805)) (lf 981891932828155950)) (node (node (lf 59927477723149) (lf 100063611977782) (lf 59927477723149) (lf 59927477723149)) (node (lf 1876131) (lf 134149814779916) (lf 1876131) (lf 1876131)) (lf 3391773) (lf 113262784577614))) (node (node (node (lf 3020038157) (lf 6715371533333206204444) (lf 3020038157) (lf 3020038157)) (node (lf 32439015923739) (lf 122608834625572) (lf 32439015923739) (lf 32439015923739)) (node (lf 139104396091621) (lf 120957419618342) (lf 139104396091621) (lf 139104396091621)) (lf 3539313)) (node (node (lf 1269787) (lf 9297969753449839362088) (lf 1269787) (lf 1269787)) (node (lf 1908935) (lf 1062972119552196658) (lf 1908935) (lf 1908935)) (node (lf 66528306045013) (lf 129757942218856) (lf 66528306045013) (lf 66528306045013)) (lf 1080953531236483100)) (node (node (lf 100617059360903) (lf 1080958476085887020) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089990970752647314) (lf 111055640756232) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 115457138689183988937637950) (lf 8707809069770579001418) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 981891933230809140)) (node (node (lf 96218744414351) (lf 1135020364117311566) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315693605) (lf 990902978091761676) (lf 7315693605) (lf 7315693605)) (lf 3309867) (lf 13087014998))))) (node (node (node (node (node (lf 155653) (lf 119859854639194) (lf 155653) (lf 155653)) (node (lf 1071961176664260750) (lf 105012755791880) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443580645) (lf 8707800028486463782924) (lf 16443580645) (lf 16443580645)) (lf 3195187)) (node (node (lf 95118293049483) (lf 756690505747988508) (lf 95118293049483) (lf 95118293049483)) (node (lf 855786745484361882) (lf 115461539381284) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9298240007368016167084) (lf 114360618450986) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3449251)) (node (node (lf 10537361547) (lf 8855256902879259574312) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 108864469516344) (lf 1663051) (lf 1663051)) (node (lf 112434528969722038816768052) (lf 936846584397135922) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 774711505823563816)) (node (node (lf 8486285992611741450374) (lf 810743598491795502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 65426781003847) (lf 11408850952) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105535) (lf 9002956978249003581520) (lf 2105535) (lf 2105535)) (lf 107214464286772))) (node (node (node (lf 1597579) (lf 6346436645261274316816) (lf 1597579) (lf 1597579)) (node (lf 133603213598867) (lf 111063492804616) (lf 133603213598867) (lf 133603213598867)) (node (lf 16040911015) (lf 14093533220) (lf 16040911015) (lf 16040911015)) (lf 3260741)) (node (node (lf 5301985295) (lf 783712102706954268) (lf 5301985295) (lf 5301985295)) (node (lf 35738221977629) (lf 1062972118746890278) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040943823) (lf 13288128568) (lf 16040943823) (lf 16040943823)) (lf 13086916643)) (node (node (lf 10537361549) (lf 927833887852838952) (lf 10537361549) (lf 10537361549)) (node (lf 5436383245) (lf 1062957277017636932) (lf 5436383245) (lf 5436383245)) (node (lf 16577781943) (lf 945870276460675128) (lf 16577781943) (lf 16577781943)) (lf 810742501865848876)) (node (node (lf 15570641062) (lf 837768494790950964) (lf 15570641062) (lf 15570641062)) (node (lf 9224371956933029609626) (lf 936856480001851400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034785) (lf 927848738104918074))) (node (node (node (lf 4764803079) (lf 7600833256674315042832) (lf 4764803079) (lf 4764803079)) (node (lf 64325524299813) (lf 860285394758287372) (lf 64325524299813) (lf 64325524299813)) (node (lf 16175145129) (lf 14764441636) (lf 16175145129) (lf 16175145129)) (lf 3424599)) (node (node (lf 114908697059469) (lf 6641602578033813061672) (lf 114908697059469) (lf 114908697059469)) (node (lf 96718788228421268288241696) (lf 1564732) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141303419347153) (lf 108864805060676) (lf 141303419347153) (lf 141303419347153)) (lf 981874338628845584)) (node (node (lf 122058542629006) (lf 6715425585324827770924) (lf 122058542629006) (lf 122058542629006)) (node (lf 8781650092016033906830) (lf 122610312101962) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315739) (lf 127558113624124) (lf 16846315739) (lf 16846315739)) (lf 107213927415852)) (node (node (lf 8633913991695749628042) (lf 98964100268084) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1585337444088922144) (lf 7231889365801174908940) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3178761) (lf 13086933056))) (node (node (node (lf 13624254603) (lf 8855364976076177129488) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558569) (lf 1564708) (lf 35737953558569) (lf 35737953558569)) (node (lf 1941613) (lf 8560054953404329705510) (lf 1941613) (lf 1941613)) (lf 3228003)) (node (node (lf 1286291) (lf 783718699776720936) (lf 1286291) (lf 1286291)) (node (lf 1630279) (lf 15839518828) (lf 1630279) (lf 1630279)) (node (lf 16577880275) (lf 134153975529546) (lf 16577880275) (lf 16577880275)) (lf 819744752848519196)) (node (node (lf 88255274378863047984037892) (lf 9297996777246626889772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131955422773392) (lf 1099008066416705644) (lf 131955422773392) (lf 131955422773392)) (node (lf 141304224653533) (lf 8707809066472044118084) (lf 141304224653533) (lf 141304224653533)) (lf 95668451344430)) (node (node (lf 129753983303820) (lf 1135009369000935482) (lf 129753983303820) (lf 129753983303820)) (node (lf 1990891) (lf 1044912086343680012) (lf 1990891) (lf 1990891)) (lf 3178789) (lf 1080977171206242382)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087211616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32439284441139) (lf 122606686879752) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443547845) (lf 1062970467734618124) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 95118293049477) (lf 6420241642551826022428) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227823600260169882) (lf 129755190755364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135039063399366828) (lf 936842186350624810) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3391869)) (node (node (lf 14698111123) (lf 837761896110571560) (lf 14698111123) (lf 14698111123)) (node (lf 1053962173398212802) (lf 129757338239032) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554908754148) (lf 107756703416376) (lf 138554908754148) (lf 138554908754148)) (lf 92369916002344)) (node (node (lf 31338833174565) (lf 95665565204526) (lf 31338833174565) (lf 31338833174565)) (node (lf 12618104422856248672278) (lf 491528) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056383) (lf 1062970472432238674) (lf 2056383) (lf 2056383)) (lf 107214598225974))) (node (node (node (lf 872488965) (lf 6862945479326081286160) (lf 872488965) (lf 872488965)) (node (lf 8929061900174174208146) (lf 14765514760) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1908841) (lf 16375513124) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 13892722831) (lf 819740902141902876) (lf 13892722831) (lf 13892722831)) (node (lf 68723839311901) (lf 14966669354) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040714415) (lf 1802296) (lf 16040714415) (lf 16040714415)) (lf 774708755769425936)) (node (node (lf 120956816408716) (lf 1080956277062533160) (lf 120956816408716) (lf 120956816408716)) (node (lf 1495254455284219916) (lf 1004413780866187334) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 13872528070710259515496) (lf 127558113624120) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 94568939257900)) (node (node (lf 1400875) (lf 981883680853590068) (lf 1400875) (lf 1400875)) (node (lf 14832844956) (lf 120960238354440) (lf 14832844956) (lf 14832844956)) (lf 8657838145) (lf 981891933633462330))) (node (node (node (lf 108862792384647) (lf 774698308798349328) (lf 108862792384647) (lf 108862792384647)) (node (lf 31339772796967) (lf 882810539720867852) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315742763) (lf 936856480001851428) (lf 7315742763) (lf 7315742763)) (lf 3490139)) (node (node (lf 13959831694) (lf 7600833269868454576168) (lf 13959831694) (lf 13959831694)) (node (lf 565315) (lf 13289119814) (lf 565315) (lf 565315)) (node (lf 1153054011731804368) (lf 14765555780) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 1080953530431176720)) (node (node (lf 4362346513) (lf 810742496698466348) (lf 4362346513) (lf 4362346513)) (node (lf 5436465169) (lf 122610312151120) (lf 5436465169) (lf 5436465169)) (node (lf 16846119099) (lf 7674737355146901635140) (lf 16846119099) (lf 16846119099)) (lf 837765199141748782)) (node (node (lf 59926403964965) (lf 98964100350004) (lf 59926403964965) (lf 59926403964965)) (node (lf 942183) (lf 108861046964236) (lf 942183) (lf 942183)) (lf 3375377) (lf 13087014976))) (node (node (node (lf 13624369291) (lf 79172891050000) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023605) (lf 12818251812) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389533805) (lf 114360350015526) (lf 8389533805) (lf 8389533805)) (lf 3211625)) (node (node (lf 1482909) (lf 6862999535715749363752) (lf 1482909) (lf 1482909)) (node (lf 13893165191) (lf 122607492366386) (lf 13893165191) (lf 13893165191)) (node (lf 16309182643) (lf 129756331606096) (lf 16309182643) (lf 16309182643)) (lf 107212853215260)) (node (node (lf 30239724216359) (lf 927836087681400876) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026200147) (lf 76969572139016) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153060609606910172) (lf 1098999268511744068) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 837768497676632116)) (node (node (lf 1433647) (lf 138546787287104) (lf 1433647) (lf 1433647)) (node (lf 1990819) (lf 120955674787852) (lf 1990819) (lf 1990819)) (lf 3326245) (lf 13086933076)))) (node (node (node (node (lf 1335429) (lf 1135039060579942512) (lf 1335429) (lf 1335429)) (node (lf 92487031319405306755432466) (lf 105015306240008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7449927751) (lf 11408850980) (lf 7449927751) (lf 7449927751)) (lf 3375425)) (node (node (lf 774704907479523466) (lf 774704902110019612) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 68723839311931) (lf 12819152934) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584210991) (lf 11945869362) (lf 7584210991) (lf 7584210991)) (lf 3539325)) (node (node (lf 8043618171440365453450) (lf 927833887450071080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8634058124478159274122) (lf 129755190755388) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135041812513980596) (lf 129749620326456) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 981877088682983464)) (node (node (lf 57728185999399) (lf 1135002771931168814) (lf 57728185999399) (lf 57728185999399)) (node (lf 12765696389844702937114) (lf 1802248) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1958079) (lf 107214598307894))) (node (node (node (lf 4630618117) (lf 756683908678221840) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579237) (lf 129757338238984) (lf 31339638579237) (lf 31339638579237)) (node (lf 13282160193960349040680) (lf 1098976173398310948) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457357)) (node (node (lf 13892706439) (lf 837755300651417628) (lf 13892706439) (lf 13892706439)) (node (lf 532543) (lf 882810541734133802) (lf 532543) (lf 532543)) (node (lf 13577312605488510992464) (lf 13153894460) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 837759150552727568)) (node (node (lf 221207) (lf 1080956277062631464) (lf 221207) (lf 221207)) (node (lf 100948774286038799349235726) (lf 1004418178912763974) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389615707) (lf 1062957271447273532) (lf 8389615707) (lf 8389615707)) (lf 107213927120940)) (node (node (lf 96218878664843) (lf 927840485727911988) (lf 96218878664843) (lf 96218878664843)) (node (lf 794719) (lf 134155183489032) (lf 794719) (lf 794719)) (lf 3187075) (lf 1080971125435793466))) (node (node (node (lf 1188972292462395396) (lf 810727104206766096) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 135801968418983) (lf 1004417075508805644) (lf 135801968418983) (lf 135801968418983)) (node (lf 15906726091) (lf 1062960569982205988) (lf 15906726091) (lf 15906726091)) (lf 3408225)) (node (node (lf 5570453523) (lf 774711501327269928) (lf 5570453523) (lf 5570453523)) (node (lf 1630403) (lf 13960208464) (lf 1630403) (lf 1630403)) (node (lf 7852679251) (lf 114362497499206) (lf 7852679251) (lf 7852679251)) (lf 1135014318145765392)) (node (node (lf 319523) (lf 810742498980167724) (lf 319523) (lf 319523)) (node (lf 7584096337) (lf 1062964973599031378) (lf 7584096337) (lf 7584096337)) (node (lf 14020102025499227619388) (lf 990902981849858116) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 107214061338670)) (node (node (lf 33538124849165) (lf 100062001102902) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925349) (lf 14765096972) (lf 1925349) (lf 1925349)) (lf 3522833) (lf 13087211584))) (node (node (node (lf 1140957189) (lf 6346436651858344083484) (lf 1140957189) (lf 1140957189)) (node (lf 33539064487979) (lf 107764957872164) (lf 33539064487979) (lf 33539064487979)) (node (lf 139104396091627) (lf 1044926379994841126) (lf 139104396091627) (lf 139104396091627)) (lf 3457393)) (node (node (lf 3691175955) (lf 810740298346299432) (lf 3691175955) (lf 3691175955)) (node (lf 15637995717) (lf 120959098306610) (lf 15637995717) (lf 15637995717)) (node (lf 68727329415253) (lf 15571058792) (lf 68727329415253) (lf 68727329415253)) (lf 981891931620196380)) (node (node (lf 96218610196615) (lf 1135001672419541036) (lf 96218610196615) (lf 96218610196615)) (node (lf 119860928987282) (lf 294920) (lf 119860928987282) (lf 119860928987282)) (node (lf 1007735) (lf 8707800062571324244042) (lf 1007735) (lf 1007735)) (lf 107214463991860)) (node (node (lf 11142328850567594852366) (lf 131949449314368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7315726437) (lf 990899679556829196) (lf 7315726437) (lf 7315726437)) (lf 3326247) (lf 13087211604)))) (node (node (node (node (lf 1335431) (lf 702640711002193936) (lf 1335431) (lf 1335431)) (node (lf 133603213615283) (lf 107764957872136) (lf 133603213615283) (lf 133603213615283)) (node (lf 16577798375) (lf 491556) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 1140973579) (lf 774704904257503260) (lf 1140973579) (lf 1140973579)) (node (lf 33539064438813) (lf 1004410480183771174) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175194347) (lf 14765408306) (lf 16175194347) (lf 16175194347)) (lf 3506559)) (node (node (lf 1279055281669775386) (lf 92365419708456) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 7315480645) (lf 936856487451033668) (lf 7315480645) (lf 7315480645)) (node (lf 8121147447) (lf 120959432949816) (lf 8121147447) (lf 8121147447)) (lf 92369916461096)) (node (node (lf 57727112224777) (lf 819754094670823476) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003542139035) (lf 4026990600) (lf 138003542139035) (lf 138003542139035)) (lf 8658067569) (lf 1135014320695902262))) (node (node (node (lf 1613957) (lf 6420241635954756255760) (lf 1613957) (lf 1613957)) (node (lf 64324987412517) (lf 1004393985764278284) (lf 64324987412517) (lf 64324987412517)) (node (lf 16175145191) (lf 127550328602660) (lf 16175145191) (lf 16175145191)) (lf 3293523)) (node (node (lf 44531361882121) (lf 85769960554524) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564859) (lf 1098983323848310826) (lf 1564859) (lf 1564859)) (node (lf 132507192107241) (lf 1802300) (lf 132507192107241) (lf 132507192107241)) (lf 927831143100301328)) (node (node (lf 1269903) (lf 9298239969427482083368) (lf 1269903) (lf 1269903)) (node (lf 8781650092566125297862) (lf 1062958376529264710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980599027) (lf 1098989367538040892) (lf 16980599027) (lf 16980599027)) (lf 107213927219244)) (node (node (lf 6862972516324592599178) (lf 98964100251700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1827035) (lf 747674507715854348) (lf 1827035) (lf 1827035)) (lf 3293443) (lf 1135014320964337722))) (node (node (node (lf 5033517067) (lf 79171280175120) (lf 5033517067) (lf 5033517067)) (node (lf 1107989974220161190) (lf 1062972117002059788) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16846250187) (lf 127558113624100) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 1728659) (lf 6641611585233067819048) (lf 1728659) (lf 1728659)) (node (lf 6778691653) (lf 1827036) (lf 6778691653) (lf 6778691653)) (node (lf 16577896691) (lf 115462277578826) (lf 16577896691) (lf 16577896691)) (lf 774708756574732316)) (node (node (lf 1400995) (lf 819749698234925100) (lf 1400995) (lf 1400995)) (node (lf 16174948559) (lf 129757137592428) (lf 16174948559) (lf 16174948559)) (node (lf 139105067245789) (lf 990906280384790596) (lf 139105067245789) (lf 139105067245789)) (lf 95668451147822)) (node (node (lf 11068532857727317475340) (lf 102260219052090) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1925351) (lf 882782497342423052) (lf 1925351) (lf 1925351)) (lf 3490077) (lf 113262784593998))) (node (node (node (lf 3020005381) (lf 6862945485923151052828) (lf 3020005381) (lf 3020005381)) (node (lf 67623924949035) (lf 111063492804644) (lf 67623924949035) (lf 67623924949035)) (node (lf 132507057823917) (lf 1044926379994873894) (lf 132507057823917) (lf 132507057823917)) (lf 3277173)) (node (node (lf 3959660571) (lf 6863008542915004121128) (lf 3959660571) (lf 3959660571)) (node (lf 1712325) (lf 1098983324385181746) (lf 1712325) (lf 1712325)) (node (lf 66528305913909) (lf 134156257230956) (lf 66528305913909) (lf 66528305913909)) (lf 1080971123422527516)) (node (node (lf 127005875364007) (lf 1080958476622889004) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135158341) (lf 14764245000) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105595) (lf 9002956974950468698186) (lf 2105595) (lf 2105595)) (lf 98966986031156)) (node (node (lf 131403384971431) (lf 1080977168320561230) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852564549) (lf 8707773006888699510796) (lf 7852564549) (lf 7852564549)) (lf 3391789) (lf 131954482479190))))) (node (node (node (node (node (lf 155655) (lf 1135026965952036954) (lf 155655) (lf 155655)) (node (lf 1071961176664227982) (lf 122604941836296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15638241477) (lf 990907376138338316) (lf 15638241477) (lf 15638241477)) (lf 3227955)) (node (node (lf 86321394720901) (lf 8855193845887406506012) (lf 86321394720901) (lf 86321394720901)) (node (lf 1126004372998078634) (lf 14765514788) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1080994218402152620) (lf 14765342762) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3539321)) (node (node (lf 12550643867) (lf 819747499211669544) (lf 12550643867) (lf 12550643867)) (node (lf 6107553867) (lf 122608834625592) (lf 6107553867) (lf 6107553867)) (node (lf 112434676543674628493180980) (lf 1098976173398392882) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 878300894658461736)) (node (node (lf 8486322021408760414342) (lf 819750795330633774) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834326425623) (lf 1044928579017981960) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056439) (lf 1044956073788506192) (lf 2056439) (lf 2056439)) (lf 100066497396790))) (node (node (node (lf 1597587) (lf 6420223621556246741008) (lf 1597587) (lf 1597587)) (node (lf 6863008549520194945170) (lf 122609103093768) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577781959) (lf 1802276) (lf 16577781959) (lf 16577781959)) (lf 3293509)) (node (node (lf 9731956875) (lf 810733700471226396) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311925) (lf 1099000915765919782) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943791) (lf 13556596792) (lf 16040943791) (lf 16040943791)) (lf 138551552344099)) (node (node (lf 14832345243) (lf 927833888658145320) (lf 14832345243) (lf 14832345243)) (node (lf 7315529741) (lf 1098986074036666436) (lf 7315529741) (lf 7315529741)) (node (lf 135805928259766) (lf 120960238354488) (lf 135805928259766) (lf 135805928259766)) (lf 819749701120606252)) (node (node (lf 15570641062) (lf 9297996781644673400884) (lf 15570641062) (lf 15570641062)) (node (lf 9224371956382669815962) (lf 120959432949768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034753) (lf 107214866645050))) (node (node (node (lf 11208351879) (lf 774698306382430224) (lf 11208351879) (lf 11208351879)) (node (lf 16443154611) (lf 105012756152332) (lf 16443154611) (lf 16443154611)) (node (lf 1080992019110461608) (lf 127550328635428) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359067)) (node (node (lf 9731948684) (lf 6715389554328785485864) (lf 9731948684) (lf 9731948684)) (node (lf 11806492703664705601568) (lf 778300) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153054011731837160) (lf 111063828348996) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 981891930814890000)) (node (node (lf 2214830097) (lf 6862999537914772619308) (lf 2214830097) (lf 2214830097)) (node (lf 1712209) (lf 1044946177043005514) (lf 1712209) (lf 1712209)) (node (lf 16846315707) (lf 129757136912444) (lf 16846315707) (lf 16846315707)) (lf 1135001675037114412)) (node (node (lf 1417261) (lf 981883681256456244) (lf 1417261) (lf 1417261)) (node (lf 12987084341976450596896) (lf 9395699724) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3211529) (lf 119857706909760))) (node (node (node (lf 11476787339) (lf 927820696129224720) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023607) (lf 1826852) (lf 66524816023607) (lf 66524816023607)) (node (lf 7584194667) (lf 97867675353126) (lf 7584194667) (lf 7584194667)) (lf 3309923)) (node (node (lf 1482899) (lf 783718700582027304) (lf 1482899) (lf 1482899)) (node (lf 12027736546106338197510) (lf 16376127604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577880243) (lf 115462680232016) (lf 16577880243) (lf 16577880243)) (lf 837759151358033948)) (node (node (lf 88255274414891845003001860) (lf 1080958476085624876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50033618231379) (lf 76968229961736) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664527069) (lf 9002956971651933814852) (lf 139104664527069) (lf 139104664527069)) (lf 107214061633582)) (node (node (lf 129753983303820) (lf 113256140750912) (lf 129753983303820) (lf 129753983303820)) (node (lf 1925315) (lf 1062926485121597452) (lf 1925315) (lf 1925315)) (lf 3195173) (lf 1080977173353726030)))) (node (node (node (node (lf 1106053) (lf 138549404860512) (lf 1106053) (lf 1106053)) (node (lf 92484965266054652776169490) (lf 105014769303560) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1892455) (lf 11140382756) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 6346382602072256233604) (lf 6641602571436743295004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35738222026805) (lf 129757338239012) (lf 35738222026805) (lf 35738222026805)) (node (lf 1957999) (lf 990906278639960106) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 12550627467) (lf 8855274917277769089064) (lf 12550627467) (lf 12550627467)) (node (lf 981897982089117834) (lf 107764957872188) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135041812513980596) (lf 114354578489400) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 107213658521640)) (node (node (lf 22542605918217) (lf 95663954755630) (lf 22542605918217) (lf 22542605918217)) (node (lf 12618104422856248573974) (lf 13153894408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023663) (lf 1098999269451268178) (lf 2023663) (lf 2023663)) (lf 981884785264377910))) (node (node (node (lf 2483101701) (lf 756683906530738192) (lf 2483101701) (lf 2483101701)) (node (lf 8929061901273685835922) (lf 14967078920) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66528037642343) (lf 97860293378084) (lf 66528037642343) (lf 66528037642343)) (lf 3342663)) (node (node (lf 11745222795) (lf 837755296893321244) (lf 11745222795) (lf 11745222795)) (node (lf 68723570810925) (lf 860285396771553322) (lf 68723570810925) (lf 68723570810925)) (node (lf 8855513644349823500462) (lf 15570108472) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 783715955024183312)) (node (node (lf 270363) (lf 92367030485032) (lf 270363) (lf 270363)) (node (lf 1495254455284170764) (lf 936857586962661446) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 13872528070710259515448) (lf 909834881834975292) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107213926957100)) (node (node (lf 32438747504683) (lf 98962489475124) (lf 32438747504683) (lf 32438747504683)) (node (lf 138553297944732) (lf 1062963868517138440) (lf 138553297944732) (lf 138553297944732)) (lf 17249050865) (lf 102265520914490))) (node (node (node (lf 9740061023700435124228) (lf 9297933711458680799248) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 65424767508519) (lf 1004410478438940684) (lf 65424767508519) (lf 65424767508519)) (node (lf 7181262891) (lf 120959432949796) (lf 7181262891) (lf 7181262891)) (lf 3539291)) (node (node (lf 13959831692) (lf 774711500521963560) (lf 13959831692) (lf 13959831692)) (node (lf 581699) (lf 14966898758) (lf 581699) (lf 581699)) (node (lf 1153054011597586640) (lf 127556503011396) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 1080971122617221136)) (node (node (lf 6509830161) (lf 8043591158634331406380) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192783) (lf 1044949475577888848) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072701) (lf 9002902928456405270596) (lf 2072701) (lf 2072701)) (lf 95668450885678)) (node (node (lf 33538124898317) (lf 1080962874669400116) (lf 33538124898317) (lf 33538124898317)) (node (lf 942187) (lf 111060070252556) (lf 942187) (lf 942187)) (lf 3408145) (lf 131952334995520))) (node (node (node (lf 13624500363) (lf 1134986279256850448) (lf 13624500363) (lf 13624500363)) (node (lf 66524279119913) (lf 14965735460) (lf 66524279119913) (lf 66524279119913)) (node (lf 68727060930605) (lf 14765309990) (lf 68727060930605) (lf 68727060930605)) (lf 3309929)) (node (node (lf 1482885) (lf 810740296198815784) (lf 1482885) (lf 1482885)) (node (lf 1035941177349128326) (lf 1004410480989077554) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224480056519836713138) (lf 134154378182736) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 927848736091652124)) (node (node (lf 88859811084653856798556166) (lf 8855364991469339918380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020456222074355730) (lf 882782497342062600) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1139548161054703836) (lf 990906280519008326) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 98966985769012)) (node (node (lf 25841409253391) (lf 131948912312384) (lf 25841409253391) (lf 25841409253391)) (node (lf 1597603) (lf 1098955282677465100) (lf 1597603) (lf 1597603)) (lf 3162407) (lf 119859854393428)))) (node (node (node (node (lf 1597573) (lf 138551552344184) (lf 1597573) (lf 1597573)) (node (lf 102816619602099) (lf 122607492284424) (lf 102816619602099) (lf 102816619602099)) (node (lf 7986798663) (lf 936842186350477348) (lf 7986798663) (lf 7986798663)) (lf 3408193)) (node (node (lf 774704907278172292) (lf 7600833263271384809500) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33539064504365) (lf 14966636582) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449960527) (lf 107764085456946) (lf 7449960527) (lf 7449960527)) (lf 3359103)) (node (node (lf 1286173) (lf 92364614402088) (lf 1286173) (lf 1286173)) (node (lf 5436432453) (lf 129757338239036) (lf 5436432453) (lf 5436432453)) (node (lf 138554908639412) (lf 134148203708472) (lf 138554908639412) (lf 138554908639412)) (lf 981891932425502760)) (node (node (lf 57727112241161) (lf 6863008549512073887796) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510733439179) (lf 15570108424) (lf 121510733439179) (lf 121510733439179)) (lf 9445859000902036996286) (lf 1080963977066709046))) (node (node (node (lf 4630814725) (lf 8855193839290336739344) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864371) (lf 134153237331976) (lf 64325255864371) (lf 64325255864371)) (node (lf 13282196222757368004648) (lf 4026990628) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359055)) (node (node (lf 13892968591) (lf 9297996768450533867548) (lf 13892968591) (lf 13892968591)) (node (lf 516155) (lf 909832139498405930) (lf 516155) (lf 516155)) (node (lf 13577380161132323242064) (lf 13288128572) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 878304191582781456)) (node (node (lf 221199) (lf 92367030583336) (lf 221199) (lf 221199)) (node (lf 100949364644900102929465358) (lf 120959568175174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389615675) (lf 1098986069003108412) (lf 8389615675) (lf 8389615675)) (lf 981879287706239020)) (node (node (lf 102815948431499) (lf 8855364995867386429492) (lf 102815948431499) (lf 102815948431499)) (node (lf 778331) (lf 9395535884) (lf 778331) (lf 778331)) (lf 3195139) (lf 102265521111098))) (node (node (node (lf 1188972292932182022) (lf 8855247882485865283600) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 104465887019174) (lf 945860934504169484) (lf 104465887019174) (lf 104465887019174)) (node (lf 15906726059) (lf 120960238354468) (lf 15906726059) (lf 15906726059)) (lf 3440993)) (node (node (lf 10109185075051814371347) (lf 8855211866882985787432) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1663171) (lf 14094426194) (lf 1663171) (lf 1663171)) (node (lf 7852679219) (lf 14765572166) (lf 7852679219) (lf 7852679219)) (lf 756694358065217564)) (node (node (lf 352291) (lf 9297969755648862617644) (lf 352291) (lf 352291)) (node (lf 6510223377) (lf 1062972121699680338) (lf 6510223377) (lf 6510223377)) (node (lf 14020102025499227553852) (lf 8707773037675025088580) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 107214061355054)) (node (node (lf 59927477723173) (lf 100063611715638) (lf 59927477723173) (lf 59927477723173)) (node (lf 1990885) (lf 127552744914956) (lf 1990885) (lf 1990885)) (lf 3358995) (lf 138549404860480))) (node (node (node (lf 24740957921293) (lf 6420223628153316507676) (lf 24740957921293) (lf 24740957921293)) (node (lf 67624059232307) (lf 122608700391460) (lf 67624059232307) (lf 67624059232307)) (node (lf 132507057873069) (lf 891803990382575654) (lf 132507057873069) (lf 132507057873069)) (lf 3482023)) (node (node (lf 5838659603) (lf 8855247895680004816936) (lf 5838659603) (lf 5838659603)) (node (lf 1712327) (lf 1044940128856637490) (lf 1712327) (lf 1712327)) (node (lf 68727597867093) (lf 15839494252) (lf 68727597867093) (lf 68727597867093)) (lf 89620667432988)) (node (node (lf 100616656707719) (lf 1080958476085805100) (lf 100616656707719) (lf 100616656707719)) (node (lf 133055068520594) (lf 4026826760) (lf 133055068520594) (lf 133055068520594)) (node (lf 1007727) (lf 990907380299087946) (lf 1007727) (lf 1007727)) (lf 107214464008244)) (node (node (lf 11142328850567594819598) (lf 1080977167783559246) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7047258181) (lf 8707745985290935238668) (lf 7047258181) (lf 7047258181)) (lf 3162411) (lf 138551552344148)))) (node (node (node (node (lf 1597575) (lf 702640713149677584) (lf 1597575) (lf 1597575)) (node (lf 133602810945683) (lf 122608700391432) (lf 133602810945683) (lf 133602810945683)) (node (lf 15638257863) (lf 13153894436) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 1140973575) (lf 8855211860285916020764) (lf 1140973575) (lf 1140973575)) (node (lf 68723570860077) (lf 1004411579695415334) (lf 68723570860077) (lf 68723570860077)) (node (lf 16175194343) (lf 129754318340146) (lf 16175194343) (lf 16175194343)) (lf 107212852977692)) (node (node (lf 10478020867438799962124) (lf 1080956277062369320) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5033730061) (lf 1004418178778546244) (lf 5033730061) (lf 5033730061)) (node (lf 7986896951) (lf 1062957271447273528) (lf 7986896951) (lf 7986896951)) (lf 1134999476013858856)) (node (node (lf 57728185999369) (lf 837768491032854580) (lf 57728185999369) (lf 57728185999369)) (node (lf 9224371956933029675210) (lf 14764408840) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067553) (lf 102265520652346))) (node (node (node (lf 1105927) (lf 6641602564839673528336) (lf 1105927) (lf 1105927)) (node (lf 33538930286629) (lf 860280996711710732) (lf 33538930286629) (lf 33538930286629)) (node (lf 15638257833) (lf 134148203675684) (lf 15638257833) (lf 15638257833)) (lf 3424597)) (node (node (lf 10035389081661512728588) (lf 1134992876326354972) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1564855) (lf 12819251250) (lf 1564855) (lf 1564855)) (node (lf 132507192107217) (lf 15570108476) (lf 132507192107217) (lf 132507192107217)) (lf 927848735286345744)) (node (node (lf 1564827) (lf 1134999473396580392) (lf 1564827) (lf 1564827)) (node (lf 8191291231262545068174) (lf 1062972120894373958) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980599019) (lf 120960238354492) (lf 16980599019) (lf 16980599019)) (lf 1080958479508570156)) (node (node (lf 8633913991695816810658) (lf 1135006070466052148) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1827023) (lf 990883186882166796) (lf 1827023) (lf 1827023)) (lf 3350935) (lf 113260637044800))) (node (node (node (lf 9597722763) (lf 1080943082922835984) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558581) (lf 1098983321835044876) (lf 35737953558581) (lf 35737953558581)) (node (lf 16846250155) (lf 129757136912420) (lf 16846250155) (lf 16846250155)) (lf 3539297)) (node (node (lf 12013756563) (lf 6715398561528040243240) (lf 12013756563) (lf 12013756563)) (node (lf 5704818693) (lf 15570821224) (lf 5704818693) (lf 5704818693)) (node (lf 16846332147) (lf 14765604938) (lf 16846332147) (lf 16846332147)) (lf 774704902311346204)) (node (node (lf 1466531) (lf 837764092986343468) (lf 1466531) (lf 1466531)) (node (lf 14027448465) (lf 1062977068226936936) (lf 14027448465) (lf 14027448465)) (node (lf 139105067180253) (lf 8707800059272789360708) (lf 139105067180253) (lf 139105067180253)) (lf 107214061436974)) (node (node (lf 130303739125901) (lf 1080966172667019322) (lf 130303739125901) (lf 130303739125901)) (node (lf 1990887) (lf 909804095509299212) (lf 1990887) (lf 1990887)) (lf 3522845) (lf 981897981551394894))) (node (node (node (lf 3020136461) (lf 756690503600504860) (lf 3020136461) (lf 3020136461)) (node (lf 94905178124558541550600218) (lf 122609103093796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139104396091565) (lf 11408998442) (lf 139104396091565) (lf 139104396091565)) (lf 3309941)) (node (node (lf 6107144219) (lf 819747495453573160) (lf 6107144219) (lf 6107144219)) (node (lf 1908933) (lf 12818284600) (lf 1908933) (lf 1908933)) (node (lf 68727329300565) (lf 97860561862706) (lf 68727329300565) (lf 68727329300565)) (lf 107212853674012)) (node (node (lf 127005875298439) (lf 9298239971626505338924) (lf 127005875298439) (lf 127005875298439)) (node (lf 186922681647172) (lf 765703198936973320) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105591) (lf 1062970471895367754) (lf 2105591) (lf 2105591)) (lf 1080962877555081268)) (node (node (lf 131403384938639) (lf 9298239990318203011150) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852564517) (lf 9002920912068589207564) (lf 7852564517) (lf 7852564517)) (lf 3359023) (lf 138551552344150))))))
set_option maxRecDepth 524288 in
private def p22559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8261608208868b0efc1a241bd82ba06f20e0c15d038106fe0ae81be873f0ef41cf431585ae0c52187c2d7061d0c3616b830c867f0efc19f433d877e0cf21a1c3bf0685096e15f825a84bb0afc12e437385b20dca146c2bd05190a1e15e8286850b0af4142418782b6061a0c1c15b030506260ad8188838705740e1422782be089a115c15f04550dd616c83748303056c0c04259857e0962117c15f045d08a60af8228845b057c11641c582ba0712177c2d505dd0c4616b831086270b5c189437985b20de21d3c3bd074d0e8e1de83a287430ef41d043a5877a0e92683c2d71a0d382616a8e2e9c070b647014df382ba37ca1f7c3ef1c1138f601e8daa9c77128c2664e39819a011c0c24e378946131a71ac0ab06c60332719c5050cff0b842e8867e85c7102c1714e3188ea11ec1f84db5822236d20ffc59703fe0512717c04b08560bba716c0b3015e00a2170c2cd05c138ae1f0801f030938a61da85ad0789389e1498e0a86ef0b641bb4e258552382a711c2c1015636da710c149052603f408e41318b4a0ee470e83670c8e192434c868f0ca6190c1e281310719387e0a5865f023a177e30f85de9c1705447054e1d820214ec1b383929c37150c14343c9876a0f2270cc49f093a0fc212bc2bf04ad385e0a58e15876a16941e2852d1c27195c341c6850d0538461da814b07891c2e36c870f0e361c2c1498e0a9c1f10842234bff863a0ca45ff437789da0dda4b1c9e10dfd22d64b188bd116a0a444504e0d8b5e11fc2b4437781c60dda705c3b50b5a0f146eb85c093c31f5414987b892c727844b4829312c538261f0801f030d0a2615e82889c0f08bc01481bb1c0b043c1454e03877a0dca700c429084a165a109c1590425278614e82a913c137fe0ed8bb69bfb0b6406e83769bf7150c1444df985b20dda337c66f0b9319442e445bf82b610840c144d9814207da20cc41909b2094c1e881710b7e19a2145c2bd051537de15e8543051537d6083812c9be7118403781c2981b166c27c8554840f0b041034bb587ee10da5d8c203095712ac25383f0974f055c02d81b08d032fec5fa831d181919961fb82e08c4f0c9418d8d548bff2e2c05e8bc68bf716742aa45f9863e35aa2f9c2bd09be138c143405d82ae01740d845d18ca2189a2e1cbb1176a0df45d3451f8856170a07ac35b029e16a41da84950576028413986530cb21a6433b85e10bfe1a5c2e886751be207dc05f80c1096e12e40d684130086016c016844d07ea06c42fd85f90ca21a042de86650be600341e8817101ea147c09d857b01f614cc1454df1892a0aec05081f4858f167c15a815105560b1a6f7c5a105890f1e1da85a906b60f1a6f6c0850ae2011c0144deb85aa0efc17746038d12180a064c0ad01910dee071837a8c47171c3114dd5856a3752024c2d5009202dc1774de98052088c12c4de780ca0c3a6f2c6151bc71a642ff4d75876a0f1c08d8d5f8caa176e34785da8a7f14fc29e83f09aa302ac0664099984631b40c78b92812b02540088098830b056c0c24c0580ca0c422e1c15b0b852fe6676831d19b52ebe5d78d5f17e635425d7cbaf063e0c746024baf9aea0ca45fc4ba9974a2ebc18e8ba89bc303fc1ca4bf386420c745f94ddf892a12e21a0c3bf016e0d026eec0650625376e2018455090d37661da81511baa0f1c6ebc61b0cb7197432d4dd582a20b226e9c03901b200a26e8c2bd0a9612742cb4dcf87f2059a6e6c18f1b9705946e4c0530d17179c2e3c68b0b8d371e25184ca9b8b011402a4dc382a61794310866b02ce0b8427e84369b83150c2cb4dbf833a05926dec153048a07240b4408f8ae2023a2ddc5bb0cfa141a6ddc4eb0a9a08b26dcc4a1099536de25182069b6b15041d144cf85ae36d2264c4c90b02133a6dac46100de0c426d7c3f1095e137c2cb40d981b205122f7cdaf0bdd0d062568340840b0b041024db3877e12b41a24571824a05122b7c56f0afa15c2691c15f048e348a2fac3bf068116fe2df85f48c5715ec25c86970d3219ca2dac5b50c5536c63158daf8d1219aa31ac6770c6936ae1698daa8bef1a242fb466d88220b9a2dcc5b90cd936b616982e28c1316ec304462d8b7218b22f8c68b0be136ae20682e284030b041004da98d1217ba303c6070d0217e26d3c0dd01e5030e0618da58cb2123633b85d0891312341ea84889b47150408483a293af028406049078996100c26645c38096061a2e0c2b5058d145e24a83550b520edc050814f078e194c32c85c30b82191c2e88675072a02fc19084b68a23145c1eb851084c30984136825f04d6241a130cda313ae09844904da384c609bc47f4da1978607646454d35976e30ac0e98c149a47036c271822a9a33347418f8d209a0f041408483129a03340469183291a313406190831f1a3d312616b82d3189234ec1948d2e98930c8418f8d34986b16142c18127028930be09e812c82cb054c0b24237985e08dc61f4c339a0230d4119823f186530d66828235188508de11b8c49046a341a617cc2f048208cc11f8c349863368c120823f185908de11b82431861340e60e823d192930fe6d08c2f987e08ec1228c2e987f30fc11c8d029b47306c1228cb29b4330dc67f823d1a2d34066808c390472343a6cfc5850b06367602381449b3700ec1714d99807203ca6cbc1d103ae30526cac1510589) (q (ReplayFast.packedGroup 6 0x11fc0f54e0780e2216476180a1139a3abc01589b10b5a0f2432c848d0182194c31b8de30d1a394c14a89a5020e07ac2618e070a9a0a2c0d681f30356064c47c4e0790b202844e48eb1138b0c1c4dec49b066d15c62a382890923139c2cb40c3893607d2015c9cd10b23b0c4e78e1d138a15c44aa8365095a02dc10281ad137a018c049802b08e216a41e380c30caa19642fe86330ce2077419784b7096a0674200849102ce3b145da49bd939e25542388ec317b2115c243840301862f5c5db819d035623e22b8c9c510b23b0c70e82c1139a273c7578e0713a20d941df80b71d5226944de857117a9381e4e689cf10b23b0c70e8eaf06ca02dc7548e071349271642c89c51d9301ec4aa41d383a612da4e2c8591d8638744e789cd1d5e0d9425680b71cee269470389d1136226f403a81c70b520f1c34686590ce2271425b84b50922309c0cd83f902c23b1e21b8ec58b72179a4e2c465065215bc71e8ccc937b0ea41e389bd1392194c32389c49c0f11b429b8e07052a26c2754c1071d513b0e0a689b09c3b38744c24ec1999a0c7c66f445f88be071270ec9cf10b202844e6867b1bcb02fc2468659078d19ee4d885a9092a01c470e89551bca12dc339867b1bc618746f881cf1cad37960ed81d31cae37946f84e1d8b520f2424a86530cb2378c3388df1096e06b470e4ebf814212542ea4ebd836639dc09e8df69d7703f4149811e9d730ab42d085c09d5f22a44e6885900f2051c75789b10b5a0f2432c848d1d6e261425181470b5a0f2432c848d1d6e261472980bf05520a4c04d89551cee269275bc0a1017d3ad632983c29d67028c758c35d13713abe45489cd10b201e40a389cf06ca0f1c32c848d13623a0405f82a90526026c0508955134a26142568e769d5b167c1e44eab8cb219c424686531bc6028424a8ddf09b2065c0604ea9836639dc753c58905153a9629b827e9d47115c0df4ea182a23a7e2d683c89d3b16842e08e9b8aae19a430b4e5b829a01ec72d4e9981d63a5e07280289c0f16a470383c69d2b080410384a703853a4e07e811f0bb619541e14e918bda18a2747cde30b993a3629d830707293a2e04480ce9d1315341d34e87888a1332742c47d07e13a0e044808300510e3e29080f9071d3a061ad8e529cff028472d4e7d8072024272dc5c11cb602fa73dc0a9019939e60558e7783660812309c46d0b3a03fc29a83070aae184c1ca4e758aae39ce2ef86949ce326e42228dc29cdf111426449c58d122712736c0ad019939ae2cf84731cd3381c1e44e67884206121d2c1090749399624983368c27184c3494e63829e124c730ce45096d12ee089854d074912d625d85730969397e0a48e5d8b56170272dc5d30c35396605582049caf16b42e04d5f9abe047a300c3c90cb6180272ac0ab1c81394e2d685c11ca3375c1e44e4f81fa047a726cccd064a2f52725c3231795392608f8d5f0791391e30e867a9c8b19e41e4464d8c9a03044c2809b014606cc10284ad137119e632d86789c8702ac0d98e418946081271fc4ad040938ce24d81f69c5f01c470ec46503c9381e2ab8dff8cd219526f7c197185137b630d865b1c5137a66588ca306522f1a6f0c6610ca53766177830281870d6c06183c6827704ec33145d5817e12dc2ea867a9b9f12841a14dcd87fa38ca33bc5350ced370e25084cc9b7b307c1fe8c2c9b2b0d8c2644d758946080a308c6110cbd2fce07184ed04592ec6007801b01e503d615e80f493af057c703469d807237b234dc3fd1b8507fe16081fe811f00e40474419857e37a2098c51b026105560aa84188d330b045d84697829635d2347c02f1b991a3615a8dd88d130edc70e45f9864217e2332c0310cc91a160eb8dfe89b30aec26c467d856a37ba33bc3b71bc119b6167866c8ceb0ffc6de465d82a6373a328c31917e5083e0ac820e82c3054c0b042c9856a0b220fac2bb03e906c60ab81b08c9b05344eb42e9859e0ba20b8c15502e105be0aa816e83ef0aec0fb41f3857607ca0fcc2bb03f1059e0a9816682c7054c0b1416982a605a210ac159042908460ac82108c3f0ad46ca42c5856a0b12161c2b505850b9e16782e686df0b441b74395876e0e5219bc3bb066d187630f861c8c23187c30845d58c3e175209dc65d0275177632e85dc8c27197432645d38cba174a2f6c6130bd9172e30985ca801b1944006463d8ca218f2338c6770ce918ee33b863a8c7f1a1431f46458d0a1912334c68f0d19192634786488c671a3c319460f8d1e183a2fec68f0bf9198634c86608b7b1a642de40d78d32035a323c6990c8d190634c86408c6f1a6431b460d8d321832333c6710cf9178e34485e28b671a242d9457b8d3615ea331c69d0af5198634b857a87a3198c1e845e38cc20f422f0c66907a1175e33383d08277178c09d45bd8bc204ea06bc5d701ad00362de800c8b6f16dc00645b38b66003201ec03d1b5909fe15b827e87270edc1c9438987720e221c6c3b907190e2e1dc838a871f0ee41c7433587760cd219cc3bb06710f161da83c487830ed41e043c3876a0f0a171c2d305c536d61de8db49c5305447144e1b857a386a6cdc2d31b3537ee15e8dfa878f053c1e34dd58b5a375202ec44f00b9379e16b8de686f713b41bd4ddd85ae37726ddc15f1b75301616b8c049b6f0b046db4da38752368a101c2c10405) (ReplayFast.packedGroup 6 0x2cbe20882cf1e792cae2ca8143165e2cf417e834306220c645954f3d8b6a178c336844f089a0cc41888b4882c728dc5198a21146228245078a15089a0b3c2088153039a135c11e85e30bca058a79dc3df045d3b1e1fc8ec70cb9145e080853b0a2d3ce61ff823d02cd3cde34580549e6b1a2c0b24b2f85fa2cba579cdf915e53cce15f82c11e6310ac02581889e5f0afc160830d061e3cb61ee8f2b803206226eec4551bb93ca600c80909e4f272408e4f25881a366a002c2bd057e038c276822e8007000c00281b10c0e0852791c2bd05823c62790c2bd05823a8a78fc4050a253c760958d989e37159c2884f1980c606f278bc411008a0ba278ac41117693c4e27083729e23125425b4dcf86c2373a787c2a70cf93c3615b85370cc13c2e0ae815b04053c261b383071aed124627584909e0f14dc2ab467b805238b433d4f0580f2051c08f49bd814a26f2781c57f0b1e131a757c14f01463abc1e44f0180aa3bfe34581669dfb044c2a683a29ce7167c7394efb814e02a40144ef9860e0d246b94d9f8b02367c1034601829e0d443004ef7833230a277ac40105c115666ff85588f0b0a843c24ef3971632bc0ce8c1a9ba7018c0ae8dd29de30c040d54d5f9abe0f1270acbc703b2306a6bfc4f71c2928066f9815d074e01ac08681c307ce00a2340c51b0a5d17e634085f91aaa0ca46bf40e181c205124fcc12d1bea04140e1486d801e006404b486793f221b41a4886693f30d5c1a689f893fb0af40838144920f041c145454b8afa151c2a5890707e121c67788a0110e20d444fe4ef19de20d6c1a989f89de321b41a788669ddf12b405b83429ddb072c5324e57983a2f240e58c7e8c1f08c473a823684ff06bc148853b0202395c13f860f0c2d3bae031845703813ba60a88e569dcf041c6fd4ee589c6144a326c1470b3a01e432646738cc219ca771cda5017d3b860838ecc91f316a40a788f89dbf02cc0bd82069dbb102428749cd895a273276dc2f706893b660a583551d593b5e29a85569da73aac07a4dbb8b0e36ec12c4eaf866e3a5e31d86589ceb036c1134e73878a37fc2aa4e698b3e39a271fce2d040d273e16c82d70741273605b820686830d046f980c8937339cc08f48a982d613623c2c0fd0a6e39d408f47839ce6155233dc1b504090bb60b9825a819302dc71f402b80560d1c45489cf0f0a1e0c33d89cd137202b4250834305da032404080871d2d273601583491399273e0158ed3139d274601d82e28ae30af42b849b19bfe0f12454c8a91399255609e80cc9153274476b89cf0b5e26c4454802b068e0d244dc84a11d5e0aa442c89549daf00ac769c355139927464e888a913620ab44e68eaf9c1626c26fbc47f0129216623f84ca8cf7216433d89cc934b0bb419f467b86ae00aa0fbc1511ca500ae0fb8eaf005632ec769895513620aac14889d1134a041c6fb80cf010219ec76acd5103813b4e0fb8eaf0056022c0674ec382260a22757c1f71d5e3b4c76188a913620a4c4d285430056033409e8d9901b60a225fccbf919913b4e0fb802b019d3b3e1ea83e50a253b0e45489d1005632ec15689b09d5f00ac65d4c91982e075c6484e9f87923a466d28eb69ce3192432a4e078b82047c4e4c5dd0c35180605180be83ef00ac0fb89551362216465d82a911520a444d28107055627446fb860100c600e404949859d220b8247cc4930146175233dc45719da075c61146018056255403d8bd083ef21640fb8601139919362368ebe8c0318040388ec30056381c6744601939a00ac65d89b10c02261475789a5052a274425389cf005633a41e383a90ca62724323853b02023a341ca89b9060a0d02300c9b10b5a00ac5e88ec3014219ec4e7864d0b5e11fc26581e7091e06b430081f48c9b00ac5e88ec30cf6273c4d885ad1976274414a89a507921a3432986590c6e12343268e7111f206646114e7180562f44737847d1d3e0284015803d19920c7c4de8e709d3f13040d544a78b5e11fc6e341f7915226c40158cbb055a0a4c4e889a503ee26140d98df7027a044c08782051392129c256831513720c1c66d41f790b226c40fb80711d863adc24686591d3e27320fbc02b115201e45e8402b80560d8c0fb4ecd836637da752c1ad1c8b03f475241f7939a07dc0a889b083ef00ac4e789cd0b5207dc4aa84711c8a3b320fbc02b139e273476788a91362022c0fb89851d9302ac06341038206041401441f780563b2424a85a907921a3432986591bc619c40fb84b89d9f26c42d483c91ca6194c32c82930552378c33889a512aa16a40158ecf130a39e40d9848f096e3b4623281e29d9f26c42d4868d0056125425c81f71d93029476441f7885a07dc0b58195035223e2766c4b709263b261af89b89d4b0a8475246398c9218e2339c673096d3ace0838df683a7125405086530cb2378c24686711be2074c05f4eb18afe161c2b64e5b8b420aac72d4eaf83660782703c9b10b5a04a41e48659091a02fc75b809b014626144dc82c1077e0512015ce07139a00ac4d885ad10b23b0c1e48659091a3acc05f4e0790b2381c7644e1d835e31fa703c0711d5e00ac4d888591d86381c4c284a31d6230bc73b89a51c3a0a5465e4eb180e227344d88e531d623872765c31f19a13ac64d8854f052a269408381b3051615341d54e0780e200ac7038e1d93a2))) (q (ReplayFast.packedGroup 6 0x1a1e14a89488cff187434345e18cfe141a002ca65000a0fcc20083ff07f62c9c59284e30bc22c8251bc01300420242512c043031e3c02002cac9057e0af473a82311a4600145128ae706fa2b5a512c03714c628660b1818d031e2862282c52b0a09286e0ec8164942b014c3378434800709d40014a09947e2be45294229882210d2113c4e11bf1058e54a816304522b045648227006e00c45044227844e29922e8c4c31bb5089e2e88231047e08d41138aea8ba3100415f82c10842062401f85bf03161742507c12b012119d601b898502c919b61fe82430ccb00dc53145d182ce17ac2e480551421143e0f581e108ae0712227c3dd09150e5e15e82bf058206fc79681bc8453058c114839707f20fdc53a439796461004545422984522b7a166c3dd090508a654a816314ca143c1148397144a29a41668037089e059c2f585e70b9217442dc8a110cca0df401b84f11e6619b42088b33000a0922336cbb50a563714582444f806e0b340a982bd057e0b040c5819d0302060c5028aaf00320f7450a81c509ae283c33a85e50b6a178c227866c8ceb0af416081c5141e19d450d4a2d94e20922512ca9502c629941148a25057e0b040c5819d030628dc1e983df0a1a159c5164a25944a29a253cc4090a1a0f942414a6982c62b22512ca9502c608a47998a691682289459b4a69952a058c114839714ca00dc0b385eb0b9237145344a71857a0afc5154a69946e28945164a33896210d24ecc26513b128c622a8c04944b102415f82c10ace14341ef81ab0305287620485e18ace1432287ca6504520e5c79985e10a1e2cec5a08f33005614ac582450f8a1e287456f4621806e18840b34a1d806e00ac50e80451449287651b852b1431143e591850f143917865648229072e2acc5198a310bc2066c50c4a3394663c6c5ad4a33808a00dc512c19d1e011a6e133802a8bc32abc01b82cd0812054c2c6813f057e0b040b385e50b6a1444289856707be13441f284e10312178c1d1803f00320b9c18983091449143e0ce802f008a3c02234c3e50a1d0e5e1cb8231044e29a4536823314e10e5e1188469072e08e411a8afe872f089c57e85110ace2bd2114c229072e2994234c231044e08f455f4397959208a42348ab315be17845468397146518862f385b91e290e5e01b841109ae05641668045033a2cac55e85b50bc60b84173837d06620c245ae8b5516920e5c79745e195be299426b82bd057e0b0434d818b033a06040c185e100320f7422681c5141d11a6114846915162bdc01b8005140a2d4c0c58a7c88d30b34799862114f22bc459e8153006e00145028b33031613541be81670bca17ac2f485d10cce19942838aaf08d2178a310cabf000a28140c58621151a2d5401b8a7d86fa298e4c281668c4328140c58005057a0afc160869b150a13541be8a7d059a0af415f82c1007e006400d822f14120f9433281c50c42298c0ab8b2e940b0af415f82c10302060c00d8f3a8d3700dc0a98411059a059c34d85eb0bce17442dc82e11e2a10d427984670bc508a679982bd057e0b04502822904622afc543801b045e0f7c2718183164e2d0451b8a91031600c455ccab502cd2a1e55f82bd057e0b0453ec18907be28ae06d822e84532afc113c2bd057e0b04114822707be006c0c44a05940a2b7a510c0630389281653e8a6515922b8c18e8ad115f228142268aa8940b0c7456885e109a2136c15f82c114560ca45168ab91409178618e8037059a2abc0ac82bd07a2178431685ed0cda062c32e8165046a071c0e68a871be62ac2336cf33057e0b040c08183007e00641ee8a21144a0c44198866c955f3ccc2088a20950f163415e8595057e0b040e38a8707ba118c0c4801903792a1e15e82c1038e07340df8aa894fb056479982bd057e0b04557818b033a06040c18a7514f22a3401f801907ba0f7c20782cd038a298c226831d14fa0c44198866d0c5a2a1c1e84aaf955e2ace7998acc955f2acc53a8a8d063a29f420882cf02b22be4531844d155e175c2688a8789b62a1415f82c106522a1c51c8ab9872e01941bc831300360f740c44aaf806201145574ab580622d1a559c411008a3ccc2ca8143005e2acc5928b0f157217942f585e7156a16d42e485b915f219b40298435068a02ec258835306ca2c72587c65d04722c3a55ec02f008a18a42e58054956700bc55e8b15168e19740b28239039a2aca5a3c0451e6d2c5601780451e6e197411c8b14965700bc02285c500a92af620882cf02b20af415f82c1157a2be45a4831f14b63c8c03181c7038a059422483dd07ca17940c485e30036136c6fc8b5495f30af41608af388c201bc0e24abd86520c7455e806300de294a55ec2bd058207142308ad0957301140e68ab79e6e0592557c5c900a9058e54a8f33057a0afc160803d07a60fcc1ea83d7080e103420581830312062c01f8019003607141178163155e2d045b08afd15222d8c55e82cf08220564017844d039a05942f285e309b637e45ac4aaf857a0afc11782c1038a2adc5788a6915ee2abc57c82cf0822054c017844d039a05942f285e309aa2bca55bc59502862cac55b8b5f05fa0d0c5a7831106322d1a55bc2cf09ae056415e82c1038a104479e85b50bc62cbc3368ab90662112c1888ab69e7b179433584351e7a2a3417e84b315013cf6017823d0cb9) (q (ReplayFast.packedGroup 6 0x21d415688ca8d3b056c34e43cf89b60f3a33dcf0b0cf5152e2c4854a88330fac20c400b800a002a53ac23d14e92a8e1a88eae8c430fdc31048f986a623e2326c3590c992a860a68e7e942f106c50b414181be05022e5c14f0b95160e1fc8582943700cc50d4a85857a2a1254fc0b31b3d271605289c4953b04047464a9b829a3ada54cc14f1d012a5e1548e5e951f00bc5924a8d89422a32504c03714112a260a48eb894ff052c756461f8b5a187a537c1df1dd5299e0568dce94c30ef46d14a5194a229843dd82930e01298614a82ad0dcd29463cf87d705421baa526ce950379292e06c80f2947b106c20e8596946b06cc54a4a3387923a5c19c45598b5211b42ac8ed8944f04241d14a1788a2100c1f84a0b82ee096a503c19f1ded0cd605183510669270605481448ef3058c0c8818d1615002e0058a4c8283050409f849104591a361df80ad02891a060ad82d5085614fa314cd33063a34e2302c46100de0ea418944a5894a0fc22e5c0a106b63792282c5ad0d19112e03181c28893085c12b436981fe0b3a18ac6891ce20f0a174c14b02390b3e0a5811e8427052475d41598b4a1a020a9c1df012500260048e3d1595002621680091586054c0cd803d1475054e561800914460fdc216803d1476292c0a98037047e2ae20a9c42d007a281a004c00914a22b62004ca23085a00241098a8f161a066c0a9823f162d054e1fb842d04262a3c01b81670bd617246e28a3480130024561819b14cd0026511800907ee0564332815307ee0b8431485cb1b8a282a0acc15907ee00dc17086290b96371450940099446054c00481590c0a08c401c812b141a17da0acc231007229bc544812b14e603cc11980db14d5054e0188037141500261fb82cf079a0ef418a84490b6a0da42f1800902a605641748a6b06ce091c3bc4369879a0ef41b4836d09b60ba44e08045048e285a224c3bd0bca059c2828a88862b0fdc224844b062a29fc0b38ab5144d28be1aa834b124d288e1df8acf1c122a5a506c0db01e5162e5198364879b104420983cd0b220efc530858b154e28bc11a8a0d1c12096c6918a98941b0f342088a2f047e2c422c5c3cd048628ba2c1c19d02cd141609583ac881f0efc5518e0916690f361e6841308222a742c58583085a00f451e80db048e00e4079812b0a22084c2b643cd882610445308a0d033e2a7457883cb081e10b4553852b007a28f4517802f02ce2a6c2f585e9154a172433389d114460f34590837d16690f361e583cd0a092a762c882590826104453083cb081e10b4517819b141a00bc0b385eb0b92288c54f8055007e06ac0c34a239bd600fc02a4a0d877e288c7048a0c953710441e581670bce16e421d84b315362c8417982fd16612a6e1de83bf063a379c5504a61877e2c1c7048a9a947b0efc51e4a4387ca0f5c2454a2f877e2982109c21314cd287e03181c08427084c57e8605961208fc58945f78bee08d411f8aec8bef2c0411c8ae88be3172c3174213807a0ef41098a43145e377457e8b45062e0bdc5a64213943e17dc5708e3d07f20dd42c88b21163e2a7412d8b031a462bbc26d80d5049a084c30286090be217a40b8800102cd287e1df8e09145e17dc71e8b1b15c2287c01783f902ce17ac2e48dc5143d28be2fb8ae107f200dc0b385eb0b922bf459c8dc5145d17de570819b15850c561de83bf00ca0c521bcc12b077a0eb201ecad3156600f45478ad315c22b94556803d154a17dc1bc8b56954b0efc2098411154917de57d8af915760fe40a983bd077e17dc224830c95f72be455d80330bca2c9451a45f785a217dc2f18ba709b613541398afb161e2d92347c0430d1d00f656983bd077e0c341ea8329007a2b2a556cad315f22ab255dc1d903962aea572cab315a72c9c5728b0515960c7c5694b2786422b4a0b7c4130086065c0b74b2587f236fa552cb3f1c122a9253dc45703852986209841114c2382453d4b2382a216b46f682c895430efc2098411154238245964b21877e104c2088a9d1c122c6a553c3bf154e38245a14b1d81b608b258ac679096d2c3e27180db048e08b251fc401147d189670985308b7716ec312444f87a6113a57ec56715f92c16205803c86f30ef41df830f061a00841f2837895fb0ef41d54af9877a0efc037846106292bde271822c95eb15cc1e44af1877a0dea061c0a501852bae2c58583007a38f42058568959b16a41ad83c70cf212e255ecf3500b10dd61de837494a31384701437581ba0dd21bdc2d906f528f65288e0914792ace1de83bf155f11541864a958a9a044c1454a919d822f52546c35d06852a1e709852e950b16bc6e04a718a820e7a531c4550621296e230831294b30eac08483b294af04241d34a49882201141734437882210da523c5870afe142e2858568947f00dc0b44a09806600bc5b743cf81aa08e410a8a7102d108461238ee4841f00e407981b18042025a005ca45001608d4523400b9492298c01b840102d217942fb8603001628fc5048da902c6291c126818d0362084c26884db1bfa295a0d8c15d02c6001c06a817114ae103c20982d909c2296420283f1063a115c52d400b82c609d4005824d148d002e108820f079e002c0d84a7d8b4e0b1433f852e94eb0ffc26b8167042629c630185e494d305247034a63838e07240eb8a3f1e42296a529c4550915) (ReplayFast.packedGroup 6 0x164c7a58f4f095204a400e80c50289007614c8c7116c214242ca859306060b54177801d1d190bbe25289c105dd12a6638829909523d3c7a88b6116b23cf47228a1f1b2e3cfc5d58c13116622d420d8431172d2eae465887511aa389c4644ba997520c5c1918baa9ea30a64095815b16b221b47228f4c9e9f12a45854f4d884a06127a5c4a916a93a36181842312ea3762254cc7109512e9e2ca8955019a1a340558e8d08a2317c25783e3142e2e9a6f7c4ad1bdd36f66de83ff0802334a6f7c425160d31c64b0850b8902142a45dc18f1175141e26b8506832322cc5cb819116e922ce4598def181d22ce0ce818f18e106c65cb819b16e9004e00981b0832306740c88b80883722cc20d4c1398262e8c5bb81911705304e7a58c47032e304a7a5c18f033a31f27a4cc691716063c60d4f35822637ea703c90f0526221a644cc89197e07246144d9f848e096256cc317184127d62c485810ad2142c2848e1893df0a4c4fa4905920a24ea4b0c0ed1b3d22ee021804f805e013a14cc29915b2377214ccf350531106e4f788bb0296258214cc97508362b6414c8e0701da06ac18080cf1b5e367a7a2c14b13bd365e6cb8f449e8f0c641918cc69b2f365c64581c918553d1663f8cc1039a30727a1c5890b0215a4285850909493d0614c835f1d1927d607e8a6892c325844fa4f3f8b12160454a83ad0ad93cee1a589c493bf16a479d49619cfe277a347c3fb0d1d22ce4b0889f052222ca79ec0150046025a79dc35508e2398256ccad91e6b02ac77880cc9e6716ac1644f2f97ae14ac5ed4f2d8b5612da593c9d11bb12b6656c84bd03552b66228841b15b119e659086790969277e4b388bb164e277a794c5a91cc12586154829312c12ed670d8bb51bf5367e6f98d9e9e2b06cc10e8e1a9e0301c40f04eff8366078a10fc5890b1e00a47618509043e13be06e84ee9c8b16242c085690a161424255461194fe18447224e958366241a33fc67f1e1d39ce2ca859308b6071474a806702892c060a78b009c9313dc7394dbf938a3a5c6df4b0180f2392233fc67f16013bde0ae81e09d4b0f5c76c460d8c1a3a92775c46d1e0d27ce2d389f29dcb018c0f149f7869a27da76cc45109052cbe0a78b2e9d87114475dc48107e13ae633485529d5f162470f847f0a163862312c5a50c4936be2ca85890b2616042c781e30ad2057428484a508b636ba090c5dd0241003e0078f2883f302940fc49f38b3627ca74ac06b1cbd0f8e1f183e9095d3a3616a8e8c821716542c981e30216397a177c42305dd3a3616b82991d0302b419f4e7f8b4a169c4f74e6f8b120a2472f4dcb805e372a72fc45b0389394604580c69c9f02a40264e0787a6381a0bbc1770099387e2848e0c9c2705740f24e0787aa12ba4b2c2a712c90a661f082989c0711641884df38b2a164c6f6c06100be05126f5c357069220c26f3c06b0289379607380288837106c21281a89bc3049404b4ddd86c639ba6e7c21704b137263e683490f81370609e828c9b7f0d241e14ae5876a2b947084b27964e0f126d1c5090ad51896597851b0c49367e07780969a73056c0d04d17888a06aa680c14f06a20f22589c26d1625317e1ef83e5095d2d8e1dd8a9d0a762d8a629c21104b131462c485810ad5312e1a489c497bf08747614bb5821e070214cc3e7095d047607e829902392e9e211830296df041c10b828896cb056c0af825c943f116c50f4b638c9215ea5b0c41b088d2d7e0178dc9151d12a62288486894b12a42524b5d843a0a224bfc89f055a25fa5adc59b09ee14ba5acc017004a025a5abc17500992d562c485810ad12d4e0af82d909da0fc23a1c7430e8a0fc239ec73b0e7a0fc25a7c21904b12d3617b80cc969305740ad896a968b167c1e04b43852a14dc27b8554966b169427e8b3496830d8c0674b3f89fa13e4498436982960f0c32a807f0bb60da259ec06703812cee6fc83a68c732a7431c89c4964f195403f85db164d2ce6280802a91e713e427b88f294670d2451949b193623c1a59bca1f0382019c0634b35950e0f02599c36308821322598c3a907492cbe2d283c8871b17bc18140f981f20e322f8ce1f0791014e2f88052965b167c1e2410b82160512576c2ad15d92b4e1338ad2965705cc0d145c7842e37ea2dbc5c70b6d2c9e0a5829d1c9d2c962d483c8964316a41e0404f9dfe013a337c4111d8d08a6022866f04512af60178abc962f34045f38bdd063a2f7a589c2a515d92c460178a8f008a3722586c03702cd2c2e2c485810ad92c261a788d4825f03fc4dc8ed68247191c54e4121824204bc091450b8b1216042854b079c1201241004b03936e215c1a889ca920b247c1338904925324a41a48934959f0194049486b959e317a2f7c04b030905be209816f0bde10d2432c865069221aa4f4c9e906a227ba580c59b09f214ba57ccaf912ba097c4b44afb98960c746284af984c609b44ac4ae982a22ba2115c0db04552bb67148dd70c3d2ba62d68e510c3d19be337805295cb14ec6f04ad9895e25d6056835f019925ce4a5897509f225ca569c51d0a612b3e627831d18a52b2e08983a692d702ac100496589f209b468b46878d0e257e4af82a7051e25924afc95f053625aa55dc06301252ae6095820e9303140427e8980956704f4063468792ae1a1c4a34aad92460acc43f4aa591b6)))) (q (q (ReplayFast.packedGroup 6 0x157c2cb4e97881239c2746c4870bf13a2607e829d00fe289a742c2951e0d39a60a58e6888a3114422985969467029424d8a32859b0f4c1664675880219d2411c2a9104539fe4908911052a24fa738c4ab07e2115c10249cd939a380c267820290af272c1ab88568c5b115c3164e6f869a249a736c0ad014e0c42415c82f04ce20aa731cee503d51a162bf858f0999199623f81e28c5b29ec0df8067040d112e200866487eb3a5c1e3436b88ae077c22542d184d226620abc3591e21016e3428c2b03aa2f62006c04508220b4401683f502ae016c22683d10bae18b4006836b1e2d391e1cd8127075939160c385bf008e0812280c2310a0138ce0b982068c1b051c03c8ebe8bb31e1467f84650bb218340f14cff81fa0a8408f446987aa11a2588c19d162108361068cfe9c57002426e4abd892208ba325c3d70905142e2858abc8c7701fc5344395860e14ec0808a9d072a192c099863b066d387e2d080ff14d1384e1838395879239c41ca4de7863a33325aec54716b92c061ab8b008b3b16747754985930a16fc26641bd837a019c6f34dd584e23752703c18d031e2e2a085c10b18d1381624a8acc83a716a41e3835b03a528e647988fa863728e418d8cc9063e336a18dc31b064a331a51ccbd117960c5c5e7431388aa0c4a005c00b147137be1f483db091536d66da8e129b9b100c2418db787ba0f542234db587d20f6c2414daf87ce0f64241420982ba08226d0c26502da31a26cfc35512d936761aa8b24951f0fe40ce8a8f1d8a10da69ac3c71bae3cca321c6490c852d6e70c84cc944f052c6af4111822234d24dcc9b90aa91a4613386910d062d6a26fc4df09c2289a6cdc1130a9a0a223c1c7831e09363e41a83591269355e202850c9a6b043401449c993920b12694c541074d15260898e888a8b15142a483f09a3f01b41894c7180ca31c2670c03b00ca024263ac3dd090d31c60958e7c98b7017c03285f48bdb17b45474c3d855a2a62612c35b06a626d2609c4771d09296e0378a5a802b00540118092967336740c445c1894636dc2e0820289d313dc59c44e589d213942cb4c1186fa316a5fbca63099e02bc10245c1815e070a26ec4df09ba165a078c14d05561702074c0e901e238b25f8c14d052217025f3c0a51c652f8623f84c897bf11e475d4bdd89260d4c25b452d88fe38da1b8c5a306b60dc432b86590d0619c4296857909710dc60a7835b079101661b08e6c80af0dc41d3400180b2000402b4427884e165a0a0c141046d140659f8500975f03ac07282c11c5a05140828e988a0300ac4978501127d08260ad820897570534385429b85360a9c4ee4ba7829a17025cbc3671b1d2e462c4857d099500260048ae0970f100c1ee844690fb0a5443e4b8190fe248c150890a96ff333c5eb831f19c109fe0a8827e96e706dc70249f38b4a27ca5b4c5a31cfd2d8629e8e1e969f15345ef4583805e160a50dc3fb14352d362918b4e9663150459845ef885617ba59bc3531cc52b2e5d78acb06460c9c18c8bf0962b2c5459b8323064e2f7259bcbe10652346a58acd291a3e0c945f348b59952328c1928bc6839734d445a8da103962f62584c7fd10060d9c3f94acb95960c6c1928d5695972fdc18b8bfc957b3c54255421f9846087c6644a2f8806121a387c70f11ad26264c4898b05262292494c355143d0a665178928803b0a6400e8b409203099c48044af895e099413889da943f16a458a8b20930b10940c1496391fa0a4c43d42998532007477b80c7014e02a405580ef1e8237921f7c3ef1e65258610b8e1a92b3381c48f412982522e2a481c3f9008a013a2c9cb87032a2dfa22dcb73032a2da21f1c8cb071b236413388c68533007414c845b018e02ac59b4299803a0e341af829912d63d041f180e701de3bec0634299803a0a642c98f4d0152031a2c9c01d156616242c985810b1e07fa45acd35039a3682459cbb70652307a38dccfb17320674615470f96122332385c3ef1cb912be4f8826913a912a648e890304ce24da252c151029621fa1f7ce471e590e666da8a62871b007406742ef82ba078a10fca3f080200dc4c2401d8b120074251836312c211fc70689550106078c1238e6e82d309c41348958821706645c0401d85de007410f829918e205a45b085090116042c7a08eff03221c2c38d81510e1d042e0f1845b02ba16042c4856d011236b4045808309563d0c1f881c51c06108c18180c502160eb46fc8aca85df007410f829918e210940f181fd1c5636ba10fcc7102d200740448dad0106077c10f896b1e822e9c1af80c505ee0f8c0268de4843f0a64284858f02b610947618d9f07dd05a600e81690b1216042b481df12d63d04044824901b6057c7418efb169a01320b4c5890b0215a44e8801d0b1216042b48dbd084a077c228856b0116071c638829916c20bbc1af84af02d202ec1d68a950732087c60e8c2d18360e34614439997362e345cb8b8b071b14ac4b1421f957a066477941698b1216042b482f71b7a10940ad856b0116020c04481c7046202ec2c9858f1d86087c2688f15007e006c0ff8115073205a45ba8c1f185a306c6148c25006214ac1be8dcc82d305a45cd8b91171e2e5c5c5852b033618820b4c02f00a21a2c0b442ef884a0c0c6f7838c825304a46088197187904a60ce818f18e900766388d9b0b2a) (q (ReplayFast.packedGroup 6 0x1f2403883090d76053c2e583c90fa2194c31b80d3082d0c2606884330dda022c239872e81a312143e880d1068e0e146e440d18f9a12143e884330dda04743a880d11b661f2420b830906dd105e16b83851df21f02068c54f01a20e441d5438585aa0b5c720436f968a1f32184c6530c6e034e4e2835d0f8103463e6859f08e21f0c06880d307921954334855309ee1f52069c7cd090a1f440a783630d75034621986ed0f921f0c16b82d914ae16243e684850fa211c408e87510d460b5419e87c10b3203440a78b410d750346052849b0b3e0ed415d82cb05a60b641e48a330ca6195431b86610cd20cdc20b85530612134c27f85d70c7a03446ad831f180103461c2836f01a2034c2de4599886604ac37644858f9a12142cc811d0ea2125450f459985aa0b5c1a3834f1d021f02242c11d0ea2125435d814f06b63ca2238c2d705b214dc78244338a9e10cc6d782d505ae11c4250846f86ba0cf2219c2d5086611c42378a670fa111c63e6814b0b3e04743a882d705b21f046e483c90ca6195431b85db0cd227144de87c90a921e8467f83211e0d10ce3e6814b0b3e045c2a7802505a6005c16b82d90d7602441ab85f907920ebc32a85490bb610cc3d0446f823a1d4416a82d70c9a1aec091c35f1d010476747846f023a1f0437687d908e21f4409184850f4214dc236834b1cd21f32242c123023a11bc3ec84710fa23a3c3e086ed05ae0b642a486130f91048e238812308de04743ec86ed07b20a8415987a10e5e39e476c8efe88e30474091846f0fb21bb423882a105661e84721872e88e311bc091811d0dda1f340a58e55035a1f6416b82d908e218443d085491c861f2439785351cd511c67478dc8823b048c01283e705ae0b6423884850f92152408e87d11caa11fc0e1411d890a1f2416b82d908e215243d0846f0dda1f340a5812307b20f9c2588d9d090e19542ed811d0ee2007472c81df1d91121674787c102460b5c6e48307090a1f441b18cda890b3a3c3e083071b9211c423786ed0f9a052c23283d907ce12c424985a91b3a121c1ca86550f4218cc0d98f01065911c623786ed1d1e1f04091802505a6005c16b87cd0296121439780971b922b2c1b187d1092611c479444858f9a3a3c3e0834902463bfc3d082d705b2121425387d1092616a41ca87c90a8225541d344859d1e1f041a4846f0dda048c77f87a101fa0d8c3e885a91d9201c434b446f824611bc0458ec888df048c71a872f1d1e1f041ec83e70fa211bc243847105ae2cc43e4830719c511be74787c10fa21cbc1ec83e705ae0b643ec848508de3304671829f0f42152418387c88af315e440685a9102515e62d185a5101515ce16b87eb100e3be440844f59b4a180220ac14f1e510cd664e8cf9047a309a199c2d705b229c20edc357069a1f8a091c7cd0d763a3c3e0834d07d60f6416982d505ae0b640a781230f9215243d081db066a1f642cf853707921954334841506661f543e1850d09ee154c18e8d4e886701e467f44158d763a3c3e0834d029e0cd43ec859f0792194c16c82d702461f242a487a107763c343ea851b0f890cd616c82d702461f242a487a1166e16bc53086ed0faa1694744872f08fe0cae2cc84a683b71aec0a78e8f0f820d3405181db0ae60cdc31b8eb483b71aec74787c1069a028c0a781db06560cb423281230f922cdc1e486530caa18dc2ed83370af20cd43ec85af1b8d0cd616c82d70a921e8467f86ed14ae1f0c2be8e37085a35fc3ea432b9d1e1f0435d80a3069a053c0ed81230f922cdc35182d305ae0b6403c86ed1662295c3ec87c30a66167c1e486530caa18dc3348335066e105424b832b0652331a195c4b105960b5c16c832b0aa60b741be84f709ea178c6bd8d710cd6130c2198d7882473c5435d814f1d1e1f041a68b3701460e44183812308ca076c196807b0e5e18c623f83aa83b718c431a86370cb22bd419b41239d1e1f0418386bb029e0d3416b81231e7e0f2432986591e2e1234397807b17fa076c5f54f3f8b4a1f5278bce8f0f82191c54e87a10366079a091c6bb029e3a3c3e0834d166e009400b80930122048c6e3c5991b8d3c5674787c1004a005c16b8f15012236cc3e4830719bd16661808e3682473a3c3e085990afa0f2474a865302461e8278ac2d305ae2a42788c2170491076e0ed8600966f1aec74787c10fa20d4c16982d70f9a0d942d48b3708ca2fe2783c2a11e0d3a3e2568e8e9e0b1e8429a8eeb8a921f22747c2d505ae02dc1a24e8d8ada16242634315829e0c52720c4a1067936ce08489ce84ff0b4c16b86f104fe2a42314c2d305ae17e228ac3d907ce0b4c16b8e8c84ff145408487ef020e1e9c09e80fb07b200941f382d305ae1fc43e18db30d82022c39a81c3052209fc3148d470eaa39042434db38b5a054429d8db30fb60d447094db385aa0b5c1a284ad09421d5428b87f2920f180474780c28a2b145407687748d2b02dc6d94515920e1fdc28a82a70f8514563f883eb04620f6448385150fee273c3f782d305ae352434a8ee58c52351a34ac59f0a6a11942ab8c450d2a090c30e861f0f85241e11883eb07b20f9c289856f1dca150c4838df50ad6077c2d784869dcb08c41ec83eb0a26009c11682369d870d54724c46d1e51259646588db11b225944624d41852a392262ccd2b18b208fc6a04ebb8aca) (ReplayFast.packedGroup 6 0x474235849306960cac400875b0d8e053c55185cb1e5201c432841578af2055c195880110061b1c1a483c102a22a8c32c8f29091a1d42061c57901a204cc0618577023a055c19588011c4e1bd22bbc57908d6124c19588010dea389c052446b9016200c3b183490c71030e068813308d6030c249849b0ec5030e1dd8579056e032c195880110061d6c1a48b210ca6196c6f184b70cc602947058279018512de28d87f888d702ac08e80d1026615e40ab832b1002200c0a889df1ca21ce2195c32b06920e52195c2b7019618f45b141578aee124c405880302a20d240808e128267032c3ed87e30fbe048e09887dc81970b5c406815701960cac40983551642194c32a86470cd2048c3dc84b70b3a11aa091c32b05ae0b642a4812307561bb2091c2d905ae1524402880d0656204c1aa8b210ca618dc09180cb02ae3acc32687e9060e27147328767026606cc4ef87448c9b0efc05689fc896f2034195881306aa2c8432986470196055c16b859908d7205c5988805153a03443f4432b8196055c40682d505ae0b6453387e906920cac402854914c21ee440b859f168a1954334846b1d0a0292235c15706c6032c16c832b100a298440b83eb07b20f9c16983e105ae11942398acb01161d0a195c80d05aa055c53387e90692029471486530c6e271471a87668197055c40682d505ae032c1d688050656299c3f483631df10cae37f80cb100a03fc195880d102615e41aa869681970cac06586ff101a0b5c16c854908de03ec235857913c2289a235c7b90656203437f814b02ae0b5453387e906922784749432b901a1bfc16b82d9014a38a432a85db06560eb42a48e210f710cae40680cb07ce0f641f583e10dfe01fc3a180a51c52196433885ad00e20b4c16b86270bf2119423f8813024612da065c80d0dfe052c0ab82d505ae0b6440b83b3165a1bb4329865514ce191c2ed87e9072220142a489cf0f7204f467f807106c6032a0abc0a50da211ac195880d06ae053c1e186590c9a1d9c0ab88170b3e123432a866905a60b5c16c8a9b1d0a1ee42a483ab1d81055e32687670da211ac19583e707b20fac1f08743101a0d5c0a783c30cb219c43d080a50b5a055c409847f0ced1e86368864d0ece20341ab814f078619642468a9b01491936406811d0b5a3a3c3f486d108d60cac1f383d907d60f843a18357029e0f0c32c8671091a0b4c16b82d917ba1804705881300e22a4433b847f102e0eac14a864c8cef0b4c16b8cd1063e338a235c80d06ae053c1e18659091a01ec75b87671d1e18043f4432b8da211ac195876688d720341ab814f0786196424682d305ae028405f83290642331a195c3e707b20fac1f087430da211ac40984650cee1e842d7832a8f433a3c3f4880d0da20d5c0a783c30ca6191c01282d3002e0b5c3b883ab100a17e454e80911d2a1ee23b8c2d705b20e9c52c839e8cef128c2be86771c6d11ae40685a902460d5c0a783c30cb2123423587671d1e1fa4551875186421802235cacd08d616a41ab814f0786196424682d305aa0b5c2e580a11d560ca419080c11546352c5248db1086d074e165814f03a63b4a376c3eb07b21434376472f85ae0b6478446ed90261fd416982d9102e36bc2368d8d1ad60df46c9436985520da22f1c2d505ae178a371c5a51c211aee05180a10dde3a3c37146a3823a1b8a33bc301099519ae28d87fe83a7053c0e9461f854e09b430f464d8a921ee2078c59f01e2375c680463d8a361fea0acc1590ffd18d628d86f28c2738a405246119d721952306c2ad0149181e26d805c8bc702b41a244b98b5612e22ebc493092a1f8c747875e8b9b0c7c69e4599852a029227fc3590c19134e24a83551e5112167938ba688670d5c34b441780f2172a1c8c3070ced0e1e2008b0c80bb035413a82150c0e01721bfc107050903d607a835b1d550ce60128017141d0cde20081648247125424987e91d1e1d9a08dc1730341034e16a82d3088a0c0a052c0d3014a034616a82d7024502963e683b501a21f6408e875105760b643e08dc9093602941c887c914c211bc37687c301f6052c1e186570ca6195431f86370b7a176c19c83370f8a0e1c08d831f06fd0e466e487c10f9a034c08e8751060e271431b86530f860e441b18b210fa10e4616b82d91ae20d9c3e240d381a601c420b87d10d7604743a885cb0f99034e3e684170fa21aec08e875101a6172c35d80d10fb20b641c887c914c210ca1c8c391023a1d4420b87d10d760f1c3298de31be206b406887d9075a145c75987a0886701e437640d38d76034c0a7811d0ea2105c3e884950c5211947944417882e10ca237c2d705b234a220bc6bb0f9a034c0a7846f023a1d4424284171b7e1f2220bc0d10fb211fc08e802507ce0b5c16c8549082d121635d80d3029e04743a882d705b21cbc03d8eb7120e17340d786370f422714775446f8d76009400b809105ae03443ec8b310f9204743a887cd029e034c6df843386de1f02184c14f017d034606887cd05aa0b5c1a380d30d763a046e440d3868e0d6c1a887d1070a1f02068c0d108ca1f342cf84330dda04743a880d30f9a167c08e875106121aec050814f07921964246846f08e301c405f4309861211be06884650a9e047401283e705ae0b641d584730a921cbc20bc1c503cd0dbe25082d705aa11ba069cdb30c52))) (q (ReplayFast.packedGroup 6 0x2874548815983be084470d40c38266030c0ac846512521fea0acc0270196056427e878d0a860b6416b85490eee2dbc1d6856e82b30b4c16b8ce519fa0c746694133804e032c1f583d90a1a36bc3ff813189ee11b467e412384da2cd2020cd3306fa350a013c7f1001a1e9c01387f700821fcc06585a302621bc416c82d70a921fbc35286e306aa194c31b81230eaa27140e987db01a21b02091c00d0f4e009c3fb80410fe6032c2d1813105b20b5c2a483ad02461fbc3788e8f023a3af43ed8b131df21dd400e8364826304c405287551d1e3b843f887db0e6a054424989de82631fc41aa83c10ca618dc16c82d70a921fbc35289c503a61f6c32686c082472d6428a4041801a1e9c01387f70a860b6416b854907d60f642d780a5008211fc706856d09e2144c1d680cb0b4e00343d3854302462dbc3f8878b1c52099c5434073803a132a020c0cb014a169c16c82d7001a1e9c2a487ef0e6a01cc02086f080e71cd405280270fee0b6416b800d0f4e15243f7802507ce041c75981c11d1e1fc43ed8307001a1e9c06582d719722c8c15182670eea171c3c5404181fe0aa431d4027801a1e9c065859b0a9e009c16c82d70a921fbc3f883ab04fe1b8c32a86690c1a3b5a013c2d905ae15243f7854f05a611943f883ab0bf209fc03880ff0c1a289a006c0270082032c039859b07d60f64006850d0fe204c40ac81330de20b5c2a8831d065209fc0958bea82b300341f583d90a1a010403980cb0b36009c09886f105a60b5c0ac846508da11cc2a887f30e6a09fc6248d2f07562fa418c8771011634c42be86c1014a2a841808e370ea905663f88133814a3a146ff8e2882631fc409882d30b3234da098c53705ae03dc2cc8d3c8243154c349865b0c2503de18b831d0c222d12013c0cb00e6009c05280d30c7a166c0698b430d221e52013c121004e36cc07b40278242003401383b30ee203b46dd412180e6032c27b83eb07b200342868cf9001a0eaa07bc041019601cc37c86f1014a034e29b81511a8101ce00687ff01961fdc039880702622042039c00d00821c0c16c80f70ffe0ee403980cb0cd60adc16b8a5701a620442c387eb0b4a0d241e086530cbe198430e849b0ed604741768dd50e4103de0068811001a032c3fb80f7100e04c43ff40f7819616941da800d0f3a010438180730cd61fdc35382b70596034c3f583490782195c329865f0d06198430e849b0926125c24c876b023a099c569815909f613cc1e885b91baa10d2069c00d00821c0c06588110b4a0ed416b82d914ae1624039866b056e0b54747833d0ed60d1c1e086530cc20d7424a881480e70b5c16c85330a76295c403404180e60a8429b800d022e034c1d883eb07b2143406580f700e60a84065859b01fa1fc40a589b11abe1194038804081ef166c16982d709ee36046b68555063e04843494073801a034c15b80cb0cd6201c29d88110b4a1b8c5728653091e191c54e87eb0bc601ca069c117001a0ecc3b889cf0a6601cc1f080d305a60b5c77240d387b20f9c03a848280e70f840128017022e0244020846501fa003406580730fe22044365859b09ee1e0a039c0fd0b4a052c58089b10da901060068117076618a2006c073001a11bc07d80cb01a601040068ab308dd01ce020800d08de04f416c8a6101961be407b80730db23bc44aa40f785aa0b5c1a38349067e1bba039c5a50782195c32c86830ce201cc37e807586c62552039c635086214c46ef82710d45010600682d914c2032c09986f90d5616940a783c50cbe18740208dd50149010609982d9001a298435586bb0df2053c06585a5078a1964246865306ae0ed434f846f01f60adc16586f30b7a030405f804100e601d407b85b700a904ce006846f027a0b5416b8133068e0cfc0edc1db0d960d2435f4133819604cc006846f01f602940a482930be2121436543e1852602921dbc2d305ae0b646aa8d63060e0cae1b387dc8267169c05241238266032a069c0a500e2169c1498a68801b032c00685af024620042d2832b0e7211fc1db86c7029e034c1a383c90ca6196432f8637091a18740528dd50e2e11141ae8e370fbe1d6c4de8a9b064219da069c3b71002032c05285a50d8e0e143ef8d010cbe18740698dd50e2d0ede23f80cb1002169425b80a51c52195c34183631bba2f8438b842d04e214c2195c5a506561b1c1ab814f03ea0f243ad865f023a18745f8432b85aa299c3ef80a50692055e14881f6824700340ab8123014907d61ab814f165e01ec74841239c52194c3238a9d06de032c09187da82af0034052815706c6055c06585a706ba1b2c1a385af07d60f641f383e10fc62a7431c864f0ebe18745f8873d060214b20abc0cb0b4e09cc1f583d9004a0f9c1f083850fc62a74195864f093618743af84a70e7a070c5f88e550d9503e61b380f88267146c3f640c3892612543ee8e8f0ead003606180cb001a1fcc405880302621ff2006c15702663a3c2bc82b7019600341db853b03ea18f43f885d70af6192434487fa83eb14ec1db8e8f0af20adc06583550782196c0fa8663092a1d54098875683eb146c3ab85170d85003615b80cb05a60b5416b82d90fde20043ad84b70d8e0ed41aa83c10142381424a814f0b96194c32c8f291bc619842468321065207d429c80c11a9600346a941578af20b4c198836502ae) (q (ReplayFast.packedGroup 6 0x44c068415982be057470d413f801a033c06680a91d05048e006850a824312b4701411f880222ea08ec0651cf9042e25f84c509b903e620083f7185103de6748cdf062e3332068c15f02ba153414640cb874e0e842a083b28187030c15382a51181030e4df82ad114d02965e78cc70652338a03ac403090501761fe82e080a30d6c75f40278a4203e2012ce070215007e1568e0a802f1254761400d804e007c1f583d90a1a017400b8347070a003406582d305ae0b640288549075615cc03a84f7062e35b200fc05d002e0d1c1c2800d004a0f9c16b82d9003e01442a483ad1d66076c052808b1da902961a380ce80a31ec41a487a4803f0ccc00b805d068e0e14013801f06921f7c0288317076d0146199805d002e0d1c1c2801f06921f7c01382d705b20cac6bb401f80ba005c1a383850666009c40087e30e5e1fea00bc017004e003406583eb07b20b4c16b82d9003e143403a83ab076615243b887b10f7a14cc2d284f7024235640958bfe803f005c0288027002e0f641f5801f0a26029200fc017004e007c02880a585ae0b6466e82d706fa339203ac2d305ae0b646aa8d7706fa360200fc01705ae337c00b801f00a30b4c16b8cc6803f005c16b82d919ba009c16f82dd0ace005c00683d905ae084400f8d3b1a1231541e781c703aa01445fe401f802e0b5c194801f038e01445dd81d717d501460958b58803f08c400b800d05ae014406a84db003e085462086090bd228fa028c2d71931007e194802705be0b741188017001a0b4c16a82d701aa136c1e7821515f62eec30583390b9202ec5bd804500a1005e02e800d01960b5c16c80a50a921ec42d283c10cb2123406880c308de1e9400b831f00ea180435b401785b20b5c2a4800d14c21ba40a5846f01f6150406585a50782195431985db077a007c02e800d0dd23834278847f027e16bc065802507ce005c0e284a31c6e165c21685191c2d005e02e847f004a005c0f380750121007e16c82d70a921ba400f82d3002e1cac5008b5900fe2f1419781d1023d0346065800d05b20b5c05285490f6216941e086550cd2017401383eb07b20b4c28687710f7a14cc2be858909ee03dc2a98d6108ca0c0426340a580ba0dbc05240c386de0172052c05d004e003406583eb07b203442d283c10cae191431f868301861e943ef811d075a0eac0528543024613c42898b6f0f1204ce28e82670a5d048e2a18e0d024613f43b98b6f0f12147407c87dc82470e0c012801705b20c7c3ee83671b0a30241b18092823b032c2d2802707d60f64169811d0a1a1fac27b853501ee35b208ec00d0f4a01741f583d90a8616bc08e85130ad504762d78543014a15b423f873306d203b437740c3860e030c3c880cb02b20292061c00d060e1eb401380cb0186074c08e83ad02660eaa08ec0cb0b4a0f0432c848d0d8e047439c805d004e0fac1ec802505a6005c16b81230dea024403c85f917ea11fc1be850d19f1048e25b80ed0245074e00687ad00ba009c06583eb07b2074c099850d0756201c27b83631b11074e06584b700ba009c16982d5075a1bd41b183031aba10b41be8e168267150c25b8b6f02470294091877a81870c1c16a82d9019612dc2d283c10cae1a0c02e82d301861b1c1b18d8306060eb42168445026614c2061c30705b2032c2d283c10cbe187432c848d00ba0b4c08e873903a601c4190831f018618c46b241d3814a2a6c6ea875b02361c5a08ec07b0c01034640083070fc5017600682d705b201743da8549161201743fe805d101615e40688027001a1ed406581d3023a0d1c1e086570c7e0e0208ec0cb004e017400687b505b20b5c2a480d11016074c169811d1ac6354c6ad8d670756159c18c8d64823b032c013805d001a1ed4068880b03a6041c1f583d9023a14341088dfa83a7146c16c82d70a92200c27b84fd102a1e042a18b6f0f3203e432086530c25047616b82d91afa0c5c6c240d180ba202c02e82d905ae00343da854910061bf407f80cb0b4a38441d686530c6e191c08e876318961f9c06886cf00f210ca08ec2d905ae15244018e8f023a1f9c589834907223be43c08369102a0d9400e8e790e8104ce05280cb04da09c40768706826334645f140c385a60b5c16c8d771ac60c7c603405d804e00341f583d907ce0b4c16b82d9018604c4099833315221eb415b83b119be33c4243836b0a2608441b681c7197a321c118805d193904c60618027001a032c1f583d90a1a36bc09887bc8267030c0068133075a074c3d4415984ce2c8a099c0cb0b46003416c8a6108de1ec437480fb027a0d5434b807100f2031c35b40c387b20b5c16c8549018604cc0ac82cb075a084477342cb85b2009c06582d3014a099c6598cab06fa328a0acc13305b20b5c2a483aa8267009c1f583d9026614341d8413385ae0b4c548802707b20f9c1d882b702b2121a061c027018604cc16583b185a60b6419fccf919e20df466642cb85b20b5c2a483ad03a7032c28d802705a60b5c16c812b014a03b40e983671996337418f8bd283a71dec4008355024504ce16c82d70a92009c1f583d90a2614340e9854302660d9c165879082670b4c16b82d91996337418e8cf281870b6416b854907d60f6409985430186144c0e9878d05972dbc1d682b785a60b5c13fccf71bce337a0e9c3d907d60f9c16982d7090e) (ReplayFast.packedGroup 6 0x134a0c6c0d102ba078c23f84651a72083404c815b04a609440a882930df61b5c24a8355182a318c0c683ee84a708340ae86f7052631fa128c15d18fd07460e8872c841b074c0af815d01a2386c39486e70f5e075e0a5815f02ba034470d809903c6119423f84d30f65074e0af815d01a2386c0eb81d30f3d075e0ae81d7053a31fa0ebc1c702be05740688e1b03a21baa0e9c1c702be05740688e1b03a30b5463f40d181a2071c0ae8def1b2d073630c86710c36174c04c815d1e5a38bc54d416d851e097c10640d19a720342097c15f192904660af815b02ba318c13a8c6681ff07443d740d181a203fc39687470e0a1ca439d85a1052a0ed477486150132057c0ad815d18d631fc0b681f10e4e0c6478640ff81a203fc08c812f101e0a543d7412f823229440ae82cb03c216b40a8809900e2073414a812f1d3e1ad20e6c0990da602840e6411983a6294207fc11901fe1bac0e9c7cb0fae167c0ae81e1013201c404586b90142053c0e6c3571dc60f2207fc11901fe1c044078ef700e216b404c808b0da60d5c55040ff8b4203fc30b8669039903fe0af815b05863ba407f8718839b168408c80d102ba0734768855683a304bc37341cd82ba14dc3d786e703ee0784097c08b06ae1ad208cc0d1022e294408c80fd0f3e382c3d7411981a2045c5288119039a04bc30d869315121f2c0e9815d0f3e1f2c29b859f059e38bc2ab412f8bba034408b8a51023207340ae812f0f963c04167412f8bba073409782e90f5d073639687290e762a2407e861b0bba0ba2097ca890c2e19a42d080fd02ba3a147178a688233034408b8a510e8e1eec07e87d702ba203c2d68f0114d10346068871f02321e6c04c87d702b63682068c09902be05741428107025e073408c81d102da03440ad83af18dd000e26d8003079d07463c382ad0dc9073638682ad0dad04be04c81d1039a05b4097870483a3057c0ae8285020e0a1c299811901a21e1c393878f0dca05240e8412f82be0574142810701a21c3438a86d70b42052409741d19c3e38bc74e41cd82b605740af8285020e03441d78c7a8233057c0ad815d050e161c12e405188ca014207fc26504ae1e4a04cc0ff02b605744b5809901fe04641958364813303fc129809916920b640eb835106561b3204cc25301fe026408c815f02b605745a48f0b1aea08042c7848f0b121b3404d813d16ca0a3435a85a902ba1ae40a881d10d5a0a446428c23039a1c2a0e8c6b902a21ad435983b503a20ae40af815b02ba3414646825118f1074635c86b50d7a057416e82951dee078c3698a3116620e54362409983a2026469c870c83a3094c0a78e5303a2057c0ae8209993609d464241d181fe094c0e8815f02b605747858d75040216246e087b283af04640ad815d1aea1f920e8c14f1ca604640ae82090f4607443948ef703c601c423288f883a3057419988f903a2075c60b433382ba073c0ea8c1684a703fc08c87e10656202424983bb02be056c0ae8b491e16080436482d90b1e162404d813d16ca0a343c987af0f960ae40af815b02ba16ac0a68c9b190a31b4128c27b027709f4128825302750cae0ad815d1ae9026607f815b02ba35d404c43198a32097204cc0ff02322d2418c809905b21b341a887e48133056c04c431981fe2d240ad880905b20262170c0fd16010b6607f811905c20b6436442e181fe04641ad83530fc10b7e37b82930f5d0b7635c86b505261aa216cc34f0d790b5616a86dd05261ca216ac29105521b9a169c73f0f9e0a443d9420982be05741428287027a162410442c5852a2e9a08cc0b7095a0822080c6430d1103fe08c80ff0e4605740ed81011b2d076e0ae8e56820303fc1ed83e90202121a08cc0ff0e461d3c14882ab0e9a05643b4410181fe1d3c0af802307d204643708def002a2ed402c874d0eba1d4c18885ad02a20d245988759020214ec709411981fe045c79e40ff8e9e057408c86e1029203fc3b485a1055a078409780710eb203442ec874c81ff0adc07f412f82ba078c0f0846500e204ba0e9c5df03a5046616e874d01fe1d3c0ae82cb0d5e05343ae85ad06ae0f2432a866903c6119423f8e850ed103fe16286e10ec203fc08c81590e9a076c076874883b7076c3a7828f0eba0d5457441db82be076a162c0ff02be09243a781490ec216ac3a482a505aa0b1430d865b078a1d7208cc74f0ed20b4c370814905b21d2416f861b0bba0b843ac80d102321d32170c74f02920b7c30b8669055a14d4606876482331d3c156814901fa04640388ef685b303fc0af824885a703fc0af82d303b7076c16ac74f04da1d92169c7690ec203b43a4874f02ba0b4c1708f0e85a711b416e874d0a6e1d3c14a85ab1d3503fe3a782d50ed203fc15682950dc20b743a640ff8ec20b5416c80ff05a50b860a686af0116078207fc76105aa1da4278874f0b56052418c875901fe14d417043198e9e05243b082d50ed213c42d580d10e9a03f429b82e1937201c46da42d98eba1d3c3b48749054e13c40a882d90dc20b743a6853705be185c33485fa85bf1d3c153815f02b619f412f82570e950b760af815d06fd0b663a787690e920a9c2ac42d58ec20b543a7875d05af0d540fb42d58e9e057c0ae8e1b0e9a0a3c149874905a703b437042cb81163bda15bc15d0cc9076e124874883a7052c32f8b2c81a3))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc16984ca872b100401b837d0bc10e46250835d1d0d0e161ab81f68707057c0ad82570e4d0e06089854d1dfa0ddc144437f80de11840e0436f816a00a21b6c2a903ed0da618381b9148e093a0a9c06302a50ce601b81991e6e0e1a0fcc49b03f10cde0308de0866710ec1e584388203108c21340278202009a195c26d0cfd00360068e708633003474b4307801a2f7a177c00d1c7d0ba600685448223003408842df801a2d6a081c00d020503a600680e885bb00345d742d9801a304a16ac00d13e90b4e0068eae859f00346f242cb801a285a164c00d0cf50b160068efa8587003474c42bb801a374a15cc00d09550ade006854a851b00347414285801a38c213ec00d1c3109ee00689d684ef003434c4253801a1a72128c00d0a7d00a60068028849f00341f8420d82c62a2c0ca8a6c83eb16242664155829605520f8c5a1058907be24a84b883d3058c71541db82a234d20e8c0b316ad03fe1f680fe839b00dc19b41af943229920c6c4a31c65015e0868056813300340f680991c5905562cf89b082770b6c5d4412f833a2d7a08cc5a1168503fe291841881a30674481405181922c1a011c025181e306c0c98b74802b02640ae8051002a387407f805100460164068873b0d5a053c1ab8e530e59034606882b701fd008e07f80d102ba1994068818d07d2008c1888b3100a21cc439b8307197103fe08c80ff031a0b2c39f80510e5a0b5c39d411982ba03fc0c682cb07b60fa40f440ff82ba03fc0f1846503c2014404c815b18fe31ac0f881190d9a1ae4097870b06aa1b22097c1510d91046608c814f029a1f2a08cc15b00a231ac0ae8c7f025e2b1c0388119027616a42d587ca82771f3c2d68808823302640f7801504fa07c413d8051057604ec08c87cf0f2e0944404411986b2175207fc051025e03fc00a80990576057c0ad815d0d5a1cfc39680a1092a05342d58e5d18fe31ac563861504f609f409d866106321c9a07fc01500a202640ae8e1c802b057c0ae80d11c3603fc08c872900a200540ed411982ba078c0af815d01a2386c07f86b500a20264232847f0f6612541ac8bab0f3d03fe0af815d01a2386c07f81cd02be05740688e1b0f5e057c0ae80d11c361e7c02881f681ff057c0ae80d11c36014402c87af035e07dc3cf405182be05740688e1b00a204640aa80ff0522073402c81ae81ff014408c80ff0f9601641a487be835f1ebc1a487a282ab04640e8873b00a20d541a4873f00b21cc208cc1d103ea1a840af815d01a2386c3948099035e125425882bb07b60fa40ad8487041a09dc13a872d0b5604645c28c151556322c021818f07f6119c3828155034a10b4315420d87d20f6c0e881af0962121c0af815d01a2386c0fa872900a202ec64f8c1902321a3c5c441f5835e12c40e883db07d205740f4c4871b2d06be0e88051031a057c0ae80d11c36008c1f4820d03d206bc02c824f06222cc40fa879f02a21eba0d7c09907b60fa40ae87b3090e06bc648424f83d20634068805102be057470d809900460fa402c8311166207d43d787a31b7e1eaa106c05103a2057c0ae80d11c360d8c16941f581320a443df86390f8d07a60e88051031a057c0ae80d11c36026401183e90e521cfc02c873106222cc431c81e883a30144165818c839b1ecc1aa87ae81ff1f3c1aa87ca80a3014407f81cd05220a3c12981d10e4907a61298736839b073402880990f96094c39681f50fa5075e0ad8256839b03fc068805102ba1ae414886650d5903fe0af815d01a2386c3db815f02ba034470d86b500a207343cf814d03a21db413682a305921ca430d85d301fd074e5e181c9176d03fe0c6811702be05740688e1b013211fc0f4807101fe2a6a0e6c0d102be057470d85a70f3d01460e981d100a2074c0e8815f02ba034470d80990d6a1ecc3b687af029a1254151835b0e520734799826d0f6d014604c815d05220a3c3be86b10e4a1dfc15c805083a707443e7815f02ba034470d879f0ede0a5c39686b90f96053c04c8495014205741ad83c71e521964232848d08e207a2028c1511dee078c038805083a303b40c6c2cf03a2063410687ca831b057c0ae80d11c360a3416f81d1031a0a4c0eb418d82be05740688e1b051a0b7c2d681d105860ed416781d3031a026415d815b0dce1bec1aa827504f212540f18c6708ca19cc12783ee83a707440ae80d103a6199414241d383a61f2a142c1d103a608360ae81e308ca08320e9c28d031a057c0ae80d11c36026415d815b05be0ed416185ad059e0a1437386e50df609e424a8355164a074c329428582be05740688e1b051a0b7c16785ad0586026414987b3092a0a1423283551cc10b3e12981d0858705440a586ea857316b42d487ce851b07440ae828d0f961bdc12988090b563c040af815d01a2386c4f787ae851b0744129828508ca382c106c099041a1baa142c2ef03a1094e15b80d083a306340af815d01a2386c04c815b03a21ca436e873b01fa052c129812f18d609f40f882850e4e09443964285813207bc0f883b5057604ec2d6872c84a7057c0ae80d11c360b543964251876a026415d815f02b616b4774861503a70c6433041d1831a057c0ae80d11c3602640d786e703a20aa43cf41d19e7a076a0c6c1d302be05740688e1b03a2034404c815d03c6119423f818d0dd61f2c106c7cf0296) (q (ReplayFast.packedGroup 6 0x2e8c0c98c7c876f067c0ca8b8285c725244ab8aed111d05a60b4896904ca257214ec16b03060a160b183b6823f25442828948809f35743138bf4801b15c414e847516820d8c027811f001a29bc2a980cd13a239b4227411f86c62d042b8829d0a2a25541f885af099a127c2508b26809f0d8c28a8571053a16bc5a08015034a02ec60e8b8d05c612f421e800d023e0a1471c8423079a31ac2bc8cc3031e0ffc681804e85c70d8c14e85af034a12c405d8e3b09ca32fa006c4c10806130c711842100190a762b8829d098613042018b41038e10f40068a6f05c6154c245845505fe113e2ac81c915b2307a171c57116820a7420184c3098210f400681a5017632ec08f8a67146232e418b82ff1969047e17a85ef023d0a765a0857106c6255428a829d090a29ba14ec3630a2a25540fa8b410ae206940e384b101763954644828b09ca0a7404383f1089e01642ab82e30605155e1798dd889cb30745c6855707f200bc2f784e518d5166e6228ba1033a35122cccaff1562072453642838506037c117454d8a9a2cea2cbc1111a3d16465cf8d2d033a30ea2c5c91d126e243444285a713dd002618180091bb106c60d88ef285a3349c1928be2847b307c669823d192d098613082d08ae30d8c2b884c88afb222443d826710fd15ee1fc802f0af504060808e4f059d13960cb84e48af70674114457185f6299c17f83630956133c6cb429d853a15c4457829f117d15e6022804318ed15de15f824f0a5e0f3412c457594822b8c0ec8a6485a30404015827105a115ce484892304ce24fa2abcc1d197e2e340ce85568ae30a4415588b6856733d4656852b19f10a7615482b3053a278a2b6c1790a6906965a08ddd13a225d41b18445060638240d2455999060c5c6404557983a32fc5c68cb707f200bc114411f838e30746358b8d196a047c1188ab9197915563108bcc8aa7308c0e48c8483a7395c0e981d5039e30522a8c1c71e42154229ac47508f6094429a405b80b630745e481d9198101ce2d7807285bf16bc23d82de8aa32aa47768a408a9714bc12c45478806122a20cc1a108421062298c0ef059d0cde01c833687630af41ca83b10a61151618b8bfa8a7f16bc26340978866025a29ec4271bf114ee0a180c683eb15f40fa453988e6060229bc5370866045229bc0c5028914d629783948a67052c0a38834830f0e541db852f030d14c62a3824e84c7098c4f840e181c237e2297c5250a46093a296c3550a59117622e83948a5b0d5c43245218c5a080a28ec35510a914660358a7a8a2b050c06640b980ce02e2285c5850b2a131a283c48b0a7a093a281c4510876122a1dec301019d0b5600a85af05aa131a1b5c5070a0509560b58163079a0954228824e801b0054055800d094639544aa83bd06d5141e15588228a072074159886089f72ab415482ab11150aee01c82bb066e11ca1c5c063011d042e23d85af0216156c1c543339d8a0cca112c225049d13ce2b08422868b0d141b242b7802a0ada272c0430826285215bc2b705150e4e219809287170edc127438981b600a209ac6570ca619143238389071615d409a839284c7098c4ea44dd95f2251434d89488937126c55144d798462f440ea8cba873f0ba41cf44d58afe163c26544d39c2a32c225ccefd15e512de2a0811489572fe424ccf4719c60c5c668436186c236e224bc2bf0289124607380ef013112160558144890706ec0878ea7040911ce023814488e30d2c6cf446f881e04940a2446b8a8615aa233c0b715190e8e0358144861f0c44187845d074511860fe8e5e82030984475802b04ce23ba004c0090201042e004810a88a30024228443b80123aea0dec009037910e60048abc85bb002416e4433801237b2213c00909c9108e00484dc8833002459c440f8012292a1f8c00913810fb60048a3c87cf002454243cd801212421dfc00913f90aee00482ba81c3002407043bd801215c20ffc00903fd023e004808e876f002470042538012094a1d8c0091ba1036600480d8872b00242cb4145801205120d8ca0703610dd608483a9025905260a482931392388201ec271164500265098add077a0eac575803d15860f340cc802f00120e541c385eb0b920dd46e283e686eb002456183cd03320ef456e83ab0a9e0de400483870bd61724200802f07a237141ba840e872b0ef456e83ab0a9e00f456183cd033200bc0048b2907620ffc0b385eb0bd2172433385030a562b8417d8dc516350de626a8394807b0f3471e83ed06f20efc570803d149e29741db832314a90efe1de8add07da0eb41bc8e3d077e0c040768f1f07ca0c3456543ed95fa2b721e6c3ed15c20bfc53b830115060c941e643ed885a00f41e6ca3b06f30de456e43b7880200241db819d009e02ec2008009077e0f340ce85830bce16e42c543eb87ae111a1f3c009154e2ca420083d087c300bc76343d9817a03421e8c02f14490f3e1ef8512846700bc77a862304650f2e3458233805e010c0c7805480132b0c1e583cf0b2200242028c5304650f3e2c8816b04b608cc1e5c3cb1526090453943cb848608fc58c42339a4617dc535823314e5000e13a800287930ffc11e8506878f09c44ec432b82a2146c19543bb8cb2123418443b987ca0f5c24343b78086011451143b189aa135c58f8af115dd0ebe2d78858841b1de410643a18b5e) (ReplayFast.packedGroup 6 0x1bc1e341cf88aa14ba0c9c45b076e073c2c9819f03263192304c069028917ee2fd8923054623ea303c07b00fe207c0fb881c8c032c5458b835d099d126e46c88c311aa209424d88cc81e3233c4988917125620cc07889248bf70abc15588ee87070e0c465449b8b4a126a2fbc4a90afa09bc25280790be30f0c6d285e38612180405088e28bc310cc04845df8846355a15bc01516ba0adc0dc824e8bbb28ac12445a18946088a29ec937123a09b447a4411875a14f406543e39bd639bc41a416982d20f8a13bc41104ed13960bf84e482db14bc0be825a811f232c46388c502da2322031c0631e46023a137c82b107109ae135826f12911476618851d0b42330a2ecc343016a399a2ebcc231726066465445d58bfe32a22e9c4931229172e03f807b10310ec629783b08b7b002404a419780f6065c22dc45b033e064c5e04421884239120cbcbe516da065c5de4245848a343a2dbc4951e5116861218c1c8a3b30c4650436186b21472117c4391d4a08ba061c93706b620e2039c0c300e626a2150c5a106c227b415089dc8b4f0d644fb45a186c20ab414989e48adb15b42d0886f06a627ea2d0c34f06b621a22cec355069626d22cbcd83191e35cc3038d0a8af320cc48b8385125515c608883a68adb21cc501835113fd155e1a4896e89d723bc57488f488b323b427588f4861b1164186455391de141447a431d855a07da052c31d0149117662f842288b3116422e4537905223dc1ad88f489ff26ec59189a889d723ec0aa88788997363c1ab8355106d129e5818c250a39127647a88f1069e23da241c9cb069226da19ec33d1dde39ca231cbb7183e0c7c6104441842e3cd21e3c9cd075d0c7618e8ecb17b10c7618e83c687d711e4297801d08750f862d184fe878f0c845e543af94b6366c579438b87be0faa1b1c1e108ae01d21b0c8b111820a5445c4319970e28ba18bc87511aa236c0aa88c885730ae4103430f97ae30a40ea8cbe85df3b7c16442b187a631d2146c52f04b50a2e1f2864a80a317bc21580508513334c672831f17b50a16291852505b23c0a141cca7178e0c7c651427d872e0e2a13bc19d07c109a600a83188267169c099412382b2048a111cf0b05dd075e00a8276815f02bc24141a589d60a0a0c2c47b08ea0054127417f82d60a120b7c19702dd04fe531831a804b37cc2198585099500861e389d304d227aa004c363004a00245a08021034a005409f801b02fe11dc23e81df0a5e395412e85ef1cce154a0bfc0250042135412c40e3802a0b0a06fc1d70a950036006818480430d8c0bf84c90012057c09f80250042037c5a082ff057e1a3404580e30446110413e83af07660c3c2554225844a2f647258bd0844b0894664832919d90896193832519a107e66f1863703f226f40d6830508c505fe01280091682057c23e84770a5e0afc12d80db051a04fc0bf84c5097e14da080cc390cea346a039c9ed056222e202bcdfd074d0096012844503560096012800908fe015c039826080d724bc480891680af00245a0806b004a040417f85bf0112020c045847f0b5e0d841b1843d16660bec1d78b91093a380c727856d049e00a402b83ad195904060048363094d01ae004806b004b38d414485bf062e08941b1802500122d0404584a9094a15cc2be8089010601c41448b91165a19542ed8cff05f62554080815d05161c22012c36304c200245a0808301160a2417f89751cf6009429883b307d23014435422586c6155c18b82890b7e00245a080890106022c17f857105c62e4400a8009087a2ccc17d89551c9e089401445719a2a343c1918d0c844b0054112828a8adb0fa460284aa8ab3165c0a2431780120a242618015062e0984073813e862f0a2426180091682022c2ac8a3105fe0ecc6908d1d062e349a2acc2fb14cd155e14485bf1e9114de1ca80c50012022c1d882e901b214da195cae306522902144cd9506562d0400481df06c607d414442c5802a0b122a2c8bd04d222aa195c0091682022c0d882e3076632f2171c32b05c510d648588fd04ce2442168c2d11a3901ce1b1807286572e04156829312250b8e445887d10fd0a264aa828a844b06e41128288830b35cc6ae831f180501ae23f8d94809f01ac0e2400d809e189c2a2400980120d8c0c282bf1a72033406780a7015200e4171400986c6061469c8009001a033405380a90a6213720c2c363001a061446580090656236413688c5057e1c145a08e7b071b10cc298432b801a0614465838d001300242228185001a23644658435001306ac00442e38586025a004c3630012061400688d5030a003446d88d911961c140668e7b11a2029c195853105860b8a242c2a711b501662d7816b02c6056c2b640098a2a39ec5a080590b5e13240fa89d1001110d60c2800d085a25d446a88cd02a20d2431288d0871314144654155854205521c1c8cd11aa0d24282424b886a3b140e641858316155c0d7824b0842061419b8ab2830b11cc2428184849706bc0068f4902d2092c1c18363168239ec21980390712095a2abce350322062c2f78363168236542a9c9d1060509be137826b12d113962398184810f110412740818102021c014449f88463c7a245c5ef060509ae13582710055113e1a3850487e30fc42278c4703322e8a227c19b033e2dda1f8cd13186e06745ce43b7876e))) (q (ReplayFast.packedGroup 6 0x32d418f8cb886f70dec69b445d825a37d4027445b85360b8a091c1231d79113e2678a908863156c2b0850902fd10762b0845d0a25105650f8679092a263421888e0829316ac0a443c78a5a0f1a101cedb06c908067268ce883af080c0eb82010b1e162404c80db09dd0fde6118ceb033a2e4a1f5c09904090f860348a62879717cc76e434f869e0d6c42d435386a6279a1e3c5a710c60d2c432436f8ada13e443840b181620dba1dbcd5d0cea315a1d8ce0f09150e664428835126a239c1f0893687070e64557417f82fe0c1a1bdc5cd17dd0dae093814486c30afc24083ea863b2b245a8837d16950b7e03c869685430a8416f429b8b860b540ce829a862f109c6fe42df8b36311433a8d3285ab31846088c4e853736446b4837d1b1501060208d48851f0a6c4f6828f13c90a1e21884b4850b360c6c4837d1ab909ae4958917125a0d5428242659bea2c72131c53711ee23d441488dd092a1052125c37b146a2fca116c4551a3d08a622a833b0ab1086e1b0885683eb36ec52b418382f60b720c0c26b04c505be10b8dcf0b0e0a1a00dc18302fe150c0b581630306060429c817f0032006c25b41298332067c62e410391da21e414988ee80ef0ba41d34025804a01dc08181a901da05bc24d8102820b140451c802a8207009400a810303ea04a423d8475051a0b540048077020604a4075802503ea069c56083930322005423d8475051a086c0968c2f1bea041473a8a4d03a6023a10dc00900ee040c09480eb004a2b041c9819108ea12c40938193028a2cf40e9824a825307d4012812900ee040c012821b0322069c26984c91196113c46a421b8b5e04ac74641f581da01da094c1a90451040e012810300ee03b40d381910a220394094800903ea290c6fc8261090a14f412b822d0af2382c77e89231232246c2748b9683eb009403b80ed034e0644075812903ea0f1c16841f58a22002455d83930b322592081c07701d604a400a84d503ea04b4617810305ee01320fac02500ee03ac00481250796024a094c077004a04a40768f1b0322069c2428b8d18d614746de83d1183904a601281a900ee00940948f0304b603b4130419381ca03ac0938099028904a60948077004a03b4288819109a62592094c12b00ed01ae132857c804300840354077802a01dc142847b08ea0a34094802505aa086c004801500ee0a1423d8475051a11fc09483b1004a06a40b48a9103ea0d1c1ae84bf099e2fdc0c985f683eb16bc00a81f51b460b7a10dc01500ee0a1423d8475051a04a4012821b05ab06a4130421b804a06a403b85af004a086c1ae8dc2843701dc142847f075a04a4004801508f611d414681690762009410d85c11d46064c2f1421b952a2d3c267821a850b00940d4828482df05bc1304285804a01dc09482d504530984781825a8437044c6cd821b0a9904a601281a9025107b668d837d1a4904a603b83b1025222d40f6847f00122f1c1ae85cb070507b61d888b505ee07b430081e683db009403b85af098e12841d88228832f21fc03c882e82530094094416f802a0a1412d407780ee00940d48009002a0dac0cb831d02de119423b847d051a09bc2b984a90afa167c25280790f0a10d418b850a82df0c740cb836b004a06a41d8800909623c0c12d826f0afa01e41d98bf5177e302c5b8850b07ee07b40b7431d893601da0cbc36b004a06a41d880090d0a096c45a826f095215f41ab80790766300a03bc0250762002403b834706d606a418e81970c0e0ecc5ea436b804a064203bc02503520ec40048685116a096c0b48197076e0ecc03b8bec84cb15141388265115901de0b4826f00ee15f20cbc4fb032e0daa18ec87511b6232c18e88d48763002420e8df7004a10740c88071001200540d485bd08ee11f40ef8d7508b60a342b9857d095209bc0a38357076229fa24dc1c7004a126a20ec02508390ec632f861d0cb2123454483b08a1700241a3835d0bed116e01281910b7a071c22d43cb80be0f2a26ac025099110760048e7d00be01841e5c50b02890ec64708eb7105d0096180802484bf097c01589af04ce26721d0ca371b310cde01589a904ce266a18bc1b31ae9098e46588d904da2312128c2510ad1097e131825f04da276a0e7cbc9197602f45c64025834200940e7833704c20c5a19bc01504b6148c20e82d909a90c5e0e781c70046306c6518b8b18d20f2c0e641cf862e00940d08015044a100c45a82610636073c12d43178342009400483370072024c02f8433092e0ade1308ac0804b0684011801501da0c5c1d0802503d611dc2608403097a002400a843d076615dc168826f0afa12a403c835718050096004831701da06840118e7d00c2009425e840318b6002400a83a1087a0ecc1f182b705c634fa18bc1a10046039c07785a101da002404a82250982100c25e8465002a10f445a8593057e095c29a83b1042e074c18b459384de15f425480790b25178e1f185f68747019c1d1459386ae053c1e186550cb218cc246832d0bc60c24182809b0be912162fd88c5090a232a1c4c38911a90d4644e881b06a2225a1d8c01508ae0ec4316449b8252116e258824a878f0d7417b8229825206a400484b119462e2c6348caf178e32941fb802d045205bc0f6831f00f6126a125cca318d232bc60d80f90826092a0aac835103220ec0aa882c80df) (q (ReplayFast.packedGroup 6 0xb8c0e740b983f602e2094c1291766066c5be404185c601020b0c3030bde00920afc8ed11f60a5447741599ade2eb462b8a8f1b0d042e23a810a8007072400140e9802a03a20abc15b0861052600a82b8802300444af40b5816a269209fc5510ae903d62d480f480af0ba402b4123872e0aea085c15b021504860af8254823f00e423740ef82b20da2001c239000501b625784a8809b100c21f824e804f08ac11b401185460a5c15789e2801b009c00884890462153c1dc800d063201345828dfd0362132c08f404d8022009c244800d063208c41dc8465002a0d1c17e82f706ca03b407780e71bfa025405881b1145a051402682030d2a123c6288399075a287c2a4895909090136026822900da391c089803f14f6074c0b088ce80ef0eb4548400d8022009c77880ed012a0ee45828015145a04840d5840305960bec00683b91bfa2c1407380ed056212242b283ad0a06104403b8527027a05da090cddb0355047e1bc8c22822b225444e889f03b6206a049c457176a3a8a013c01101260c6401380950a3a00ac08a8c1b19422f1c0ea821b023d04560c0830f0a5630b466181d517b5024e0088027012a0b2477881ab1bb60c6a026c22d0c120c4a013c0110772122408a8039159e054c5988eb3024a00e4049805f092e013410d8026809b2c740958334804f01340908537024614144d189c71386009c4ce41238056097c1338157132d048619b84fe8237046c1aa83571095046e424835912f504565828115025a04241168a90822b004424483b9022a3b9c08d8f2103263a8a08dc011077212241d481151dce074c11b894712a220fc4a9894f0a2e040c4a0411581ca03ac58e81011d66026422b8b3c82030efc58e404d928e25344a5894f004e2512008c04d01da0042057c10103da34aa03ac20919750136008804d051602bc0158075022a37340d8852c822b03940d0836301b705ac0b1825280eb0a2c05784650256078422b807501b6040e160819281b706ac0d88262815f005411b8b1d01b608ac0758107092e02c41b283c7009d01ce0b581a0809b01341608481002203ac0728b0500e6077c12981d680e70b0407280eb013200540f0837514b6064c628820705de080c285826105a10136026851d0435013603982c9009901ce02680111de2071c027821f19de33241be8ce719d2037478e83a90a6a0782027c13f18b209041218c42809b120428e823308ca098a014c48b032100861d982b28023013c0088dcd07660a2c0108b0508ca37f402680290a3a098a026c3f1053601ca014c465009e0084008828b1b9a02bc0d88b1d046e1162008c021009e11942408121090200a400a84790a5e0afc010804f0a960a3408d80db049605f411080f30022120470783a108ca00540d881e1099611840fd843b028a04541cf8305009a14742a9404d899614f425283c30caa18cc1968197096e09b40818cbc805300840278465009a120401481218a3a08cc131404d8042013c130828b076637341158237043616442a94029890200840278261015e08cc30784cb020613aa010cb05009e071c12480290432085c02682490052085c10c804f00422c1400a847909020c1c15f801501de0a342f083b1084a13e2014c04f00420924582846500520f5c2408a2d0bba0ecc07783810bc20fbc548402984660ddc2658399005201ac482826f082e105446f826711d100a66518cab19660df41db402184922c1402781c70042086410b8029009b37341d98dfd0542116c02040298492086400a811a8043013c12480210582036c58280ef092205142f081a500520b3414585b1076608bc293839516e60484098402984920b042488145034a03bc2f08377009e008406d8b05090201341248231038e00540f08123036206d42ee802909ce00fc0a4816104d50526160843b029212b41b285d4809b111c707838b083e013413d402185822c140358491004205141bb80fb02da08cc240840307660a6a119c1b11c1e008a0b6c4cb0952241413785a905bd04fe62c82451871046e23c848102da0c1a06fc241047e3182027c015027e046c15f823303be115c1b181a709020c1c06f82210a1e013c0338144846708cc1d081e085930bfc0d5413f84660e845828bb1035606840f0843f05f60c040c481b51dde04fa140c365078e32a2119c281051628b407785e106c5058616a8a0902c217ac2e480550b8501de07780150a62044403b8069061605141e38163159228a4540831d04650a062a681e108f2092406d801501de0b240d082810a16013a2a6ce7d00c20b26077848108f2092406d80150356068421f830716a6086410e82c903c2142c79581c48a1706d428542c9801e047416480cb075a31421b1c363035502be05781b31cfa07820d3c43f02f305e40d3454586063cc40d343d997aa33d46138b9507b2335a2a1c3c715a914de4cf89ad1332009c4d54345972a02f45ea42f185e20d12164c2c903110dbe1b784a680ef044403b434f869e217a1f7ca5b03c10ede472892d110620cc48b849506b2051c1f74149903220dc4168149105d0de66778cc906f2339a142c285076d087e10d821e867b2bcc19e434f869e217229aca5b063514b647d88f319f1142e0ba802889f307842878af300ce080a277c3bb0781135620b88e8896f222403c883889370a0429c44859792) (ReplayFast.packedGroup 6 0xada00cc01b02c605ac00080e5002a00640408e4f003a0be428a401d8036058c0b581a88037000400d80ed01d6039400e80ce80370004076801b00310076162811e8037031408f40198002031c05380a901c5004e02d851903a5000600085150002058c0b582f71c9e0c0415f80130352006404180150a620ada00cc53b000325d400c8e3d05e60bfc17e8001003604a400480bb0532013c0cb401b8026006c00c80891b5a0f5460283d71bfa0bf41d689550195006e00c82fd019d00664ba8013003a00540418019004e004c00e80890002006400d8009081e283401480ab02fe0a641308d268037006400a8013003a02241d6801b0d1a0e6c05a81108037004c00080150032007404480830036009c014c40f141a02ac0bf80290b7e008a00dc013002a006400e80830036009e73d85308037004c0008019003a0eb41d985410112071c0048f1d081e2ec46d3810d074e006c6db8e6c803b0064067401b803600541818dd91c120f4c1ee8189051a0984013849d015d006e1ef838b1bb100660098015038e02ec180801901060224062840f059e00fc03b80130032022400a808305ee031420782cf1c9e036400083b3003a01ac0ef83610aca0fac00d406b8012000418081b100d601b65b4893b0b5224da035c01900260004180835f0112031400a8083028a0bdc20782cf1c9e078c1d9801d075a044c04b81b102d603ec0388347019a0344056806b0d2e01b2068c0711442162c1e086970ca621dc0fc8880819b0064062801301120c0417b840f046202ec068401980320d7c22781e1002500661d983ad00263b241af81eb03c22acc06383e108f2029c06581c506ee37ea000c013038e00240c589751de23a2c0668e7b1aa225540538d390a62369c50682c90276000422183e10196015c1d680ff0a2608dc0ab82848003004c77880cd014e39ec69c85311d1628346d389551aa225d40c581c7017604bc02b81e3099e00641d68000825f004c4ba8ef11cf6354409d82fb019a029c69c85311d1628344aa818b038e04bc02b80ff1e3d04ee2a281791bb104be00480bb025e2e946b08d4d189a01140b6412f847a055a000c2db027621ac000868b0399048e59f84f711f502b615f8ec90156020c08f853102f6393a04bc39d075901de5ca8cf5025e309a02bc4190355004e02b80130a2a01da009c09700ae0c040d8801312ea232c46a807110ea0d1c75086550bb6084c46488d9162623140628009015a064c0b4896102461122009c0570012025c18081b1017625d417b886d00263cf46cc823101a2057415f838c81a332bc5c58c1b01a232920aec06d120a01ac71285d31e8902b63878388812f015c69c8ef1019a029c0548531041d01de01c809680af002406780c70152029c17e80570a620fa41ed8e6d090e029202bc0cf05fa069418080c7036202ac5598077036a057459e837f07ba0f541f28057036501de06380ad014e2acc00483b914c637f40658076836b072c46a88c511b221d458988ca83670eb42fc41a59de2033a0cdc4e91302255a0cbcd87175a35bc0688c56825304a42c8419391b6233446a887511ae124c0a58e4883130f4c1e7417f84ae09642148e3882fb0ff42dd416d87fe372a0abc59d0905000e226800282ab11c42ab897a829316342b44141829e17c2090c5670019024e04981d280a3102402840f9869e27a41ad835281cf00e41c940d387762cba030c94916462542028c3b90a2501362048a430a19012642088491086213c069884c8083003c244401984b2161c2b8400f838e005402084090092159c23f800f05820064030851309c2138c27984ad07060d941e381a1186607f42cb8d3e8033005402080490812003c07382c108fe0064289826109e612b4140401980820124204800f02ae14242488148801f0054020804901ce11e423f8567081201440d581a100c2013421f816b0312058c20e800f060202d2007c01909c60ebc18981e109be003a073c5610ab611e4204854b051a138c0bf4051809211fc02085610ab6159c2048465053a03e411880e713a20bfc17e82f300a103e6130851318363284271838b1926064411c826281cf012402085610ab6159c00a8509060e039c56d83ec81cf012402085610ab60a742b38231184e33346378b9501f20f42030c47902ae142402681a28093012453c804080a30f6467440498082012422284c1097a177c58282c1057e16fc0124049835601042048b050a1a012401284c5097e05ac0f44041808211fc0064041802a0034020843d05b20144030821d049101860068041097a130421e8445160a014423e80e70492009450281210871010658280510282010473e806100be05140028248808300340a08b0500a207840d58041057a06cc1248025042e126a020c1ab0766071c150824903620ddc020414181da014206fc34519d10146582800d004a05ac0b180df02fa11dc23e8015009210f426082fb097a0b641e6854b04c22614210846717ee077c1414049804a119400a830302c206c428f80510856128c0248e770306077c0aa40df801a00941ae84c3097e13140be81b101be0e84098c0e501b5037e0f084cf02820ecc0b6813101be14041bd414182d6058c18b80e5032605b46fa81410259064e0b58163020629641d581f50a7105f668b800c82db14b4015415582aa)))) (q (q (ReplayFast.packedGroup 6 0x540bf80b1014e02d20bfc3c7197633ac6778ca90a560904015417d8b9601e400d40c7801e031a071c24709c6038a0a4ca2f0a8e10f42d78185097a0522006c001001905ee26983010baa32c45c58c1b1bd20fec17a8dcb008a329205cc0eb01ca3b9c75980b900ce00a20bcc28f1352268414a89be82e7026409a416f82de262a055c2fb05fe02ac012416f931e05cc0b7850482e700041ab885082df05bc4c9898b04e2345c472416f932626444c5816f128605e4136898301da263c0b988a482f300044c58179132105be000898b132221440b7898f03b6264c13680ed130505e60bc885082df262c4c8800110a205bc0bcc1db131d05be4528001131626444c9885104e209b413388e51306261c0d3898f187a26540778989153103be5a6816f01de373a0b9c2a905ad05c615581f680a7292402280528183160c0178b46800b0014060416d800a0e8a02bc00500ad059e002836a82c7001424f415f800a13920aec0050619042e002810a82b300142394157800a11420aac0050379054e0028432829300142134145800a108a0a1c00507d904fe00283cc827700141ca4135800a0512099c005030d038600280e0825f00141d181c4811f365c04741299a4e36240ac852b1b0d016600280e501d6049c02c410d801e078a071c265141902ae2508eef0bb101ce002810c80e311fc055400783720a32002cac1000e2b7c17f8004800f10b40b1816b057e01cc0d1813f015205a2002c163000e2b040ca800500e2299409f800702c6038c508400b801e0792003c073000e2b24195853b001d001e0038adf001601cc520400b95920c7c1928ad10ba22b52003c07306562b22002c07300162994002824314bd00160b18413159200140058a65006e197403985e514be29146d4824d000d002e039800a823f14ac0cf8436817b2f6405e8cec80bb05f402e400794ea001c0b8400387f6000a066c15500120332034c06901620c4208cc0911cc60252080c073023d039e03980e6817303b408040638002018a023c04701710456000815282230004412410d8746070207fc5cb003601e441240f58816294a071c3f90101036e039803902560302069c3650955020e0398039035204c4060407395b6020c564807301a62b9c1be8ad70256020c0028073007209246d340d381a6299206cc0010129034e0398ae70106001455f8adb0256020c5648037035e3ce42f486670792153c1d94083835e0004041807301a62b9c2c682bd0b0a0afc09580ed0ad62b1473a815f04762afa041c0830b2a050c6708e7d05e2316c2a140d382c605ac17f81a8810716542c28083099a058c0b582fd0049020e0b1816b05fe0092039cac100e6020c10680d301da0afc6918163057a0afc55f8ac5049a258c47f40d3857e0982041c073057e348c2c682bd0b0a0b0417f8083035e36dc5108ac115522afc5628275086901ce039816281a312ec22f83a48023004406889b312ae0a444d340d18a9e1a1c14f82ab133d033e01d8ace819b03344248349108903361a6835712d9032e1b381351c51031e2b38a43143903162298506818300042f040bb87fe00bc121819902cd02b658280ad03d6103404b40b58ade0dac61a8148815b02340f540ab96aa14fa046c12b0add022e056808b080e025a045c08b011a02ac2b740af86022b2a046c0ad080a022c0578b0b01da144c76784e31dce039406d808d01ca088c51081e2815f3c9404580ab83c6181405540ad83d6022e007808b077902ae18084aa815307ac053c001001d025e0468dac811304ac0f54083857e0a7401240818086063c01f405981620512019c033005e2daa02ac2a50546006e44e8083112a006c448850504ce228200dc8a1112a000440d814f00aa228c756865f0c3a194c6f1801b113e375430f8875111e016444680a103e2224c0b78449035a05ac0f940598922063202ac89500aa21d428282711141015600d889f112a14142d780551142099c4488445098e01640d4401b812e020445080011036053c59286590ce2194c25886dd112a045400d826d04ce223c4488089014e07bc1b884b5111a13c423282ed148e15fc2928250814f224c44a826711220ad46f185a9076a000440d842d0a522cac44684951be209e433040979142000440d814f164a197c30e88751baa2252040c8a10002206c0a78b250cbe18744518081111e187c44a408191462284000881b029e2c9432c8671010221d423682868103020444888a31142000440d814f164a19543348899112a046444980898002206c0a786df0db603d422481731119020645188a10002206c0a78b250cae1a0c44c84f70266225202ac8a100aa00041a8889d112e206c051814f0112025c05f40558662227404088a100aa000440d4055912e12b444680a1113a034c44b84ad111a0284250889f0b46123c2c7814f11362cbc70286570ca61964755842f0c8a378c24684d9018205ac021802d00aa096c2e288910b6a0b9c1c740978b4a123c5518b2f0ca6378c0a7848f0b1e0c847948895113e141413384a311222234454825a8113123432c8b2e81072274040c35506ae227c004881a80ef03dc518820080d707ec13e403f805e2ada014c1c3038202641df4027976e2dac0ce8bd6803b247c5918934803722740fb8894803325fc4b3400180320004076801b057e) (q (ReplayFast.packedGroup 6 0x6046594011801603940758029026a02640aa8003002603b40088ca11b2e0602014c1270006002c0768011005206046884029824a049c02f80138026039407584570051004e0768013001606040018ca100220f2c03a8cb280270004041400b8356111407280eb01da000418082fb006e000c050800b008601441b78cb28017000c17d830101ca03ac0768001002a02c41a18059026a04041df8e730026002c0244037802a074416e4031806200dc5ba4069897a01a2015c4450101004e0e38012803f3cbc5e34017926e00ac00b801e8057005c444802b127601b404a80ab11b2000441c80c301663b3407d82de816700ac000893b1072005c26a8888815b02b46e740ab805601b449d80171112052c055865f078902ae30e8a97124102564888921002e2224015893b05260b5a015c017111224840558095005502ae0558921002e22242d6800910721c7416980b3016a244414982e0816b0b4c5b083e7015a10f429340b3815611fc29f40ad8a4a03ba055c0091072005c44488d906ae0db449040179242005c46c80ab1072000c49f82ab070902ae490801711b202ac0018171127d005e00b80011071005e4908003002e23a40598384802f24840a880ad1276000c00b893e8167248449f8e7f054e3aa4074802a815b002441c8003127e24841c282a701da00aa055c00906aa24ea00fc889124224fc00f8936812b0a94705408b85fa010a043ca49199d00d621e8086805b00d45048b79005a2ee203ac19b12e5017e6a38c4503b22fb2022c2fb0355010e67480db007e011402182ff014e0c6c22a8148808b010c01f82ff01ba011478e8224808b08c401f82ff19922e4c17d8cd5008a308c19c8ca8807f33ac0218b9301ba308c1fb802f195200fc66482f319aa017c121852b0cdd017e1138cee8087010c02f8ceb19de308c1ff8b93195200fc05d8cc90bce16e408f809480bf339c0218cef05fe33241be82ff1992308c6778ca90bae19b2021cca919ce308c2eb804305fe10146648211193633a411a80d509b60e1c2f28603042a09cc03a82fb0116133c06d831a80872e4c61185d7195233ac01f8cc9081a0bcc66a8211193608d4060403f87ee308c2008b930086017c26b803e80bf00140958ce8800b00e400240439726010c0228c6d19aa06ac28f85ef02b60b6c1fb805f015600040c180db17a2029c07f40ab840203dc01c8a31022a032202fc2db00e20894095803900bd028607980030a2102561798cd480f30dcc19f404981be012202ec07900f6006a006c5650abe159c2a78143001a0bfc70684bd08ea06140a484d1027e2e2c6518cb3195630fc018837d00b900362b3800c80930124423408d80020432027c00f01e900ee000803b0256023201dc2ff05fa00ec4e884c880770bfc0d58001009e033c0e382f305fa00ec6d582ff0362132c094404f85920bcc17e800105fe06c404a803b1b56013c6938d871ade315c5d68d890a5609da04ac3e31c82132a049c48706ca115434a404182420102048c4030355023e27d8aa4811b00ec04a8091001e398a045ceef0679018e0318488806b00d4018803716cd020e07381d281030d740554073985a2e6c0408c7280d316042c78157145d019e4bd81f712cd015e004847f00ae0252031c0030129018626781e3159d017e002822480a3129c438826d01f1000e02b80ed00a201a4030801501ca03ac00183a90ac6157409381671e3a36ac02d80990162057c02f858f02c6131c0c888d70222235446188cd11a60fd479d405f80ae017a001c06901d6015c076806100c6038c09681091e26000c76789f880c7015c758812501d6039402b80ed00a201a4030801502a60404161809902b2018c7598ecf0051018e78c8af704ba008c047405780ae01a4033405780c2159c076805100d204b404681811959000e6138cf119ee321c65e800319390146030805701da01a468b805080bf0574052405780d201cc041801516163ac4092805f00c6125c102805680bf049407580e500be026408182c2805305b4014408381d601cc03080e301da062c0348eb100b609640d584dd02f501ce030856301da01cc0b181aa80e703b403480610b1e01cc12c8ecf09c602e45874073824e163c030855d0ac606840ff805680e333dc666832319d101a6053808b015a0184000801501da03940758ecf00d207ac78e8125161614fc09a80b101a501a60348d07026901860008073001e0184039808b00e202b400080150ade020c0f38605159601641b2407381da0184164851d01660004039816f1296214c4dd89a9014201ec1ab85ad09dd01ce05a812b075202cc000809302fe0f940398175037e074a039c3e5016601cc759417f82562c747598605014a3acc22b80b88127000477381750126016a0bac951129e20fc4a3894d06ae0c5205ac0b50add040e5058056816b003468b8060816702d40818175016615ba0bac103002a041c75981bb08d62a7c16140b38166040c62840b380c20054290817505b9018603080b500cf0004073406180c203b405a8181000202d403080ed0a3a252441f89510bfe1412030c061016a0004046813501ce00540e9845700ce2cf405982c2811b0494083801280c3023407680b500b6060428e8060816b02d40458071000200541b2800f00b215ba05ac0eb01ca022c03880ed0002) (ReplayFast.packedGroup 5 0x53c05183c30cb21234184800702f9007e02180230462130c0d884bf004a05ac00484b1003e20d441880310786194c32f8de30c3a2f9c413803517ee00b4231828316fe0a2432e852b066500d6004805710760b1c417403182a220ba00fc043004608c426181b1001200c4493807b0146007c05f8533029a001c43f401f924e028c03d84c3002a11942e7848d0c661964197832d060a007c02b8939002e396c01a401f803e118c2aa8bd68063008c1188043098606c405384bf004a0024232814f007e1c4c388807b0786050432986550cb217f4319848d065e0c24018809b026e04e404e809f040a06b40ee83870896179412485b3041601ac06b837d17b5008e02184c30362029c00480230a3a231441488f111ea00fe03d814f09ea0f0a011c043098a12fc012814502163b7200ac047014e005452182eb05e60bec17b804502c2008c05b826880470bcc01282fb05ee029c00481610a3e00fc1a081b11e2214740114015802a11ec2d7847505e6011c250802500961a041c88132808f0bcc7048024807b029c031403799ea2e5466b8b11184d00160038004806b27cc48e8d011229003e180800e80530d74021402390520d5c47a401d803a001c443401d800220dc08b801d121e03f449a806d12b22c0200ec933002e146c4968001106e051c00e88f709fa247c152826d14f900760118935123e389446b80ad120a0072011c93d123e0ab47058934801f008c006c2ff001a01dc038400d80020bfc00a80290806031c00780690082111421e84c1018a04ec01a8a43027e148c006824904c100d60078015006a1154073831a8053010c17f80368047010c17f8001004600a401bc49918e20892014c02b0081008e03880f7001e00ac6ed401380260066000811a8027004c003801a802725dc4bd811712ce019c282896700aa254c20d80190026171c4ad826712f9004e00a813d0226043c4bc853112fa25c401e82670196235c4ad82e502ed004646a801106ae0d54412800911ad00461d6801b11aa232c0fb85050526023c0c088c9088205a2005c4b914b5001e003808d0021001e00880e501d6001c0b981250151001e0038af30016004407680130046021451080d100060f541f28469012e3b9403c81788047004400581eb0027077c22b845c8017001c07280eb024e002c009845702e604ba009c01101da039478e81e080170224008400780220004007801103c603b400185110022041c0058015036e0b0c0ac8023020a071c00a8cb304c2001c1f980728023002c07280eb01da000400a8013000600441df8511016200a46cb8047004617ec00b80f10246330a014c51100ea))) (q (ReplayFast.packedGroup 4 0x4444668017014616942778007008900ae0d88013804a0c0402180cd099e004a012c0250012365a012c01f099d0086098803e8037001c01c804a8033002405240138012078a008ca31008d003600782fd0029000e053800d0022000c05380d90026006400d80130006029c06c8011001211946568bd500ba01f401683551252010c33c849305ee2e5466b819f00a5006e0098003014e036400d80250055006e0098003014e0364008801980fe2f52009c0090081004600180a700121194009801b004200d40a58019008616dc18082f70062012404881b1002200da010c003014e00240108041004b01745ea401f86ba007a000c0010049012e000811880930004049404180020102023c00100c1011600080fe807f000408e403d8002132a01ac001109100c6000883c805b0004410402b8002207a014c00106c90096567827e80470024000803c804300240008062803f003c00ac009099100362448009800e2c1400484bd003e0d1c00a83028013007c1a3800d1d0e16bc004802310ce1114053804d00410036011801f001200340d883e2801b007c01183470019008e00f8347002a00242508e41005613342d7804f0605007e014808b0086007c26181aa803f029c0218025003e042c026401f8086130c0d880a70012007c46a88cd104a) (q (ReplayFast.packedGroup 3 0x9fc0328021139a078c008806f00160cec27680e08027008c006c0030013004c003800d05fa0022006c0070012001c00781b1143617942da8007065200345c74013800a016c019800707f62dac007802717ae06ac0b2801d0966010c17e8bcb156a0bdc5e6400d800a0bdc0148cc506620c040434009864e010a003cb99000e00ec0038c2b005e003c38d8cfb05fa0bcc02180bd19b2014c1a5857a800f0014615802f001e1c6c67d801b17b2089417b802919b20cc452480530c5e01ec2f64005800e00140048013001a02ba009c01505fa001c0028018800f007c26780050012079468b8025002600541a3802b11aa) (ReplayFast.packedGroup 2 0x7001e06ac0d880050016010c00182fd0001000e0018c26800f000c0078cf48007000c003800d05fa036c00488b2801b003c0d5804303620032005c00300150016002801c801b001401e400b8966001a000c00d0072036c009800100e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22559 : (runProg 6 (evenMask 217) (s22559,get4 s22559 0) p22559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h46 h74 h76 h82 h88 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u74 Z595 74) 76) 108)
  have u80 := (R u108 (R u76 (R u74 Z604 74) 76) 108)
  have u68 := (R u108 (R u76 (R u74 Z606 74) 76) 108)
  have u92 := (R u108 (R u76 (R u74 Z607 74) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4696 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1176 u88 88),(R (R Z5869 u112 112) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2551 49),Z7016,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3542⟩,⟨⟨Z275,Z5065,Z275,Z275⟩,⟨Z1490,(R Z6206 u82 82),Z1490,Z1490⟩,⟨Z2797,(R (R Z7401 u24 24) u88 88),Z2797,Z2797⟩,Z3854⟩,⟨⟨(R u15 Z634 15),(R Z5240 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z6452 u92 92) u94 94),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2984,(R Z7571 u92 92),Z2984,Z2984⟩,Z4186⟩,⟨⟨Z964,(R Z5417 u124 124),Z964,Z964⟩,⟨(R (R (R Z2159 u10 10) u44 44) u46 46),(R (R (R Z6765 u24 24) u68 68) u88 88),(R (R (R Z2159 u10 10) u44 44) u46 46),(R (R (R Z2159 u10 10) u44 44) u46 46)⟩,⟨(R u127 Z3250 127),(R Z7814 u46 46),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4412⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1274,(R Z5994 u68 68),Z1274,Z1274⟩,⟨(R u113 Z2624 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3632⟩,⟨⟨(R u15 Z308 15),(R Z5086 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1510,Z6264,Z1510,Z1510⟩,⟨(R u127 Z2840 127),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3911⟩,⟨⟨(R (R Z696 u10 10) u46 46),(R (R Z5266 u96 96) u124 124),(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,⟨(R u38 Z1934 38),(R Z6554 u46 46),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3037 63),(R (R Z7663 u46 46) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4252⟩,⟨⟨(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),(R Z5525 u106 106),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92)⟩,⟨Z2343,(R (R (R Z6835 u46 46) u68 68) u94 94),Z2343,Z2343⟩,(R u63 Z3268 63),(R Z4472 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4787,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1301,(R (R Z6046 u24 24) u88 88),Z1301,Z1301⟩,⟨(R u100 Z2685 100),(R (R Z7240 u82 82) u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3716⟩,⟨⟨(R Z378 u24 24),(R Z5177 u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2896,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2896,Z2896⟩,(R Z4024 u106 106)⟩,⟨⟨(R u79 Z750 79),Z5313,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2027,Z6598,Z2027,Z2027⟩,⟨(R u127 Z3153 127),(R Z7717 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4304⟩,⟨⟨Z1072,(R Z5572 u107 107),Z1072,Z1072⟩,⟨(R (R Z2475 u44 44) u46 46),Z6929,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,Z3335,(R Z4524 u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4858 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1396,(R Z6172 u82 82),Z1396,Z1396⟩,⟨(R u113 Z2745 113),(R (R Z7289 u46 46) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3765⟩,⟨⟨(R u65 Z450 65),(R Z5211 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1736 u36 36),(R (R Z6392 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2946 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4130⟩,⟨⟨Z885,Z5360,Z885,Z885⟩,⟨Z2066,Z6706,Z2066,Z2066⟩,⟨Z3214,Z7753,Z3214,Z3214⟩,Z4358⟩,⟨⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z5661 u96 96) u124 124),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u113 Z2532 113),(R Z6975 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3460,(R Z4634 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4710 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1181,(R (R Z5962 u68 68) u82 82),Z1181,Z1181⟩,⟨(R u113 Z2572 113),Z7026,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3559⟩,⟨⟨Z285,(R Z5071 u124 124),Z285,Z285⟩,⟨(R Z1496 u94 94),(R (R Z6220 u46 46) u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2803 u102 102),(R (R Z7408 u24 24) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3866⟩,⟨⟨(R u79 Z648 79),Z5246,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1874 38),(R (R Z6480 u46 46) u92 92),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2998,Z7610,Z2998,Z2998⟩,Z4206⟩,⟨⟨Z969,(R Z5447 u106 106),Z969,Z969⟩,⟨(R Z2210 u44 44),(R (R (R Z6793 u24 24) u68 68) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7829 u46 46),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4770,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1283,(R Z6002 u68 68),Z1283,Z1283⟩,⟨(R u113 Z2635 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3641⟩,⟨⟨(R u79 Z331 79),(R Z5113 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1514,(R (R Z6294 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u127 Z2849 127),(R (R (R Z7505 u24 24) u88 88) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3978⟩,⟨⟨Z706,Z5289,Z706,Z706⟩,⟨(R u38 Z1943 38),Z6568,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3080,(R Z7671 u92 92),Z3080,Z3080⟩,Z4266⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R Z5535 u96 96) u106 106),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z2384,(R Z6856 u68 68),Z2384,Z2384⟩,(R u63 Z3272 63),(R Z4492 u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4795 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R Z6058 u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2700,(R (R Z7247 u82 82) u94 94),Z2700,Z2700⟩,Z3735⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z5196,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R Z1631 u24 24),(R (R Z6362 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2908 u88 88),(R (R Z7524 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,(R Z4034 u112 112)⟩,⟨⟨(R u15 Z761 15),(R Z5329 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z2032 38),Z6622,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3164 127),(R (R Z7729 u46 46) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4314⟩,⟨⟨Z1081,(R Z5579 u124 124),Z1081,Z1081⟩,⟨(R Z2479 u44 44),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3357,(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1403,(R Z6182 u82 82),Z1403,Z1403⟩,⟨(R u38 Z2761 38),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3774⟩,⟨⟨(R u74 Z491 74),(R Z5220 u124 124),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1789 u36 36),(R Z6404 u92 92),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2955 113),(R (R (R Z7548 u24 24) u46 46) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4144⟩,⟨⟨Z889,(R (R Z5371 u96 96) u124 124),Z889,Z889⟩,⟨Z2086,(R Z6715 u68 68),Z2086,Z2086⟩,⟨(R Z3225 u94 94),(R Z7763 u46 46),(R Z3225 u94 94),(R Z3225 u94 94)⟩,Z4366⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R Z5729 u96 96),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u113 Z2536 113),(R Z6982 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3493,(R Z4644 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4720 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1257,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1257,Z1257⟩,⟨(R u49 Z2597 49),(R (R Z7176 u82 82) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3596⟩,⟨⟨(R Z295 u102 102),Z5075,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1502,(R Z6230 u82 82),Z1502,Z1502⟩,⟨(R u63 Z2811 63),Z7472,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3876⟩,⟨⟨(R u79 Z659 79),(R Z5256 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1920 u102 102),(R Z6500 u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R (R Z7639 u46 46) u92 92) u94 94),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,Z4221⟩,⟨⟨Z974,(R Z5491 u106 106),Z974,Z974⟩,⟨Z2295,(R (R (R Z6797 u24 24) u68 68) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3258 127),(R Z7850 u46 46),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1288,(R Z6018 u68 68),Z1288,Z1288⟩,⟨Z2665,(R (R Z7216 u82 82) u94 94),Z2665,Z2665⟩,Z3671⟩,⟨⟨(R u79 Z341 79),(R Z5131 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1519,(R Z6302 u92 92),Z1519,Z1519⟩,⟨Z2859,(R (R (R Z7510 u24 24) u88 88) u92 92),Z2859,Z2859⟩,Z3994⟩,⟨⟨(R u15 Z727 15),(R Z5297 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1977,Z6576,Z1977,Z1977⟩,⟨(R Z3096 u44 44),(R Z7690 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4282⟩,⟨⟨Z1048,(R (R Z5540 u96 96) u124 124),Z1048,Z1048⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6870 u46 46) u68 68),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z4500 u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4806 u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1355,Z6068,Z1355,Z1355⟩,⟨(R u113 Z2727 113),(R Z7257 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3756⟩,⟨⟨(R u1 Z421 1),(R Z5202 u107 107),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6370 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2912,(R (R Z7529 u24 24) u88 88),Z2912,Z2912⟩,(R Z4044 u124 124)⟩,⟨⟨(R u15 Z768 15),(R Z5336 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2039,Z6650,Z2039,Z2039⟩,⟨Z3195,Z7741,Z3195,Z3195⟩,(R Z4328 u96 96)⟩,⟨⟨Z1085,(R Z5586 u124 124),Z1085,Z1085⟩,⟨(R u49 Z2524 49),(R (R Z6952 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395,(R Z4544 u96 96)⟩⟩,⟨⟨⟨Z247,(R Z4901 u124 124),Z247,Z247⟩,⟨Z1412,(R (R Z6190 u82 82) u94 94),Z1412,Z1412⟩,⟨(R u38 Z2769 38),(R (R Z7317 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3823⟩,⟨⟨(R u74 Z502 74),Z5227,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u100 Z1845 100),Z6414,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2965,(R (R (R Z7553 u24 24) u46 46) u88 88),Z2965,Z2965⟩,(R Z4164 u106 106)⟩,⟨⟨Z941,(R Z5400 u106 106),Z941,Z941⟩,⟨Z2128,(R (R Z6727 u46 46) u68 68),Z2128,Z2128⟩,⟨(R Z3229 u94 94),Z7797,(R Z3229 u94 94),(R Z3229 u94 94)⟩,(R Z4380 u96 96)⟩,⟨⟨Z1142,(R (R (R Z5748 u96 96) u112 112) u124 124),Z1142,Z1142⟩,⟨(R u113 Z2540 113),Z6993,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3500,(R (R Z4660 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4751,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1265,(R (R Z5982 u68 68) u92 92),Z1265,Z1265⟩,⟨(R u49 Z2609 49),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3617⟩,⟨⟨(R Z299 u102 102),(R Z5081 u106 106),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1506,Z6244,Z1506,Z1506⟩,⟨(R u63 Z2823 63),(R (R Z7493 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3881⟩,⟨⟨(R Z692 u10 10),(R (R Z5262 u96 96) u107 107),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u38 Z1927 38),(R Z6532 u94 94),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z3018,(R Z7644 u92 92),Z3018,Z3018⟩,(R Z4238 u112 112)⟩,⟨⟨Z984,(R Z5510 u96 96),Z984,Z984⟩,⟨Z2328,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2328,Z2328⟩,Z3264,Z4460⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4782 u124 124),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1293,(R Z6034 u82 82),Z1293,Z1293⟩,⟨(R Z2672 u36 36),(R (R Z7231 u82 82) u92 92),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3682⟩,⟨⟨Z349,(R (R Z5141 u96 96) u106 106),Z349,Z349⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6342,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2884 u24 24),(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩,(R Z4006 u96 96)⟩,⟨⟨(R u15 Z735 15),(R Z5309 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2002,(R Z6588 u46 46),Z2002,Z2002⟩,⟨(R u63 Z3137 63),(R (R Z7708 u46 46) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4296⟩,⟨⟨Z1058,(R Z5564 u124 124),Z1058,Z1058⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6907 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3320,(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4824 u124 124),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1390 u75 75) u92 92),Z6090,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u113 Z2738 113),(R Z7277 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3761⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5206 u124 124),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6380 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2927 49),(R (R Z7537 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4124⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5341 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2046 38),Z6670,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3203 u46 46),Z7747,(R Z3203 u46 46),(R Z3203 u46 46)⟩,Z4350⟩,⟨⟨Z1095,(R (R Z5636 u106 106) u124 124),Z1095,Z1095⟩,⟨(R u113 Z2528 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3451,(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u38 Z262 38),Z5059,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1456,(R Z6198 u82 82),Z1456,Z1456⟩,⟨Z2788,(R Z7346 u94 94),Z2788,Z2788⟩,Z3831⟩,⟨⟨(R u15 Z531 15),(R Z5233 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1850 100),Z6442,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2978,(R (R (R Z7563 u24 24) u46 46) u88 88),Z2978,Z2978⟩,(R Z4176 u112 112)⟩,⟨⟨Z952,Z5409,Z952,Z952⟩,⟨(R Z2134 u106 106),(R (R Z6754 u68 68) u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3241 63),Z7805,(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4401⟩,⟨⟨Z1155,(R (R Z5833 u112 112) u124 124),Z1155,Z1155⟩,⟨(R u49 Z2545 49),Z7009,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3521,(R Z4676 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4700,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1177 u88 88),(R Z5870 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2568 113),(R Z7018 u46 46),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3553⟩,⟨⟨Z276,(R Z5066 u106 106),Z276,Z276⟩,⟨Z1492,(R Z6208 u82 82),Z1492,Z1492⟩,⟨(R Z2800 u102 102),(R (R Z7403 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3860⟩,⟨⟨(R u79 Z645 79),(R Z5243 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 (R Z1867 u68 68) 100),(R Z6456 u92 92),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨Z2987,(R Z7577 u92 92),Z2987,Z2987⟩,Z4188⟩,⟨⟨Z965,(R Z5424 u106 106),Z965,Z965⟩,⟨(R (R (R Z2162 u10 10) u44 44) u46 46),(R (R Z6768 u68 68) u94 94),(R (R (R Z2162 u10 10) u44 44) u46 46),(R (R (R Z2162 u10 10) u44 44) u46 46)⟩,⟨(R u127 Z3251 127),(R Z7819 u46 46),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4767,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1277,(R Z5996 u68 68),Z1277,Z1277⟩,⟨(R u113 Z2632 113),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3633⟩,⟨⟨(R u15 Z309 15),Z5087,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1511,Z6272,Z1511,Z1511⟩,⟨(R u127 Z2841 127),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z3930 u96 96)⟩,⟨⟨(R (R Z697 u10 10) u46 46),(R Z5267 u96 96),(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨(R u38 Z1936 38),Z6558,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z3057 127),(R Z7665 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4254⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z5528 u112 112),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2344,(R (R Z6836 u68 68) u94 94),Z2344,Z2344⟩,(R u63 Z3269 63),Z4482⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4788 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1303,(R (R Z6048 u24 24) u88 88),Z1303,Z1303⟩,⟨(R u100 Z2689 100),(R (R Z7241 u82 82) u94 94),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3718⟩,⟨⟨(R Z379 u24 24),Z5193,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1628 u24 24),(R (R (R Z6356 u24 24) u88 88) u92 92),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2897,(R (R (R Z7521 u24 24) u88 88) u94 94),Z2897,Z2897⟩,(R Z4028 u107 107)⟩,⟨⟨(R u79 Z754 79),(R Z5320 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2028,Z6600,Z2028,Z2028⟩,⟨(R u127 Z3154 127),(R (R Z7719 u46 46) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4306 u124 124)⟩,⟨⟨Z1074,(R (R Z5573 u107 107) u112 112),Z1074,Z1074⟩,⟨(R (R Z2476 u44 44) u46 46),(R (R Z6932 u24 24) u88 88),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3341,(R (R Z4528 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4879 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1398,(R Z6174 u82 82),Z1398,Z1398⟩,⟨Z2750,(R (R Z7293 u24 24) u88 88),Z2750,Z2750⟩,Z3767⟩,⟨⟨(R u65 Z452 65),Z5214,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6394 u24 24) u88 88),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4132⟩,⟨⟨Z886,(R Z5361 u124 124),Z886,Z886⟩,⟨(R u100 Z2075 100),Z6710,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3215,(R Z7755 u46 46),Z3215,Z3215⟩,Z4360⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z5662 u96 96),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u113 Z2533 113),(R (R Z6978 u46 46) u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3465,(R Z4636 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4712 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1235,(R (R Z5964 u68 68) u82 82),Z1235,Z1235⟩,⟨(R u113 Z2573 113),(R Z7031 u46 46),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3560⟩,⟨⟨Z287,Z5072,Z287,Z287⟩,⟨(R Z1497 u94 94),(R Z6222 u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2804 u102 102),(R (R Z7409 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3868⟩,⟨⟨(R u79 Z656 79),(R Z5247 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1912,(R Z6482 u92 92),Z1912,Z1912⟩,⟨Z3009,(R Z7614 u46 46),Z3009,Z3009⟩,Z4208⟩,⟨⟨Z970,(R (R Z5457 u96 96) u106 106),Z970,Z970⟩,⟨(R Z2211 u44 44),(R (R (R (R Z6794 u24 24) u68 68) u88 88) u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3255 127),(R Z7837 u46 46),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨Z35,Z4771,Z35,Z35⟩,⟨Z1285,(R Z6006 u68 68),Z1285,Z1285⟩,⟨(R u113 Z2636 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3642⟩,⟨⟨(R u79 Z334 79),(R Z5116 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1515,(R (R Z6295 u24 24) u88 88),Z1515,Z1515⟩,⟨(R u127 Z2850 127),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3980⟩,⟨⟨(R u74 Z715 74),(R (R Z5294 u106 106) u112 112),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R u38 Z1945 38) u46 46),Z6570,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z3086,(R Z7672 u92 92),Z3086,Z3086⟩,Z4268⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),(R (R Z5536 u96 96) u107 107),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6861 u68 68),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,(R u63 Z3273 63),Z4494⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4796,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,(R Z6060 u94 94),Z1341,Z1341⟩,⟨(R u49 Z2706 49),(R Z7248 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3738⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z5197 u96 96),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1659,(R (R Z6364 u24 24) u88 88),Z1659,Z1659⟩,⟨(R Z2909 u88 88),(R (R Z7525 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,(R Z4036 u112 112)⟩,⟨⟨(R u15 Z762 15),(R Z5333 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z2033 38),Z6630,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3165 127),Z7733,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4318⟩,⟨⟨Z1082,(R Z5581 u112 112),Z1082,Z1082⟩,⟨(R u49 Z2509 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3359,(R (R Z4538 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4898 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1405,(R Z6184 u82 82),Z1405,Z1405⟩,⟨(R u38 Z2765 38),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3793⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z5222,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R u100 Z1797 100),(R Z6406 u94 94),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2956 113),(R (R Z7549 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4146 u96 96)⟩,⟨⟨Z917,(R Z5372 u96 96),Z917,Z917⟩,⟨Z2087,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2087,Z2087⟩,⟨(R Z3226 u94 94),(R Z7764 u46 46),(R Z3226 u94 94),(R Z3226 u94 94)⟩,Z4368⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z5736 u96 96) u106 106) u124 124),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u113 Z2537 113),(R Z6984 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3495,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4724 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1259,(R (R (R Z5976 u24 24) u68 68) u88 88),Z1259,Z1259⟩,⟨(R u49 Z2598 49),(R (R Z7177 u82 82) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3613⟩,⟨⟨(R Z296 u102 102),Z5076,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1503,(R Z6232 u82 82),Z1503,Z1503⟩,⟨(R u63 Z2814 63),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3878⟩,⟨⟨(R u79 Z660 79),Z5257,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1922 u102 102),(R (R Z6520 u46 46) u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7640 u92 92) u94 94),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,Z4223⟩,⟨⟨Z978,(R (R Z5492 u106 106) u124 124),Z978,Z978⟩,⟨(R Z2318 u46 46),(R (R (R Z6799 u24 24) u68 68) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3260 127),(R Z7851 u46 46),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4454 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4777 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1289,(R Z6022 u68 68),Z1289,Z1289⟩,⟨(R Z2668 u36 36),(R Z7220 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3672⟩,⟨⟨(R u79 Z343 79),Z5135,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1520,(R Z6306 u94 94),Z1520,Z1520⟩,⟨Z2871,(R (R (R Z7511 u24 24) u88 88) u92 92),Z2871,Z2871⟩,Z3998⟩,⟨⟨(R u15 Z728 15),(R Z5300 u107 107),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1989,Z6578,Z1989,Z1989⟩,⟨Z3124,(R (R Z7693 u46 46) u94 94),Z3124,Z3124⟩,Z4284⟩,⟨⟨Z1051,(R Z5541 u96 96),Z1051,Z1051⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z6878 u46 46) u68 68),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,Z3317,Z4502⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4819 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1356,Z6070,Z1356,Z1356⟩,⟨(R u113 Z2731 113),(R (R Z7268 u46 46) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3758⟩,⟨⟨(R u1 Z424 1),Z5203,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6372 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2914 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z4046⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5337,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2040,Z6662,Z2040,Z2040⟩,⟨(R Z3198 u46 46),Z7742,(R Z3198 u46 46),(R Z3198 u46 46)⟩,Z4338⟩,⟨⟨Z1086,(R (R Z5601 u96 96) u106 106),Z1086,Z1086⟩,⟨(R u113 Z2525 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3397,(R (R Z4546 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u38 Z251 38),Z4902,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1447,(R (R Z6192 u82 82) u94 94),Z1447,Z1447⟩,⟨(R u38 Z2773 38),(R (R Z7319 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3826⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R Z5228 u106 106),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6426,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2968,(R (R Z7555 u24 24) u88 88),Z2968,Z2968⟩,(R Z4168 u107 107)⟩,⟨⟨Z948,(R (R Z5401 u106 106) u124 124),Z948,Z948⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z6728 u68 68),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u63 Z3234 63),(R Z7799 u46 46),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4392⟩,⟨⟨(R Z1150 u24 24),(R (R Z5749 u96 96) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2541,Z6994,Z2541,Z2541⟩,Z3501,(R Z4664 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1267,(R (R Z5986 u68 68) u94 94),Z1267,Z1267⟩,⟨(R u113 Z2621 113),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3618⟩,⟨⟨Z300,(R Z5082 u107 107),Z300,Z300⟩,⟨Z1507,(R Z6248 u92 92),Z1507,Z1507⟩,⟨(R u63 Z2826 63),(R (R Z7494 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3882⟩,⟨⟨(R (R Z693 u10 10) u46 46),(R Z5263 u96 96),(R (R Z693 u10 10) u46 46),(R (R Z693 u10 10) u46 46)⟩,⟨(R u38 Z1928 38),Z6536,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z3024 63),(R Z7645 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4240 u112 112)⟩,⟨⟨Z985,(R Z5514 u106 106),Z985,Z985⟩,⟨Z2330,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2330,Z2330⟩,(R u63 Z3265 63),Z4466⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4783,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1295,(R Z6036 u82 82),Z1295,Z1295⟩,⟨(R Z2673 u36 36),(R (R (R Z7234 u46 46) u82 82) u92 92),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3684⟩,⟨⟨Z353,(R Z5145 u96 96),Z353,Z353⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6344,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2885 u24 24),(R (R (R Z7515 u24 24) u88 88) u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩,(R Z4008 u96 96)⟩,⟨⟨(R u15 Z741 15),(R Z5310 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2007,Z6590,Z2007,Z2007⟩,⟨(R u63 Z3140 63),(R Z7710 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4298 u112 112)⟩,⟨⟨Z1063,(R (R Z5568 u106 106) u112 112),Z1063,Z1063⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6909 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324,Z4510⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4851 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1392 u75 75) u92 92),Z6094,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u113 Z2739 113),(R (R Z7279 u46 46) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3762⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5207,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1712,(R (R (R Z6386 u24 24) u46 46) u88 88),Z1712,Z1712⟩,⟨(R u49 Z2932 49),(R (R Z7539 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4125⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5349,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2050,(R Z6690 u46 46),Z2050,Z2050⟩,⟨Z3208,Z7748,Z3208,Z3208⟩,Z4352⟩,⟨⟨Z1096,(R (R Z5648 u112 112) u124 124),Z1096,Z1096⟩,⟨(R u113 Z2529 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452,(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u38 Z263 38),Z5060,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1464,(R Z6200 u82 82),Z1464,Z1464⟩,⟨Z2790,(R (R Z7349 u46 46) u94 94),Z2790,Z2790⟩,Z3832⟩,⟨⟨Z618,Z5234,Z618,Z618⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6444,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2979,(R (R Z7564 u24 24) u88 88),Z2979,Z2979⟩,Z4178⟩,⟨⟨Z960,(R Z5412 u112 112),Z960,Z960⟩,⟨(R Z2135 u107 107),(R (R Z6756 u68 68) u82 82),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3247 63),Z7806,(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4404⟩,⟨⟨Z1167,(R Z5834 u112 112),Z1167,Z1167⟩,⟨(R u49 Z2548 49),(R Z7012 u46 46),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3524,(R (R Z4680 u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4704 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1179 u88 88),(R Z5954 u68 68),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2569 113),Z7020,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3555⟩,⟨⟨Z281,(R Z5069 u112 112),Z281,Z281⟩,⟨(R Z1494 u94 94),(R Z6210 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2801,(R (R Z7404 u24 24) u88 88),Z2801,Z2801⟩,Z3861⟩,⟨⟨(R u79 Z646 79),Z5244,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,(R Z6458 u92 92),Z1871,Z1871⟩,⟨Z2989,(R Z7581 u94 94),Z2989,Z2989⟩,Z4190⟩,⟨⟨Z966,(R Z5429 u124 124),Z966,Z966⟩,⟨Z2203,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2203,Z2203⟩,⟨(R u127 Z3252 127),Z7822,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4768,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1280,(R Z5998 u68 68),Z1280,Z1280⟩,⟨(R u113 Z2633 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3637⟩,⟨⟨(R u15 Z320 15),(R Z5095 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1512,Z6288,Z1512,Z1512⟩,⟨(R u127 Z2846 127),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3946 u106 106)⟩,⟨⟨(R u74 Z702 74),(R Z5285 u106 106),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u38 Z1937 38),Z6562,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z3062 127),(R Z7667 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4258⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5530 u124 124),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2345,(R Z6841 u68 68),Z2345,Z2345⟩,(R u63 Z3270 63),Z4484⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4791,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1306,Z6050,Z1306,Z1306⟩,⟨(R u100 Z2692 100),(R (R (R Z7244 u46 46) u82 82) u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3719⟩,⟨⟨Z383,Z5194,Z383,Z383⟩,⟨Z1629,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1629,Z1629⟩,⟨Z2899,(R (R Z7522 u24 24) u88 88),Z2899,Z2899⟩,Z4030⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),Z5327,(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨Z2029,(R Z6616 u46 46),Z2029,Z2029⟩,⟨(R u127 Z3162 127),(R (R Z7727 u46 46) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4308 u124 124)⟩,⟨⟨Z1075,(R (R Z5575 u107 107) u124 124),Z1075,Z1075⟩,⟨(R (R Z2477 u44 44) u46 46),Z6936,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3351,(R (R Z4532 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1399,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1399,Z1399⟩,⟨Z2753,Z7304,Z2753,Z2753⟩,Z3769⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R Z5215 u106 106),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1765,(R (R Z6396 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u113 Z2952 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4138⟩,⟨⟨Z887,Z5362,Z887,Z887⟩,⟨(R (R Z2080 u102 102) u112 112),Z6712,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3217,Z7757,Z3217,Z3217⟩,(R Z4362 u124 124)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z5692 u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u113 Z2534 113),(R Z6979 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488,Z4638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4716 u112 112) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1236,(R Z5968 u68 68),Z1236,Z1236⟩,⟨(R u113 Z2575 113),(R Z7032 u46 46),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨Z290,Z5073,Z290,Z290⟩,⟨Z1499,(R Z6226 u82 82),Z1499,Z1499⟩,⟨(R Z2805 u102 102),(R Z7437 u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3874⟩,⟨⟨(R u79 Z657 79),(R Z5254 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1918 u102 102),(R Z6488 u92 92),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7633 u92 92) u94 94),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R Z4210 u96 96)⟩,⟨⟨Z972,(R (R Z5462 u96 96) u124 124),Z972,Z972⟩,⟨(R Z2212 u44 44),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3256 127),(R Z7838 u46 46),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4448 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4772,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1286,(R (R Z6014 u46 46) u68 68),Z1286,Z1286⟩,⟨Z2647,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2647,Z2647⟩,Z3644⟩,⟨⟨(R u79 Z335 79),(R Z5125 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1516,(R (R Z6296 u24 24) u88 88),Z1516,Z1516⟩,⟨(R u127 Z2852 127),(R (R (R (R Z7508 u24 24) u46 46) u88 88) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3986⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z5295 u106 106),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R (R u38 Z1948 38) u46 46),Z6572,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R Z3092 u44 44),(R (R Z7682 u46 46) u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4270 u96 96)⟩,⟨⟨Z1023,(R Z5537 u96 96),Z1023,Z1023⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R Z6865 u46 46) u68 68),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,(R u63 Z3274 63),Z4496⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4797 u124 124),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1343,Z6062,Z1343,Z1343⟩,⟨(R u49 Z2707 49),(R Z7250 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3739⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),Z5200,(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6366 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2910 u88 88),(R (R (R Z7527 u24 24) u46 46) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z4038⟩,⟨⟨(R u15 Z766 15),(R Z5334 u107 107),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z2034 38),(R Z6640 u46 46),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3166 127),Z7734,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4322⟩,⟨⟨Z1083,(R (R Z5582 u112 112) u124 124),Z1083,Z1083⟩,⟨(R u49 Z2515 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3392,(R (R Z4540 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4899 u112 112) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1407,(R (R Z6186 u82 82) u92 92),Z1407,Z1407⟩,⟨(R u38 Z2767 38),(R (R Z7313 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3794⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z5223,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u100 Z1798 100),(R Z6408 u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2958 113),(R (R Z7550 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4148 u96 96)⟩,⟨⟨Z922,(R Z5393 u112 112),Z922,Z922⟩,⟨Z2089,(R (R Z6719 u68 68) u92 92),Z2089,Z2089⟩,⟨(R Z3227 u94 94),(R Z7765 u46 46),(R Z3227 u94 94),(R Z3227 u94 94)⟩,Z4374⟩,⟨⟨Z1129,(R (R Z5737 u96 96) u106 106),Z1129,Z1129⟩,⟨(R u113 Z2538 113),(R (R Z6988 u46 46) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3496,(R (R Z4652 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4728,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1260,(R Z5978 u68 68),Z1260,Z1260⟩,⟨(R u49 Z2606 49),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3614⟩,⟨⟨(R Z297 u102 102),(R Z5077 u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1504,(R (R Z6238 u24 24) u88 88),Z1504,Z1504⟩,⟨(R u63 Z2815 63),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3879⟩,⟨⟨Z669,(R Z5260 u96 96),Z669,Z669⟩,⟨Z1923,(R Z6526 u94 94),Z1923,Z1923⟩,⟨(R Z3016 u106 106),(R (R Z7641 u92 92) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4234⟩,⟨⟨Z979,(R Z5493 u106 106),Z979,Z979⟩,⟨(R Z2319 u46 46),(R (R (R (R Z6802 u24 24) u46 46) u68 68) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u127 Z3261 127),(R Z4456 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4780 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1290,(R Z6024 u68 68),Z1290,Z1290⟩,⟨(R Z2670 u36 36),(R Z7226 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3675⟩,⟨⟨(R u79 Z344 79),(R Z5136 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6310,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2882 u24 24),(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z4002⟩,⟨⟨(R u15 Z731 15),(R Z5307 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1999,Z6580,Z1999,Z1999⟩,⟨(R u63 Z3127 63),(R Z7695 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4288 u106 106)⟩,⟨⟨Z1052,(R Z5562 u112 112),Z1052,Z1052⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6880 u46 46) u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3318,Z4504⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4822 u112 112),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1382,Z6076,Z1382,Z1382⟩,⟨(R u113 Z2732 113),(R Z7270 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3759⟩,⟨⟨(R u1 Z426 1),(R Z5204 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6374 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2920 49),(R (R Z7532 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4048⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5338 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2044 38),Z6666,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3200 u46 46),(R Z7744 u46 46),(R Z3200 u46 46),(R Z3200 u46 46)⟩,(R Z4344 u106 106)⟩,⟨⟨Z1093,(R (R Z5604 u96 96) u112 112),Z1093,Z1093⟩,⟨(R u113 Z2526 113),(R (R (R Z6955 u24 24) u46 46) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3399,(R (R Z4548 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u38 Z260 38),Z5057,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1452,(R Z6194 u82 82),Z1452,Z1452⟩,⟨Z2781,(R Z7340 u92 92),Z2781,Z2781⟩,Z3829⟩,⟨⟨(R u15 Z524 15),(R Z5231 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u100 Z1847 100),(R Z6434 u46 46),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2971,(R (R (R Z7561 u24 24) u46 46) u88 88),Z2971,Z2971⟩,Z4172⟩,⟨⟨Z949,(R Z5402 u106 106),Z949,Z949⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u63 Z3237 63),Z7801,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4396 u106 106)⟩,⟨⟨(R Z1153 u24 24),(R (R Z5750 u96 96) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2542 49),(R Z6997 u46 46),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3506,(R (R Z4668 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4757 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1268,(R Z5990 u68 68),Z1268,Z1268⟩,⟨(R u113 Z2622 113),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3619⟩,⟨⟨(R u15 Z302 15),(R Z5084 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1508,Z6256,Z1508,Z1508⟩,⟨(R u127 Z2834 127),(R (R (R Z7497 u24 24) u46 46) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3885⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z5264 u96 96) u112 112),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u38 Z1930 38),Z6542,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z3025 63),(R (R Z7648 u46 46) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4246 u124 124)⟩,⟨⟨Z986,(R Z5517 u112 112),Z986,Z986⟩,⟨Z2331,(R (R (R Z6818 u68 68) u92 92) u94 94),Z2331,Z2331⟩,(R u63 Z3266 63),Z4468⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4784,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1297,Z6040,Z1297,Z1297⟩,⟨(R u100 Z2679 100),(R (R Z7235 u82 82) u92 92),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3704⟩,⟨⟨Z366,(R (R Z5146 u96 96) u124 124),Z366,Z366⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6346,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2886,(R (R (R (R Z7518 u24 24) u46 46) u88 88) u94 94),Z2886,Z2886⟩,Z4018⟩,⟨⟨(R u79 Z748 79),Z5311,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2024,Z6594,Z2024,Z2024⟩,⟨(R u127 Z3151 127),(R Z7711 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4300 u112 112)⟩,⟨⟨Z1070,(R (R Z5570 u106 106) u124 124),Z1070,Z1070⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6920 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3325,Z4512⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4855 u96 96) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1393 u75 75),Z6096,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u113 Z2743 113),(R (R Z7287 u46 46) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5208,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u38 Z1729 38),(R (R (R Z6388 u24 24) u46 46) u88 88),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2940 113),(R (R Z7540 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4126⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5350 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z2062 100),(R Z6694 u46 46),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3209,(R Z7750 u46 46),Z3209,Z3209⟩,(R Z4354 u112 112)⟩,⟨⟨(R Z1099 u24 24),(R (R Z5656 u96 96) u106 106),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u113 Z2530 113),(R Z6972 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3456,(R Z4628 u107 107)⟩⟩,⟨⟨⟨(R u38 Z266 38),Z5061,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1465,(R Z6202 u82 82),Z1465,Z1465⟩,⟨Z2792,(R Z7350 u94 94),Z2792,Z2792⟩,Z3847⟩,⟨⟨(R u15 Z621 15),Z5235,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6446,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2981,(R (R Z7566 u24 24) u88 88),Z2981,Z2981⟩,Z4180⟩,⟨⟨Z961,(R Z5415 u124 124),Z961,Z961⟩,⟨Z2144,(R (R (R Z6760 u46 46) u68 68) u82 82),Z2144,Z2144⟩,⟨(R u127 Z3248 127),Z7807,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4406 u112 112)⟩,⟨⟨Z1168,(R Z5835 u124 124),Z1168,Z1168⟩,⟨(R u49 Z2549 49),Z7014,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3528,(R Z4684 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4708,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1180 u88 88),(R Z5956 u68 68),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2570 113),(R Z7023 u46 46),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3557⟩,⟨⟨Z284,Z5070,Z284,Z284⟩,⟨(R Z1495 u94 94),(R (R Z6218 u46 46) u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2802 u102 102),(R (R (R Z7407 u24 24) u46 46) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3864⟩,⟨⟨(R u79 Z647 79),(R Z5245 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1873 38),(R Z6460 u92 92),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2990,(R Z7587 u94 94),Z2990,Z2990⟩,Z4200⟩,⟨⟨Z967,(R Z5436 u106 106),Z967,Z967⟩,⟨Z2204,(R Z6790 u68 68),Z2204,Z2204⟩,⟨(R u127 Z3253 127),(R Z7827 u46 46),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1282,(R Z6000 u68 68),Z1282,Z1282⟩,⟨(R u113 Z2634 113),(R (R (R (R Z7211 u24 24) u46 46) u82 82) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3639⟩,⟨⟨(R u79 Z328 79),(R Z5108 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1513,Z6292,Z1513,Z1513⟩,⟨(R u127 Z2847 127),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3970⟩,⟨⟨(R u74 Z704 74),(R Z5288 u112 112),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u38 Z1940 38),Z6566,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7669 u46 46) u92 92),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,Z4262⟩,⟨⟨(R (R (R Z1020 u68 68) u82 82) u92 92),Z5531,(R (R (R Z1020 u68 68) u82 82) u92 92),(R (R (R Z1020 u68 68) u82 82) u92 92)⟩,⟨Z2347,(R (R Z6844 u46 46) u68 68),Z2347,Z2347⟩,(R u63 Z3271 63),(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4792 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u74 Z1324 74),(R Z6054 u92 92),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R Z2695 u124 124),(R (R Z7245 u82 82) u94 94),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3733⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z5195,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R Z1630 u24 24),(R (R (R Z6359 u24 24) u88 88) u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2907 u88 88),(R (R Z7523 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z4032⟩,⟨⟨(R u15 Z760 15),Z5328,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2030,Z6618,Z2030,Z2030⟩,⟨(R u127 Z3163 127),(R (R Z7728 u46 46) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4310⟩,⟨⟨Z1076,(R Z5577 u112 112),Z1076,Z1076⟩,⟨(R Z2478 u46 46),(R (R (R Z6947 u24 24) u88 88) u92 92),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3352,(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4881 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1401,Z1401⟩,⟨(R u38 Z2756 38),(R (R Z7307 u24 24) u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3773⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R Z5218 u112 112),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨(R Z1788 u36 36),(R (R Z6398 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2953 113),(R (R Z7546 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4142⟩,⟨⟨Z888,(R Z5370 u96 96),Z888,Z888⟩,⟨Z2084,(R (R Z6714 u68 68) u82 82),Z2084,Z2084⟩,⟨Z3220,Z7758,Z3220,Z3220⟩,(R Z4364 u124 124)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R (R Z5728 u96 96) u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u113 Z2535 113),(R Z6980 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3489,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4718 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1256,(R Z5970 u68 68),Z1256,Z1256⟩,⟨Z2594,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2594,Z2594⟩,Z3591⟩,⟨⟨Z294,Z5074,Z294,Z294⟩,⟨Z1501,(R Z6228 u82 82),Z1501,Z1501⟩,⟨Z2806,(R Z7470 u46 46),Z2806,Z2806⟩,Z3875⟩,⟨⟨(R u79 Z658 79),Z5255,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1919 u102 102),(R Z6494 u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z3013 u124 124),(R (R Z7636 u92 92) u94 94),(R Z3013 u124 124),(R Z3013 u124 124)⟩,(R Z4212 u96 96)⟩,⟨⟨Z973,(R (R Z5490 u106 106) u112 112),Z973,Z973⟩,⟨(R Z2214 u44 44),(R (R (R Z6796 u24 24) u68 68) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3257 127),(R Z7839 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4773 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1287,(R (R Z6016 u46 46) u68 68),Z1287,Z1287⟩,⟨Z2652,(R (R Z7215 u82 82) u92 92),Z2652,Z2652⟩,Z3651⟩,⟨⟨(R u79 Z340 79),(R Z5127 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1518,Z6298,Z1518,Z1518⟩,⟨Z2855,(R (R (R Z7509 u24 24) u88 88) u92 92),Z2855,Z2855⟩,Z3990⟩,⟨⟨(R u15 Z726 15),(R (R Z5296 u106 106) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u38 Z1950 38) u46 46),Z6574,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R Z3094 u44 44),(R Z7689 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4272 u96 96)⟩,⟨⟨Z1025,(R (R Z5538 u96 96) u112 112),Z1025,Z1025⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6867 u68 68),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u127 Z3292 127),(R Z4498 u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4798,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1350,Z6064,Z1350,Z1350⟩,⟨(R u49 Z2719 49),(R (R Z7253 u46 46) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3741⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R Z5201 u106 106),(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6368 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2911 u88 88),(R (R Z7528 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z4040⟩,⟨⟨(R u15 Z767 15),Z5335,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2038,Z6642,Z2038,Z2038⟩,⟨Z3177,Z7740,Z3177,Z3177⟩,(R Z4326 u96 96)⟩,⟨⟨Z1084,(R Z5584 u124 124),Z1084,Z1084⟩,⟨(R u49 Z2518 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3393,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4900 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1409,(R (R Z6188 u82 82) u92 92),Z1409,Z1409⟩,⟨Z2768,(R (R (R Z7316 u24 24) u46 46) u88 88),Z2768,Z2768⟩,Z3799⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R Z5224 u96 96),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨(R Z1817 u107 107),Z6412,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2961,(R (R Z7551 u24 24) u88 88),Z2961,Z2961⟩,Z4160⟩,⟨⟨Z940,Z5394,Z940,Z940⟩,⟨Z2109,(R Z6721 u68 68),Z2109,Z2109⟩,⟨(R Z3228 u94 94),(R Z7778 u46 46),(R Z3228 u94 94),(R Z3228 u94 94)⟩,(R Z4378 u96 96)⟩,⟨⟨Z1141,(R (R Z5747 u96 96) u112 112),Z1141,Z1141⟩,⟨(R u113 Z2539 113),(R Z6991 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3498,(R Z4656 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4732 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1262,(R Z5980 u68 68),Z1262,Z1262⟩,⟨(R u49 Z2608 49),(R Z7195 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3615⟩,⟨⟨(R Z298 u102 102),Z5080,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1505,(R (R Z6240 u24 24) u88 88),Z1505,Z1505⟩,⟨(R u63 Z2820 63),(R (R Z7491 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3880⟩,⟨⟨Z671,(R (R Z5261 u96 96) u106 106),Z671,Z671⟩,⟨(R u38 Z1925 38),(R Z6528 u94 94),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z7642 u92 92) u94 94),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,Z4236⟩,⟨⟨Z980,Z5509,Z980,Z980⟩,⟨Z2326,(R (R (R Z6803 u24 24) u68 68) u88 88),Z2326,Z2326⟩,(R u127 Z3263 127),Z4458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4781,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1292,(R Z6026 u68 68),Z1292,Z1292⟩,⟨(R Z2671 u36 36),(R (R (R Z7227 u82 82) u92 92) u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3680⟩,⟨⟨(R u79 Z346 79),Z5137,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6318,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2883 u24 24),(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z4004⟩,⟨⟨(R u15 Z732 15),(R (R Z5308 u112 112) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2001,(R Z6586 u46 46),Z2001,Z2001⟩,⟨(R u63 Z3128 63),(R Z7696 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4294⟩,⟨⟨Z1057,Z5563,Z1057,Z1057⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3319,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4823,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z1388 u75 75) u92 92),Z6078,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u113 Z2733 113),(R (R Z7274 u46 46) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3760⟩,⟨⟨(R Z429 u10 10),Z5205,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6378 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2921 49),(R (R (R Z7535 u24 24) u46 46) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4122⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5339,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2045 38),Z6668,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3201 u46 46),Z7746,(R Z3201 u46 46),(R Z3201 u46 46)⟩,(R Z4348 u107 107)⟩,⟨⟨Z1094,(R (R Z5606 u96 96) u124 124),Z1094,Z1094⟩,⟨(R u113 Z2527 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3401,(R Z4550 u96 96)⟩⟩,⟨⟨⟨Z261,Z5058,Z261,Z261⟩,⟨Z1454,(R Z6196 u82 82),Z1454,Z1454⟩,⟨Z2783,(R Z7344 u94 94),Z2783,Z2783⟩,Z3830⟩,⟨⟨(R u15 Z525 15),Z5232,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6438,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2977,(R (R (R Z7562 u24 24) u46 46) u88 88),Z2977,Z2977⟩,(R Z4174 u112 112)⟩,⟨⟨Z951,(R Z5405 u107 107),Z951,Z951⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R (R Z6753 u68 68) u82 82) u94 94),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u63 Z3238 63),(R Z7804 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4400 u107 107)⟩,⟨⟨(R Z1154 u24 24),(R Z5832 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2544 49),Z6999,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3517,(R Z4672 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4764 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1271,(R Z5992 u68 68),Z1271,Z1271⟩,⟨(R u113 Z2623 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3620⟩,⟨⟨(R u15 Z305 15),Z5085,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1509,Z6260,Z1509,Z1509⟩,⟨(R u127 Z2837 127),(R (R Z7499 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3902⟩,⟨⟨(R Z695 u46 46),(R Z5265 u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u38 Z1931 38),Z6548,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3031 63),(R Z7650 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4250⟩,⟨⟨Z990,(R Z5521 u96 96),Z990,Z990⟩,⟨Z2342,(R (R (R Z6825 u46 46) u68 68) u92 92),Z2342,Z2342⟩,(R u63 Z3267 63),(R Z4470 u96 96)⟩⟩,⟨⟨⟨Z88,Z4785,Z88,Z88⟩,⟨Z1299,Z6042,Z1299,Z1299⟩,⟨(R u100 Z2683 100),(R (R Z7237 u82 82) u92 92),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3710⟩,⟨⟨(R Z377 u24 24),(R Z5147 u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6350 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2888,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2888,Z2888⟩,Z4020⟩,⟨⟨(R u79 Z749 79),(R Z5312 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2025,Z6596,Z2025,Z2025⟩,⟨(R u127 Z3152 127),(R (R Z7714 u46 46) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4302⟩,⟨⟨Z1071,(R Z5571 u106 106),Z1071,Z1071⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6928 u46 46),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3328,(R Z4522 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4856 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1395,Z6098,Z1395,Z1395⟩,⟨(R u113 Z2744 113),(R (R Z7288 u46 46) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3764⟩,⟨⟨(R u65 Z449 65),Z5209,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u38 Z1730 38),(R (R Z6390 u24 24) u88 88),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2943 113),(R (R (R Z7542 u24 24) u46 46) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4127⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5352 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z2063 100),Z6702,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3211,Z7752,Z3211,Z3211⟩,(R Z4356 u112 112)⟩,⟨⟨Z1112,(R Z5660 u96 96),Z1112,Z1112⟩,⟨(R u113 Z2531 113),(R Z6974 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3458,Z4632⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5062 u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1471,(R Z6204 u82 82),Z1471,Z1471⟩,⟨Z2794,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2794,Z2794⟩,Z3848⟩,⟨⟨(R u15 Z622 15),(R Z5236 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z6450 u92 92) u94 94),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2982,(R (R Z7567 u92 92) u94 94),Z2982,Z2982⟩,(R Z4184 u124 124)⟩,⟨⟨Z963,Z5416,Z963,Z963⟩,⟨(R (R (R Z2158 u10 10) u44 44) u46 46),(R Z6764 u68 68),(R (R (R Z2158 u10 10) u44 44) u46 46),(R (R (R Z2158 u10 10) u44 44) u46 46)⟩,⟨(R u127 Z3249 127),(R Z7813 u46 46),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4410⟩,⟨⟨Z1174,Z5836,Z1174,Z1174⟩,⟨(R u49 Z2550 49),Z7015,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3536,(R Z4692 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22559 ok22559)
