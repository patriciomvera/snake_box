import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (node (lf 1319063) (lf 112155286667304) (lf 1319063) (lf 1319063)) (node (lf 1679437) (lf 122608834625596) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242064) (lf 134153572876356) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 684626317392527492) (lf 13086818344) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142328850567594852390) (lf 16643981356) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14698602707) (lf 81372987424776) (lf 14698602707) (lf 14698602707)) (node (lf 66528305946681) (lf 8560199078488010473528) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035389081661512728588) (lf 14631067738) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1107986675685179542) (lf 1080983764853276744) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718605853) (lf 101164465455116) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 111057922818122) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 10200907800) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953832472922519257092) (lf 9932890132) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911047) (lf 1044916484390387732) (lf 16040911047) (lf 16040911047)) (lf 3375413))) (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 10805780625) (lf 1135009369000722472) (lf 10805780625) (lf 10805780625)) (node (lf 59928820162573) (lf 1004413780866187334) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880243) (lf 14093533264) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 131952334995500) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (node (lf 16443482261) (lf 9127526408) (lf 16443482261) (lf 16443482261)) (node (lf 9445854497302812360888) (lf 108857557303356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 9297843639466133225488) (lf 10403094675) (lf 10403094675)) (node (lf 12416639129) (lf 9150666036628746534988) (lf 12416639129) (lf 12416639129)) (node (lf 778331) (lf 828739304498331660) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 134148204101712) (lf 3187075) (lf 3187075))) (node (node (lf 828746454143238280) (lf 918817891968155672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 118211393151111) (lf 11409285162) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 11140956198) (lf 136905372803303) (lf 136905372803303)) (lf 3260741))) (node (node (node (lf 13221568645) (lf 89619861700624) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 16912449576) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 122609103372362) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114419) (lf 15570141288) (lf 16712114419) (lf 16712114419))) (node (node (lf 81000834017453136398098436) (lf 1135006073083625524) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538661834773) (lf 136351522422836) (lf 33538661834773) (lf 33538661834773)) (node (lf 999917328870719638) (lf 74772159889416) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 127550597431356) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836931263069331460) (lf 810727102596153360) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 102816283967642) (lf 138555109113976) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876163) (lf 990868890010124300) (lf 1876163) (lf 1876163)) (lf 3408145)) (node (node (lf 8043618171440365453450) (lf 85764860084252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 1826904) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 11946033202) (lf 15772246187) (lf 15772246187)) (lf 3211601))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 1116992771199516716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523123217) (lf 127550328922200) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147447) (lf 97863783120946) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723143) (lf 119859854393416) (lf 5301723143) (lf 5301723143)) (node (lf 134152768102548) (lf 1135009369000837178) (lf 134152768102548) (lf 134152768102548)) (node (lf 121510733439131) (lf 945830694042075144) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 107759388000324) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6641530511650192507012) (lf 702645109585575960) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516155) (lf 122604674023432) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 111060607123476) (lf 7047258181) (lf 7047258181)) (lf 3473695)) (node (node (lf 720662262378037388) (lf 918820090991411228) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99739700883462732043010058) (lf 1099000915765919782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194347) (lf 13288128572) (lf 16175194347) (lf 16175194347)) (lf 3440987)))) (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (node (lf 1269903) (lf 138546786959400) (lf 1269903) (lf 1269903)) (node (lf 44535388921869) (lf 891820484734795844) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952553) (lf 13288276038) (lf 17248952553) (lf 17248952553))) (node (node (lf 83572548509830) (lf 131952334995496) (lf 83572548509830) (lf 83572548509830)) (node (lf 11745452175) (lf 810743595270570030) (lf 11745452175) (lf 11745452175)) (node (lf 14698569875) (lf 666607518889443336) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950812216) (lf 990893079265935416) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956873) (lf 16107724912) (lf 9731956873) (lf 9731956873)) (node (lf 31339772813337) (lf 16912449608) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567320846287601692) (lf 9395896332) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 1958111) (lf 990902975944425546) (lf 1958111) (lf 1958111))) (node (node (lf 84628054252200188107210772) (lf 6715425574329711493144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 15369609413) (lf 882786897200971796) (lf 15369609413) (lf 15369609413)) (node (lf 15503777959) (lf 9003056024455457079316) (lf 15503777959) (lf 15503777959)) (lf 3522871))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 136347495497768) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 108858027212870) (lf 59929625468941) (lf 59929625468941)) (node (lf 9224480056519836713138) (lf 884816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 138549404860460) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 963869282075738164) (lf 102816619602099) (lf 102816619602099)) (node (lf 134155184259220) (lf 134149546344456) (lf 134155184259220) (lf 134155184259220)) (node (lf 1153058410180968632) (lf 1098987168514752572) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161207443) (lf 79167790317584) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 136353267253326) (lf 16711622837) (lf 16711622837)) (node (lf 1827031) (lf 7453367388276404027404) (lf 1827031) (lf 1827031)) (lf 3318163)) (node (node (lf 3959660571) (lf 1080947480969412632) (lf 3959660571) (lf 3959660571)) (node (lf 1035941177349128326) (lf 778300) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033582820) (lf 107763548586026) (lf 131957033582820) (lf 131957033582820)) (lf 3211591))) (node (node (node (lf 882786900221427845) (lf 10939924496) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1035923583015338118) (lf 11677319212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 14966161488) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028069) (lf 801731997163995174) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321394720901) (lf 1116992774085738550) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524332597) (lf 1080963973643829302) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426882121) (lf 1098953083654209544) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926889492573) (lf 8560181070686570725444) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537312403) (lf 9664266256) (lf 10537312403) (lf 10537312403)) (node (lf 1126002723126591642) (lf 1004384089891045384) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892547) (lf 1044912086343942156) (lf 1892547) (lf 1892547)) (lf 3178773)) (node (node (lf 33537050976269) (lf 918820090991149084) (lf 33537050976269) (lf 33537050976269)) (node (lf 57730333745221) (lf 15571083368) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 134152364916786) (lf 68727060930605) (lf 68727060930605)) (lf 3195219))) (node (node (node (lf 1122313) (lf 89620667007004) (lf 1122313) (lf 1122313)) (node (lf 837765199679471754) (lf 589868) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843418129) (lf 134155384815704) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712130775) (lf 101160975827000) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 13690830883) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 13690830920) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 1098953083654373384) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 909835983628353606) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 9297861658262689251352) (lf 5838921751) (lf 5838921751)) (node (lf 2105529) (lf 14966423564) (lf 2105529) (lf 2105529)) (node (lf 16443580645) (lf 127553281785876) (lf 16443580645) (lf 16443580645)) (lf 3375401)) (node (node (lf 990878240020267148) (lf 1134992876326420508) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129206509478091) (lf 1099000916034355242) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 720956) (lf 16040943823) (lf 16040943823)) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 1826959) (lf 837768490630152232) (lf 1826959) (lf 1826959)) (node (lf 59929625469003) (lf 1004418178778546244) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 134153707094086) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 102265520603180) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 918829986596061230) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832787653) (lf 97865662087176) (lf 14832787653) (lf 14832787653)) (node (lf 136905775554793) (lf 1044936275599753272) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805715081) (lf 1135039058432458864) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136281) (lf 8855365009061525962828) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733389981) (lf 127552744914956) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034801) (lf 127550328864848) (lf 8658034801) (lf 8658034801))) (node (node (lf 101715094462601) (lf 8855247886883911794712) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630279) (lf 122605479264276) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 11140562982) (lf 66528037642281) (lf 66528037642281)) (lf 3506491))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 1117004865827602472) (lf 1466531) (lf 1466531)) (node (lf 121509793800333) (lf 122608834936902) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867061) (lf 134154512400466) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24740957921293) (lf 819754099167117364) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273753084066) (lf 112162266251316) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587207) (lf 765686708812726280) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 127550328799292) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 1116971880478474256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 8560172032700990390284) (lf 942181) (lf 942181)) (lf 3211529)) (node (node (lf 10537361547) (lf 113259898847256) (lf 10537361547) (lf 10537361547)) (node (lf 48933166964805) (lf 14966898758) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 11409227818) (lf 1925227) (lf 1925227)) (lf 3162443))) (node (node (node (lf 2617368583) (lf 107212584615960) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 918833285130780716) (lf 57728185999399) (lf 57728185999399)) (node (lf 999912930287337614) (lf 990907373118521426) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641205941) (lf 1044926379995103270) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7526974222789667537028) (lf 927848738104918074) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973740181) (lf 119858981978166) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549304248486510664) (lf 8560172030501967134728) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 68726792364093) (lf 909834884116725828) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537345173) (lf 112159850332176) (lf 10537345173) (lf 10537345173)) (node (lf 33539064438813) (lf 1004403881100640264) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 9003056020057410568204) (lf 1925283) (lf 1925283)) (lf 3326229)) (node (node (lf 85837127663781805736280076) (lf 810733698323677212) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933703852041) (lf 16376389748) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016824881924623630630956) (lf 12348686392) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342675))) (node (node (node (lf 40133852274697) (lf 918841536836894748) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 927853678659469356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553901283135817486237712) (lf 5460866824533992112136) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781975) (lf 882806687403638840) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 1080976073842098252) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 963883575726948424) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 1098953083654438920) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974943) (lf 945864779305205830) (lf 974943) (lf 974943))) (node (node (lf 14429659287) (lf 918817891967893528) (lf 14429659287) (lf 14429659287)) (node (lf 614467) (lf 122604942393356) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 801722101559345172) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 221207) (lf 119857237147676) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 1004418177570586674) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 16375513148) (lf 16040714415) (lf 16040714415)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 2214797329) (lf 1080962874132037672) (lf 2214797329) (lf 2214797329)) (node (lf 59928820162629) (lf 1004423676336767044) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846332147) (lf 120959835799626) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 117658683621420) (lf 5033517067) (lf 5033517067)) (node (lf 1974447) (lf 117659421818926) (lf 1974447) (lf 1974447)) (node (lf 14161584277) (lf 108860778528776) (lf 14161584277) (lf 14161584277)) (node (lf 141303956283577) (lf 107757508788284) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 684626313029550096) (lf 3422724115) (lf 3422724115)) (node (lf 66524279021593) (lf 9150566957436944203852) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353181) (lf 7453313345080875483148) (lf 16980353181) (lf 16980353181)) (node (lf 17249018097) (lf 120953527566416) (lf 17249018097) (lf 17249018097))) (node (node (lf 101715631349897) (lf 9150404799263056248856) (lf 101715631349897) (lf 101715631349897)) (node (lf 98530627489893313900199942) (lf 81371108990996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807456308923179341512744) (lf 115459861659686) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 1117010363385823272) (lf 56628540153895) (lf 56628540153895)) (node (lf 120960038027404) (lf 111057050468426) (lf 120960038027404) (lf 120960038027404)) (node (lf 13724918087124272316468) (lf 16375513176) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 80999653353768227677749252) (lf 981883685752750132) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 8855401024664405458996) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 828737104132898824) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 120952453791804) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182728842672787832836) (lf 918813493921415184) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816351084699) (lf 136354072559706) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 8117477196528920117260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522827)) (node (node (lf 14698111123) (lf 136349643374616) (lf 14698111123) (lf 14698111123)) (node (lf 57729796874311) (lf 1826896) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 134151828045866) (lf 16040943819) (lf 16040943819)) (lf 3359055))) (node (node (node (lf 11208302727) (lf 107212584845336) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 1080962874132037676) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535523156041) (lf 122609640243282) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443547829) (lf 945849386142416938) (lf 16443547829) (lf 16443547829))) (node (node (lf 918820095555379332) (lf 1116994973108994106) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101167217918100) (lf 927843783054786618) (lf 101167217918100) (lf 101167217918100)) (node (lf 51133398278219) (lf 891787498916200456) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 107759387934788) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 99516339626117) (lf 131951059927056) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570810925) (lf 1004411577682149384) (lf 68723570810925) (lf 68723570810925)) (node (lf 8929278100447367282850) (lf 101165002326036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473693)) (node (node (lf 88521223348365) (lf 810733699665920028) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033081294923) (lf 1004418176765280294) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623227781164) (lf 127555697705016) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3211609))) (node (node (node (lf 79791760605864921497911300) (lf 1116982328255512604) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723149) (lf 13825065004) (lf 59927477723149) (lf 59927477723149)) (node (lf 63228026183699) (lf 630578719991365640) (lf 63228026183699) (lf 63228026183699)) (node (lf 2039929) (lf 891813886658396216) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 1080977173353726030) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 14362001480) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 666609716033650700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 108858899628102) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 819738698689380376) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 990868890211549196) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1098959680723976212) (lf 16040927463) (lf 16040927463)) (lf 3457327)) (node (node (lf 516111) (lf 98959536521256) (lf 516111) (lf 516111)) (node (lf 8043708269824413548682) (lf 1004413779926663224) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722695761) (lf 13154058308) (lf 62129722695761) (lf 62129722695761)) (lf 3228009))))) (node (node (node (node (node (lf 90117) (lf 3260781) (lf 90117) (lf 90117)) (node (lf 1319055) (lf 360488) (lf 1319055) (lf 1319055)) (node (lf 44535388921925) (lf 6376063036) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132323209296) (lf 111063962566726) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 684626317392527492) (lf 119857706909736) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142328850567594852366) (lf 16912449580) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 666607515668217864) (lf 16309215443) (lf 16309215443)) (node (lf 66527500640313) (lf 909828287046959160) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10035389081661512728584) (lf 14631329882) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1107986125593821334) (lf 1135026961187029064) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718491165) (lf 9395732492) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 945866979670638666) (lf 2056415) (lf 2056415))) (node (node (lf 48929945329673) (lf 1116976278525018136) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926681079912863791333380) (lf 14966489108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 990873288056700948) (lf 16040911015) (lf 16040911015)) (lf 3359031))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 1319065) (lf 112155286896680) (lf 1319065) (lf 1319065)) (node (lf 59929625468997) (lf 122608834707526) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 720976) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624254603) (lf 131954482479148) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 837768491569725492) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443285653) (lf 120955406614536) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410315284664) (lf 990900775847247932) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 702640709391581200) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 117661569302606) (lf 16711622839) (lf 16711622839)) (node (lf 778327) (lf 9002839847275296391180) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 1044950569250914386) (lf 3219847) (lf 3219847))) (node (node (lf 828750302635278472) (lf 927825091357114392) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 127007486173319) (lf 14966669354) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803301) (lf 134151559610406) (lf 136905372803301) (lf 136905372803301)) (lf 3293509))) (node (node (node (lf 10000375941) (lf 810737552788455440) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298439) (lf 1135043453861691432) (lf 127005875298439) (lf 127005875298439)) (node (lf 61028331806791) (lf 1099000918181838922) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905641320629) (lf 134155988795496) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86321394720907) (lf 837769597188259894) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299827) (lf 138550545711156) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951382) (lf 74772696760328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 1099005860212703292) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86321931657363) (lf 98965710602256) (lf 86321931657363) (lf 86321931657363)) (node (lf 137451504287914) (lf 122608834625599) (lf 137451504287914) (lf 137451504287914)) (node (lf 1876131) (lf 1044912086343876620) (lf 1876131) (lf 1876131)) (lf 3457297)) (node (node (lf 1286173) (lf 810733698323644444) (lf 1286173) (lf 1286173)) (node (lf 48933703852101) (lf 14764728412) (lf 48933703852101) (lf 48933703852101)) (node (lf 1126030764498567338) (lf 11946098738) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3244369))) (node (node (node (lf 13355901063) (lf 10201096216) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 102259413696556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434513) (lf 127558314950744) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 1098976173398392882) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 1335368) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 112162668904506) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 74772696924168) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754468946140) (lf 1098986069003272260) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1237015) (lf 85772107743256) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 1044909887320743944) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 9932767252) (lf 7852630117) (lf 7852630117)) (lf 3490079)) (node (node (lf 8117288054694580748428) (lf 10469572636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291179273090748661770) (lf 1004400584847409194) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 13556596796) (lf 16175194343) (lf 16175194343)) (lf 3539291)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 1826971) (lf 927837185984806952) (lf 1826971) (lf 1826971)) (node (lf 51132458688581) (lf 909834883244310596) (lf 51132458688581) (lf 51132458688581)) (node (lf 140753663541480) (lf 120959567364166) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 83572548509828) (lf 138549404860456) (lf 83572548509828) (lf 83572548509828)) (node (lf 16040452267) (lf 7527082325669036064814) (lf 16040452267) (lf 16040452267)) (node (lf 16309182611) (lf 9002677715489687502856) (lf 16309182611) (lf 16309182611)) (node (lf 113643491687329514818043960) (lf 1044936275599687736) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88520417976457) (lf 16644333688) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136309) (lf 1135039055815114824) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853197) (lf 115458116829196) (lf 14832853197) (lf 14832853197)) (node (lf 1153058960071049438) (lf 1098989367538319434) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 84628054252200188107210760) (lf 810731500642664472) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 13758931077) (lf 1004410478975811604) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266164902) (lf 93469628776486) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326265))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 138546787188776) (lf 417827) (lf 417827)) (node (lf 121509793849541) (lf 122608834773062) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 16375513168) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 138551552344108) (lf 13624369291) (lf 13624369291)) (node (lf 102816485367955) (lf 12080185396) (lf 102816485367955) (lf 102816485367955)) (node (lf 134154513055892) (lf 6272640657369000624136) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056315) (lf 111056580591676) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 79169669365776) (lf 12013756563) (lf 12013756563)) (node (lf 136901614280857) (lf 138552290541646) (lf 136901614280857) (lf 136901614280857)) (node (lf 1827023) (lf 882782498147827724) (lf 1827023) (lf 1827023)) (lf 3326211)) (node (node (lf 6107144219) (lf 1116976278525247512) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575395639430) (lf 1826876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093924) (lf 108863060230186) (lf 136355080093924) (lf 136355080093924)) (lf 3227975))) (node (node (node (lf 1105927) (lf 13087408144) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 819754091852234796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 134155384815696) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582645) (lf 91266713354278) (lf 16980582645) (lf 16980582645))) (node (node (lf 112710479126669) (lf 1135007172595253302) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864341) (lf 1116992771199664182) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106505241) (lf 7305793433487435923464) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329366109) (lf 909834882237677636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147925139) (lf 1080943082922901520) (lf 12147925139) (lf 12147925139)) (node (lf 33539064504365) (lf 9127583752) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892515) (lf 76973062422540) (lf 1892515) (lf 1892515)) (lf 3195157)) (node (node (lf 51129237020685) (lf 10469310492) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166948361) (lf 884831) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722466349) (lf 12348522552) (lf 62129722466349) (lf 62129722466349)) (lf 3227987))) (node (node (node (lf 22541129293831) (lf 810737553593761820) (lf 22541129293831) (lf 22541129293831)) (node (lf 1053944579064422562) (lf 131948912115756) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843385361) (lf 120953527591004) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130743) (lf 1044936275599523896) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 13691543628) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 1080976068271767624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 990866690986934280) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 108857557385286) (lf 1056879) (lf 1056879))) (node (node (lf 10268893331) (lf 83565836828696) (lf 10268893331) (lf 10268893331)) (node (lf 17181376672) (lf 1004400582834143244) (lf 17181376672) (lf 17181376672)) (node (lf 15638241477) (lf 9932996628) (lf 15638241477) (lf 15638241477)) (lf 3457321)) (node (node (lf 990879889489035404) (lf 112160655638556) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 113813212455051) (lf 1004411580500721714) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 14764703804) (lf 16040943791) (lf 16040943791)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1138821) (lf 1138821)) (node (lf 999887088542466190) (lf 98960878764072) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51132458688525) (lf 107758515585092) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255332403) (lf 13556645962) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033271307) (lf 13086818348) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 11677532206) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443482323) (lf 101164197019656) (lf 16443482323) (lf 16443482323)) (node (lf 136905775554745) (lf 990893080339775544) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 720655664502898824) (lf 1135039060579942512) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638497305) (lf 117661435084876) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053766813) (lf 9396125708) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 7248478288) (lf 17249050873) (lf 17249050873))) (node (node (lf 88520954912905) (lf 9297969744653746339864) (lf 88520954912905) (lf 88520954912905)) (node (lf 47834058006599) (lf 1004418175557320724) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129453998121) (lf 107763280150566) (lf 62129453998121) (lf 62129453998121)) (lf 3522875))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 13825065000) (lf 1368103) (lf 1368103)) (node (lf 120960038027460) (lf 1099000917913403462) (lf 120960038027460) (lf 120960038027460)) (node (lf 13724936103172250681444) (lf 14764703832) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 42333143965709) (lf 837768497676632116) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 9298077846437966217268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254343) (lf 801715505831755784) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599019) (lf 7248412732) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 810727101253910544) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 136353804124246) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 882782500026875916) (lf 876647) (lf 876647)) (lf 3260681)) (node (node (lf 12550643867) (lf 117657945423896) (lf 12550643867) (lf 12550643867)) (node (lf 57729259987013) (lf 13556768842) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 120957688315946) (lf 7315742795) (lf 7315742795)) (lf 3195211))) (node (node (node (lf 4765048839) (lf 810737553325326360) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 927840484519739436) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 1004423677276291154) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114357) (lf 909820589123387434) (lf 16712114357) (lf 16712114357))) (node (node (lf 918813498284261508) (lf 12483584058) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025331) (lf 131953610063926) (lf 134702591025331) (lf 134702591025331)) (node (lf 1549287205854838808) (lf 882780301003620360) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 114852675792889672658419804) (lf 107758045757508) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99516071190661) (lf 113259361976336) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723570860077) (lf 882780300131205128) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 91269397528596) (lf 1990851) (lf 1990851)) (lf 3424537)) (node (node (lf 86322065875085) (lf 85766739165212) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874249) (lf 1004396186532397094) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016382146554406048989228) (lf 115461069619256) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 10940022812) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898317) (lf 13690830892) (lf 33538124898317) (lf 33538124898317)) (node (lf 12396716465226540220432) (lf 76974940848136) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577781943) (lf 8117450199120411656248) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 1135019269370642508) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 981897974504865864) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 1044909887589253128) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 945864780647383110) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 10200875032) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 1004418175020449804) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 828743699323617300) (lf 7047274567) (lf 7047274567)) (lf 3457325)) (node (node (lf 221199) (lf 131951865233436) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 122607492759602) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 108864805060676) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 10805813401) (lf 100060390408232) (lf 10805813401) (lf 10805813401)) (node (lf 44535388872717) (lf 1044942872669577284) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 127556905664586) (lf 16443662547) (lf 16443662547))) (node (node (lf 80396297311661228071944203) (lf 119857706909740) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16174669969) (lf 819754093060210740) (lf 16174669969) (lf 16174669969)) (node (lf 16443400341) (lf 111059801817096) (lf 16443400341) (lf 16443400341)) (node (lf 136905641238713) (lf 107758045659196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570207763) (lf 7526956208386795044880) (lf 5570207763) (lf 5570207763)) (node (lf 11511025036863824265240) (lf 131955086458956) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103053652125) (lf 828739303156154380) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105593) (lf 1098999263142838352) (lf 2105593) (lf 2105593))) (node (node (lf 6789122479188201341064) (lf 837753098406936600) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 98531217785703672605851654) (lf 122605479493652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 11140792358) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 14630469672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 122609103208522) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13724936101522781798452) (lf 127558113624156) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 81000834017446539126980612) (lf 12080930868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538930286643) (lf 119858847760436) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116164759) (lf 8560117987306438590472) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315707) (lf 127550328864828) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836931263069331474) (lf 9664036880) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 138001260109995) (lf 138553095848026) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 8560199054298754662412) (lf 1892581) (lf 1892581)) (lf 3293453)) (node (node (lf 12550627467) (lf 138548666662936) (lf 12550627467) (lf 12550627467)) (node (lf 44535120453641) (lf 14093639762) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 101167015591986) (lf 16040943787) (lf 16040943787)) (lf 3440975))) (node (node (node (lf 13355786375) (lf 918823944382414872) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 1135006070465789996) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 1099000918718709842) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298276040563618513076) (lf 990885382684606506) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3154255887) (lf 1135009371618508858) (lf 3154255887) (lf 3154255887)) (node (lf 134152768102578) (lf 12482838586) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584825608357357961242) (lf 8560181037701221892104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 1098986069003206724) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537312389) (lf 136349106503696) (lf 10537312389) (lf 10537312389)) (node (lf 68723570810909) (lf 122604673957896) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 9932603412) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 121506840682645) (lf 98966515908636) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979639883) (lf 122606687289382) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 12348915768) (lf 7584211023) (lf 7584211023)) (lf 3227993))) (node (node (node (lf 79791760605869319544422404) (lf 1134996726765027356) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532865973856059404) (lf 14362001452) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12470512453668972421186) (lf 630578720528236552) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621122649) (lf 909828285167910968) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 44531361882121) (lf 1135020368882270286) (lf 44531361882121) (lf 44531361882121)) (node (lf 828762948696850582) (lf 1080981565829988424) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1810525) (lf 666609716570521612) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 1044943972449714246) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 837753097467297816) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 76973062479884) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 909808495837659156) (lf 16577798375) (lf 16577798375)) (lf 3506479)) (node (node (lf 778255) (lf 100059182366760) (lf 778255) (lf 778255)) (node (lf 8634004080183119200394) (lf 122607895183416) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 70926084186193) (lf 120959433146436) (lf 70926084186193) (lf 70926084186193)) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 1826977) (lf 131948911886376) (lf 1826977) (lf 1826977)) (node (lf 51132727140427) (lf 120952655151164) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577380161132188991568) (lf 13288210502) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 79174032212100) (lf 1335336) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328850567594819598) (lf 1117024657037197356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134419) (lf 666607517010395144) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943320) (lf 9002920936257845018680) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10035389081661512712200) (lf 1080983770423492698) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1515577) (lf 16107044936) (lf 1515577) (lf 1515577)) (node (lf 1567320846287716428) (lf 107761535320076) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 2023663) (lf 1044946171204403274) (lf 2023663) (lf 2023663))) (node (node (lf 48932092846101) (lf 1134990677302935576) (lf 48932092846101) (lf 48932092846101)) (node (lf 11953940559313576148996) (lf 1004393986301149204) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 1044916484390453268) (lf 16577781959) (lf 16577781959)) (lf 3424567))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 1319057) (lf 589864) (lf 1319057) (lf 1319057)) (node (lf 51132458639373) (lf 945864779774967878) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 14764703824) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 136350381572140) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 102266661453876) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134155184259268) (lf 127552476479496) (lf 134155184259268) (lf 134155184259268)) (node (lf 1121531563521933496) (lf 1044943972181000252) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161191059) (lf 702640711539064848) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297241) (lf 119860592590926) (lf 136901614297241) (lf 136901614297241)) (node (lf 778319) (lf 76971183144972) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 1044956066809086040) (lf 3285391) (lf 3285391))) (node (node (lf 828750302635262088) (lf 963853888912949272) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1035945575865442498) (lf 14966734898) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465828) (lf 101166478721066) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 819744752043212816) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 810743593928343596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100949364644900102929465358) (lf 122609640030288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549875) (lf 16375513196) (lf 16980549875) (lf 16980549875))) (node (node (lf 112709673787531) (lf 107214598111286) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412501) (lf 918834384642572342) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553853078) (lf 990866690986704904) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 891820483728162884) (lf 2072701) (lf 2072701))) (node (node (lf 99516071190675) (lf 837748700360425488) (lf 99516071190675) (lf 99516071190675)) (node (lf 137451504287898) (lf 630578720997998600) (lf 137451504287898) (lf 137451504287898)) (node (lf 1925351) (lf 76973062357004) (lf 1925351) (lf 1925351)) (lf 3490065)) (node (node (lf 15944730714125) (lf 837755296490520604) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874309) (lf 14967079004) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930667) (lf 120958225186866) (lf 68727060930667) (lf 68727060930667)) (lf 3260753))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 112155286896684) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843418185) (lf 7248535640) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130803) (lf 97862441107506) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 1597512) (lf 9731956875) (lf 9731956875)) (node (lf 30239992635415) (lf 117660227125306) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 1044909887320621064) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105000128732) (lf 990899677409542212) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3691192343) (lf 8855139800492854706200) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 666609717040283660) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 115458653700116) (lf 7315693637) (lf 7315693637)) (lf 3522847)) (node (node (lf 990879889489084564) (lf 1080949679992668188) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291233316286277107722) (lf 1004418177033715754) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 655420) (lf 16175194319) (lf 16175194319)) (lf 3195229)))) (node (node (node (node (lf 286739) (lf 3506545) (lf 286739) (lf 286739)) (node (lf 1237135) (lf 11677319208) (lf 1237135) (lf 1237135)) (node (lf 59928551710789) (lf 1004413780731969604) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 127556637229126) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 98966985670700) (lf 1138699) (lf 1138699)) (node (lf 11745419407) (lf 98967723868206) (lf 11745419407) (lf 11745419407)) (node (lf 133605361377491) (lf 91268592222216) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 101162318168120) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731940489) (lf 16644595832) (lf 9731940489) (lf 9731940489)) (node (lf 31339772715033) (lf 1135043453861691464) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353243) (lf 9395961868) (lf 16980353243) (lf 16980353243)) (node (lf 8658067577) (lf 115455969345616) (lf 8658067577) (lf 8658067577))) (node (node (lf 84122774184073) (lf 7527082313574408159256) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369543813) (lf 1004411578487455764) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 97867675353126) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 13690830888) (lf 1368227) (lf 1368227)) (node (lf 112713566560397) (lf 990900776048754758) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867123) (lf 14093582418) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624500363) (lf 107214061240366) (lf 13624500363) (lf 13624500363)) (node (lf 133603213615283) (lf 1080962874132201524) (lf 133603213615283) (lf 133603213615283)) (node (lf 134155184144532) (lf 6567788562548890320904) (lf 134155184144532) (lf 134155184144532)) (node (lf 8389615707) (lf 5906235452) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 918813493921382416) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 119861129461846) (lf 16711622809) (lf 16711622809)) (node (lf 843877) (lf 882782498684698636) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 6107389979) (lf 1134990677303164952) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 13154115652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355549880550) (lf 111062083518506) (lf 136355549880550) (lf 136355549880550)) (lf 3260743))) (node (node (node (lf 2617319431) (lf 734172511369134104) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 837768490630152236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 115455096979538) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028021) (lf 909818391442309158) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112710479093893) (lf 107214866546746) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325524299797) (lf 112162400469046) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882073) (lf 882780299124572168) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366077) (lf 8117477227315245695044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86321931657349) (lf 1116971880478736400) (lf 86321931657349) (lf 86321931657349)) (node (lf 33539064504349) (lf 14966390792) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 1098955282677694476) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 51131384569877) (lf 1080949679992406044) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259970569) (lf 1826924) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 107764488110136) (lf 68726792233005) (lf 68726792233005)) (lf 3277139))) (node (node (node (lf 22541666164743) (lf 819744752848519196) (lf 22541666164743) (lf 22541666164743)) (node (lf 1053937981793255562) (lf 136347495497772) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396716465226540220488) (lf 122610311331932) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16577880279) (lf 1098979471933276216) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 13690830915) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 1117004865827602504) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855771) (lf 1044909887320686600) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056863) (lf 1044943972181082182) (lf 1056863) (lf 1056863))) (node (node (lf 10268893319) (lf 810731499300388888) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 882782499154460684) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 134150351650836) (lf 16443547845) (lf 16443547845)) (lf 3162411)) (node (node (lf 270351) (lf 113260167282716) (lf 270351) (lf 270351)) (node (lf 129207314784459) (lf 1004413779524010034) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 15570108476) (lf 16040911055) (lf 16040911055)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 2214830105) (lf 918833285130780712) (lf 2214830105) (lf 2214830105)) (node (lf 59928551710733) (lf 122608700555332) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 115462277578826) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885804043) (lf 112163272884268) (lf 2885804043) (lf 2885804043)) (node (lf 1071952929991475342) (lf 1080959575597318190) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832787605) (lf 9127297032) (lf 14832787605) (lf 14832787605)) (node (lf 136905775456441) (lf 1044936275868319800) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 684626311150501904) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 9150548943038434689100) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353229) (lf 134149814779916) (lf 16980353229) (lf 16980353229)) (node (lf 17249050865) (lf 134148203937872) (lf 17249050865) (lf 17249050865))) (node (node (lf 101715631349909) (lf 819738699897421848) (lf 101715631349909) (lf 101715631349909)) (node (lf 47834057990151) (lf 81370236518420) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500509225) (lf 111061815083046) (lf 66527500509225) (lf 66527500509225)) (lf 3309885))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 1117005965339246632) (lf 30239724216359) (lf 30239724216359)) (node (lf 990904631520952460) (lf 122609103142986) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434676557187077582389300) (lf 15570108504) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 42334217707533) (lf 107214463893556) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929061900174174208146) (lf 113261777895476) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215052822) (lf 7231952413996934955016) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599003) (lf 134148203872316) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139004497941) (lf 837748699420786704) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 138552827412566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 909804095912099852) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 14698127515) (lf 119856968712216) (lf 14698127515) (lf 14698127515)) (node (lf 40136939708425) (lf 14966931530) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 127554758180906) (lf 7315742763) (lf 7315742763)) (lf 3244363))) (node (node (node (lf 9597689991) (lf 819744752580083736) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 963869282075574316) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998018190) (lf 1044950569250971730) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549861) (lf 93464394596394) (lf 16980549861) (lf 16980549861))) (node (node (lf 918820095555379338) (lf 1080966176089964602) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702322573461) (lf 136351656640566) (lf 134702322573461) (lf 134702322573461)) (node (lf 12691900403601495359512) (lf 9002893888271801679880) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852675792889672658288700) (lf 990899676335702084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268876933) (lf 117657408552976) (lf 10268876933) (lf 10268876933)) (node (lf 68723570860061) (lf 1004410478170505224) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 93468420816916) (lf 1990819) (lf 1990819)) (lf 3490073)) (node (node (lf 121506572230805) (lf 10469343260) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745161) (lf 1004400584578973734) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630434348) (lf 12348751928) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 13087506460) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723179) (lf 1080976068271767596) (lf 59927477723179) (lf 59927477723179)) (node (lf 12396716465226405969936) (lf 630578718649188360) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577650871) (lf 8560172056890246201400) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 13825761358) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 13825065032) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1098953083654602760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 990900775847395398) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 1116976278524985368) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 76972190007308) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 81369229656084) (lf 7047274535) (lf 7047274535)) (lf 3522861)) (node (node (lf 778267) (lf 136349911810076) (lf 778267) (lf 778267)) (node (lf 129206509461643) (lf 1099000916571226162) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974385) (lf 111063828348996) (lf 1974385) (lf 1974385)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 12214255656) (lf 10805813393) (lf 10805813393)) (node (lf 59929625501773) (lf 107759388057668) (lf 59929625501773) (lf 59929625501773)) (node (lf 16443662515) (lf 13556875338) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722763) (lf 1335340) (lf 9597722763) (lf 9597722763)) (node (lf 1974417) (lf 7527091336166825705524) (lf 1974417) (lf 1974417)) (node (lf 16443482309) (lf 9127460872) (lf 16443482309) (lf 16443482309)) (node (lf 141303956185273) (lf 1044942872669356092) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570453523) (lf 83572547584016) (lf 5570453523) (lf 5570453523)) (node (lf 12416639157) (lf 136353133035596) (lf 12416639157) (lf 12416639157)) (node (lf 1135028616763637916) (lf 8117396131735627300876) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105585) (lf 127550597431376) (lf 2105585) (lf 2105585))) (node (node (lf 720660063086346376) (lf 102264782405656) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 98531217821732469624815622) (lf 1099000914557960212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 120957419880486) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 16107044904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960037978252) (lf 990902975072010314) (lf 120960037978252) (lf 120960037978252)) (node (lf 13724936103172250566708) (lf 14764834908) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 81000834017453136398098442) (lf 13087703092) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 31339638579221) (lf 9298140896832749518900) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 882780298319200264) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 7248478268) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182836929063844724740) (lf 1134986279256424464) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001260109979) (lf 136355548954736) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 909804097791148044) (lf 1925349) (lf 1925349)) (lf 3326221)) (node (node (lf 14698111115) (lf 9150666008041444212760) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745223) (lf 14966997074) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846250187) (lf 11945869362) (lf 16846250187) (lf 16846250187)) (lf 3490127))) (node (node (node (lf 11208351879) (lf 918841536568459288) (lf 11208351879) (lf 11208351879)) (node (lf 32438747504683) (lf 100060390408236) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523155985) (lf 120952655151192) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023543) (lf 828760191998033970) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 1135014320964337722) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296319124) (lf 1080966172667084858) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825607806998102042) (lf 891787500258377736) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606975708) (lf 990899676335767620) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12147990677) (lf 138548129792016) (lf 12147990677) (lf 12147990677)) (node (lf 68723570745373) (lf 1004418174752014344) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 107762072190996) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 121506840682637) (lf 100066027552796) (lf 121506840682637) (lf 121506840682637)) (node (lf 50033081278475) (lf 1044926379995160614) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 134152767569976) (lf 7584210991) (lf 7584210991)) (lf 3277145))) (node (node (node (lf 84122371432583) (lf 10939105320) (lf 84122371432583) (lf 84122371432583)) (node (lf 1351139265865949196) (lf 14630469676) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 12470512451469747699730) (lf 8117197971152999383048) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077785) (lf 909828285704781880) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035172900632860393480) (lf 14362632278) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107986675685277862) (lf 1117010363385823304) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718605901) (lf 91268860657676) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105567) (lf 111056580640842) (lf 2105567) (lf 2105567))) (node (node (lf 7896026202252887867526) (lf 83567715909656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1613893) (lf 122604942622732) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 81369766690836) (lf 15638257863) (lf 15638257863)) (lf 3162419)) (node (node (lf 86441664369572614215221262) (lf 102258474057768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058123378647646346) (lf 1004418177973239864) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323242088) (lf 127556503011396) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178861))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 1269911) (lf 136347495268392) (lf 1269911) (lf 1269911)) (node (lf 59928820162635) (lf 7248535612) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194345) (lf 115462009143366) (lf 16175194345) (lf 16175194345))) (node (node (lf 83572078723204) (lf 1597480) (lf 83572078723204) (lf 83572078723204)) (node (lf 11745452199) (lf 1135043453861691436) (lf 11745452199) (lf 11745452199)) (node (lf 16309248211) (lf 8117233999950018412552) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950943288) (lf 101160975990840) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956877) (lf 16107462768) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 16643981384) (lf 31339772813353) (lf 31339772813353)) (node (lf 12839492372788972978204) (lf 108861046964236) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2023647) (lf 111057922883658) (lf 2023647) (lf 2023647))) (node (node (lf 48932092846089) (lf 783709902878392344) (lf 48932092846089) (lf 48932092846089)) (node (lf 11953940561512599404548) (lf 1004403881905946644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 81371108933652) (lf 16577781927) (lf 16577781927)) (lf 3473719))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 131948912115752) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 1004418178912763974) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 15570108496) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 136352529055788) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 927840484519903284) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120960373522580) (lf 9127690248) (lf 120960373522580) (lf 120960373522580)) (node (lf 1153058410315186360) (lf 108858899480636) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013723795) (lf 85771570872336) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 131955220676686) (lf 12416622745) (lf 12416622745)) (node (lf 1827035) (lf 76971720015884) (lf 1827035) (lf 1827035)) (lf 3293443)) (node (node (lf 1269787) (lf 10201137176) (lf 1269787) (lf 1269787)) (node (lf 963883583311200390) (lf 14966784056) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465828) (lf 11408998442) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 107212047974416) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652258) (lf 95662343831596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100949364644900102929432590) (lf 14965997648) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662517) (lf 765703200144965670) (lf 16443662517) (lf 16443662517))) (node (node (lf 112710479093899) (lf 1080963977066709046) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538930286613) (lf 12214403126) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 1044909887320457224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889558125) (lf 891820484265033796) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268876947) (lf 918813493921644560) (lf 10268876947) (lf 10268876947)) (node (lf 137451504222362) (lf 666607518017028104) (lf 137451504222362) (lf 137451504222362)) (node (lf 1990887) (lf 990868890010189836) (lf 1990887) (lf 1990887)) (lf 3522833)) (node (node (lf 18143888187405) (lf 85766739132444) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120437257) (lf 15570108511) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 127555295051826) (lf 68727060930637) (lf 68727060930637)) (lf 3162451))) (node (node (node (lf 7305658333200028598407) (lf 89620666974236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 113254932742188) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535388905489) (lf 14966161496) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130791) (lf 1044932977064804402) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 927853686511222860) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258023) (lf 136351925076026) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139035) (lf 74774039101448) (lf 138003542139035) (lf 138003542139035)) (node (lf 140754468896988) (lf 909835982286176326) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 5838675991) (lf 9150287705672744402968) (lf 5838675991) (lf 5838675991)) (node (lf 1515681) (lf 9396019212) (lf 1515681) (lf 1515681)) (node (lf 7852564549) (lf 9932832788) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 990879889489084556) (lf 1116978477548503068) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 120410416455883) (lf 122606955724842) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 14093533244) (lf 16175194287) (lf 16175194287)) (lf 3244381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 819754091852234792) (lf 1826967) (lf 1826967)) (node (lf 42336231399437) (lf 945863680263340100) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 13288439878) (lf 7852679251) (lf 7852679251))) (node (node (lf 1006739467) (lf 100066497314860) (lf 1006739467) (lf 1006739467)) (node (lf 16040452263) (lf 819750794525327406) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 93467615510536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955257345633878072) (lf 1098979471933440056) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10805715085) (lf 16912769148) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136297) (lf 113263388508236) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 120955675049996) (lf 14832853149) (lf 14832853149)) (node (lf 8658067569) (lf 120952453791824) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715094462613) (lf 98966247473176) (lf 101715094462613) (lf 101715094462613)) (node (lf 1026932878448541828) (lf 1004413777510744084) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 101166210285606) (lf 66528037642313) (lf 66528037642313)) (lf 3473723))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 1080976068271767592) (lf 1400995) (lf 1400995)) (node (lf 121509793849485) (lf 1044943972181205062) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867109) (lf 127557442535506) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1155085) (lf 11678277678) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 1135006070465953844) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 8560036922513145774088) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 120952453726268) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 9664004112) (lf 14161436819) (lf 14161436819)) (node (lf 1116994424628740248) (lf 9298140915524447191126) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 876645) (lf 8117450174931155845132) (lf 876645) (lf 876645)) (lf 3178761)) (node (node (lf 10537361555) (lf 112160387203096) (lf 10537361555) (lf 10537361555)) (node (lf 44535120453701) (lf 14966882372) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355549880548) (lf 11409162282) (lf 136355549880548) (lf 136355549880548)) (lf 3293511))) (node (node (node (lf 4764803079) (lf 89620398571544) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174537) (lf 98960878764076) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998051014) (lf 122609640079442) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712114405) (lf 1044926379995037734) (lf 16712114405) (lf 16712114405))) (node (node (lf 702640716170477700) (lf 918836589504331834) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11363716799950966136882) (lf 113261912113206) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 66526426767385) (lf 882780299661443080) (lf 66526426767385) (lf 66526426767385)) (node (lf 68727329235005) (lf 8560199085085080240196) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 99516339658901) (lf 1134986279256653840) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723570860085) (lf 1004393985495842824) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 990868891083964428) (lf 1925315) (lf 1925315)) (lf 3293461)) (node (node (lf 51131384569869) (lf 1116978477548240924) (lf 51131384569869) (lf 51131384569869)) (node (lf 57730333810761) (lf 16375513183) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016824881924623630630988) (lf 108863999754296) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293523))) (node (node (node (lf 22541666230281) (lf 837759151358033948) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578863022218) (lf 138546787188780) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12396576851988690042896) (lf 134155384815724) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577880247) (lf 7305793459875714990136) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 13691805772) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 1135019264605519944) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 74774039166984) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007711) (lf 108858899562566) (lf 1007711) (lf 1007711))) (node (node (lf 12282175639) (lf 83567715876888) (lf 12282175639) (lf 12282175639)) (node (lf 581699) (lf 1004411577950584844) (lf 581699) (lf 581699)) (node (lf 134155989721284) (lf 747678906030800916) (lf 134155989721284) (lf 134155989721284)) (lf 3309867)) (node (node (lf 778273) (lf 117658213859356) (lf 778273) (lf 778273)) (node (lf 120410282221707) (lf 122607492530226) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911023) (lf 884796) (lf 16040911023) (lf 16040911023)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 2214830097) (lf 12080021544) (lf 2214830097) (lf 2214830097)) (node (lf 51132727140421) (lf 990899676537126980) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577896691) (lf 13556711498) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885902347) (lf 113262784528428) (lf 2885902347) (lf 2885902347)) (node (lf 1433745) (lf 113261375242286) (lf 1433745) (lf 1433745)) (node (lf 16443400389) (lf 107761266884616) (lf 16443400389) (lf 16443400389)) (node (lf 141303956283625) (lf 891820483057057852) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1812111379) (lf 6641512492847125954576) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119897) (lf 119860458373196) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832738461) (lf 765688907835981836) (lf 14832738461) (lf 14832738461)) (node (lf 2105597) (lf 1044956066809086032) (lf 2105597) (lf 2105597))) (node (node (lf 101715094446217) (lf 100065759117336) (lf 101715094446217) (lf 101715094446217)) (node (lf 98531217821735768226848834) (lf 122605479329812) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205487820872) (lf 11140726822) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 30239321546759) (lf 14362001448) (lf 30239321546759) (lf 30239321546759)) (node (lf 112713499443340) (lf 1004418179181199434) (lf 112713499443340) (lf 112713499443340)) (node (lf 13724936103172250681396) (lf 884824) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 42334217805837) (lf 963869287243235380) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929061901273685835922) (lf 117659824472116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 828737103596027912) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 115454627168316) (lf 16980598971) (lf 16980598971))) (node (node (lf 83417800140907063963435012) (lf 79169669398544) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550600218) (lf 131956025983066) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 909804096448970764) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 12550627475) (lf 131951596797976) (lf 12550627475) (lf 12550627475)) (node (lf 48933703852103) (lf 778320) (lf 48933703852103) (lf 48933703852103)) (node (lf 7181262891) (lf 11409391658) (lf 7181262891) (lf 7181262891)) (lf 3293515))) (node (node (node (lf 10134560903) (lf 83567715835928) (lf 10134560903) (lf 10134560903)) (node (lf 1333122668064743462) (lf 12080021548) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8781650092016033906830) (lf 115455969452114) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549813) (lf 1044928579018293290) (lf 16980549813) (lf 16980549813))) (node (node (lf 918820095354028164) (lf 1080971125435793466) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025301) (lf 138550679928886) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549304248486395928) (lf 891787498379329544) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 114852675792889672121417788) (lf 1044942872669454404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12147957909) (lf 119856431841296) (lf 12147957909) (lf 12147957909)) (node (lf 33538661785629) (lf 891787499385962504) (lf 33538661785629) (lf 33538661785629)) (node (lf 1597603) (lf 97866467393556) (lf 1597603) (lf 1597603)) (lf 3391773)) (node (node (lf 121506572230797) (lf 95667980976156) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 1004413778718703654) (lf 1663051) (lf 1663051)) (node (lf 110016824868412175078228012) (lf 120958627840056) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3178841))) (node (node (node (lf 79791760533807327459983364) (lf 1080953531236483100) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403964941) (lf 1117004865827602476) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 7231754255613330292744) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 882806689282687032) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 13826023502) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669463) (lf 1080977167783411784) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 81373255860236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 1044943972181147718) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 810731499300421656) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 122604942458892) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 81369766526996) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 778263) (lf 9150666010240467468316) (lf 778263) (lf 778263)) (node (lf 8634058124478226456770) (lf 1004411580903374904) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856946257) (lf 13153992772) (lf 62129856946257) (lf 62129856946257)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (node (lf 1319069) (lf 102259413696552) (lf 1319069) (lf 1319069)) (node (lf 51132727140365) (lf 122608700719172) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577880275) (lf 134153975529546) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403029131) (lf 1597484) (lf 10403029131) (lf 10403029131)) (node (lf 16107552912) (lf 7896026217641687826484) (lf 16107552912) (lf 16107552912)) (node (lf 14832672917) (lf 115457848393736) (lf 14832672917) (lf 14832672917)) (node (lf 1153058410315284712) (lf 108857020432444) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 9150269686876188377104) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 138552156323916) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 8560117989505461846028) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 1099005860212703312) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278484) (lf 9150422813661565763608) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 127008023109831) (lf 14966636582) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205353373736) (lf 127554489745446) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 89619861667856) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 16643981352) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 111057922941002) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 134155183489116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 81000834017453136196747268) (lf 1080962877555081268) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864371) (lf 131953475846196) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951430) (lf 891787497708158984) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 134148203937852) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182836931262867980292) (lf 95667175669776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260044443) (lf 138554572243056) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 76971720179724) (lf 1990885) (lf 1990885)) (lf 3375377)) (node (node (lf 14698373275) (lf 9298275989428408090648) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964745) (lf 778328) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250155) (lf 107764085456946) (lf 16846250155) (lf 16846250155)) (lf 3178833))) (node (node (node (lf 13355835527) (lf 10200834072) (lf 13355835527) (lf 13355835527)) (node (lf 32438613270539) (lf 12214255660) (lf 32438613270539) (lf 32438613270539)) (node (lf 62127843434569) (lf 122610311200856) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147479) (lf 97861904072754) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723147) (lf 113262784528456) (lf 5301723147) (lf 5301723147)) (node (lf 134152566751380) (lf 1116994970222919738) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733439179) (lf 909801897425715208) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754468946164) (lf 1044942872669519940) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12147925125) (lf 702645107438092312) (lf 12147925125) (lf 12147925125)) (node (lf 95509714816837451367415836) (lf 74773166751752) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852597349) (lf 108861583835156) (lf 7852597349) (lf 7852597349)) (lf 3440927)) (node (node (lf 121506572181645) (lf 837755297430192156) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233317385855918146) (lf 122606687453222) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 13153894460) (lf 7449731119) (lf 7449731119)) (lf 3391835))) (node (node (node (lf 84122371432581) (lf 102265520603176) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 16107044908) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 8559919828922833928200) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 8117477220718175928376) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389073414974177288) (lf 14362894422) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1107986675685277846) (lf 14630469704) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51133398229021) (lf 93467883945996) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 1044946171204337738) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 918817891967926296) (lf 1253401) (lf 1253401)) (node (lf 11953940561512800755778) (lf 1099000914021089292) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638257831) (lf 990873288056635412) (lf 15638257831) (lf 15638257831)) (lf 3309875)) (node (node (lf 1319067) (lf 4832198696) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 122607895412792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577312605488510992464) (lf 13154222148) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p30765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ca27bc52709ed3cf61bc8f3ca08b0ddc8254325864a4112808c22f202140de2ab90369eff14a47bf41eb846207aa2eac22d0ba9419e01f9065a0660582831c5690cb51d4e40e8752a0c305440ce505f9fe20e1282ec11b2079416e2b485a720b3151c32d4785903a1e1282bc639070a41563d18814a0a7046481e505185120294136504f8eee1da2826c74f1029412e032858907591ac611886b70d620ada824c0f101da00b21c2c36d0709411e2a4802104914116335904382de0bfa662c1bd01ca084a3aec7990eb9066e110819a990f1adc1a14c7d8afe16aa63ac5e30bc2156217dc16f05f5206e40e881a98e331d463e81cd039e31c263ecc87039231f2641c57f0b4d31d66418c7503963312820c059207f00fc040499f850e09aa4b3c967133e0d444c1503d86da00ec09e8ff1070940ee1bc85c10ab140e6021808aa06f1524010824aa06b00640108080a067007404050318df61b8a817c059049540b62c385830e150a9611582a4a057086c0cd50298d6e0d12813c5b5045209d47cf4fb58e2a3ed2812c71706d5408e2b9804f0b36408603d87358ff61fac39a501f8442068a80ec30102de05dc043501b845a15fc123501984460daa80bc0db0509405635b8346a02706cc0f350118b8202b4137500f8e1a18c436a500d8ac2166a805c5ef0bd61562804c4b109a93b7e114809104c527864a389e101622992763d0091dbe0f04763472184ee1c82804c3cd076a3bda803c4cf15f1400e26684cb160d34e669c90031a5e10346a750039a72400c2058d32a00b0f342b08384a007104469ccd3d1a72108c69450018dfe1bdc3534fff82e2130a7fec413081e3b927fdc039070d3fe60ff820703390e1e2b283868e43109c2b285b506da08a404880390e411e8e3f587a29fef07fc10381a28e9f1fac3a74ff58c12181c3854ff3863218e27f8c7a50ea31e5c3a84fef8a8a151c3614ecb8b123b2a7f6c7170dc53fae2ee836501b60a0a7f4c5dd0b9218027f3c36d083215941c14fe581b21c4c3854fe38d2a1a743854fe1830604f27efc09904c11df6412877c9fbb3f742e485cb163d3f7653985c715053f6e1108fd981d6044a76dcdff0ac638020d2c1a51db2159c79041a58ac6159476d41a1834208040d24fd7825e123a174c36305d13f5601a838300ee3f4e398879c9fa300d41c14fcf85da3b2a787ced308463c3a7e6ced3084e34fa7e5c0a307f13f260da81b107f11dde41a87768eaf20ac3ab4fc784463d760b881a28f733d743dc40d98d661ac42ac40d581aa004c06c4249845a09227a3c0a307f53b2e1168f469a6b34d476c8d2b1d9534d669a840f081a351269acf01084e34d27e2c5690d36169a289c6b50a261b8a695c415081a34aa7e1c5dd046a0a12229c52b01ea114a7e0c0a307f93efe35c848709e93ef66668ce7084e31e27ddcfbb1db210946a24fbb884610a46954ed59a823c642138ed49f7305bc111832103453ede35f8fb58bc21c2a7d9c5270d821c2a7d8c047071d3ebe32586e083d7189c09782b283d307a40ff81ea9f3f14e47cf85d69f5b0b1408c813e9f5715dc029839c8e63209c3984fa984fe03e414f46a98d6e1c2a352c6a90df21a927d3c7150db93e9636584290bad3e8e018842101f602ea7d0c7a70f350dfe1b6837e9f3f1ff441287ee9f3b1b2c31d4f9b8b66174a7ccc03d021a034a7cbc36d070d3e562da82770ba53e4e366852e9f23086c0cf4f8f819e074c0ec82129f1b0e0c2eb8f8b8f3e200640b88008edb1b3431d47258e4a204c31d472184c61db4390879b070d3e2633a817b05fd1ec63d888250f353e1e0c9818d04253e162b3803b070d3e0e31286c105693e0608d813e9eff19d40bd84c28e9b20143a64f7d8d221a5c3854f7b808a0e3a7bcc1670cbe062c410c68d0eab1d543f688209eef0d8c0b2866105d63dd63468f738f0620d440c4f6b8d6a13d2045c0a1019d02260458011011117661bc8f6a8bab15fc1798061049514be2ec852f0ba93dc67b7819502c13dbe7ac8213031e05827b6c5b30822175a7b5c5c1015a0fea7b4c6bf06853d9e050828704d93d960b080231eb2043c0674f598242047c10947679eb21d9a229c5f108a53d8e29585f108ad1b9e13a8db28dcb1b9437b86e69e8308c416a8f409ec314ac22947af8fd61eba7afc287053d3d467a8876c9ebb20d44034f5b904a1ec23d3c7210f4d3d6641287f49b5b16d42d98dac9eaf20943b647f78f521eca3c5c17104251cb6396878a8f9b1c943e647238e461fda3d4c7230f513d563da88170f951ca6394876e9ea71ec47a8c8250ff91ede2b4856b1c011ca639487b69e9f20943b34f4d8aea166a3a1c80b0e853d2e0ba8179005905ce0bb817300593d260b6816b00593d1e032824a9e8b149c1f3845283f307e40f986af066e1b5c3c6883510513d0e168812305653d06091861d05653cfe100820703cd3cf60d881b507f93cc60d981b11e613cee101820903cd3cd61d983cd07923362799c3cf1d393cbe7978f351e653ce66e88de50576370279acf351be13cbe79782c90576372279bc1b306893cd615f8dbc9e673cbc6e54f31824600b42a982b49e5f37741618dba9e5b117c5874f2b88ce11644a94f2988ca116c57a4f2780ba0184109438186da0e0267bcf271e5200c467b4f2999023c9e019803718e5) (ReplayFast.packedGroup 6 0x426c87f802ca1a309b42f490d0a21f2cf44ad8463165144362f880f508a943ce0b490f2a217256c5948461160d43be8779109837e424c1a350e1841241441a345afa1c207422d6c5ad0a7616ba883c14702aa00b285ed0bd0201441601e80cea20712042615101a20206e4157423d809a08f2880c1eb22020ac236bc6ad0dad440631284f4a1ff06bc0a481e2a1fb048c15750fb82f6131287cc17109891bd63c486f483f309740fc50f1a1e243de24086ff09e943d61bd837909e543ce33182e8a1e3120427984c307de3d2a877c3ef037a13da876c01d02c143ae1f390e68ea71d4c0c547d58e1e085c2e480b11fa91eee3ea87ba8fe305a433187f0a1d306e410950e78dee1bec872c4f721c708247b0475d8eba0742870c75b0f2120c60d486af106207423a9c7530e55437e1248300a1bb010c06750db841213da86cc73d0f49435e393876ea1ab1c8c3ce4743807e3f8401640fd8e8603f2869cfe1010143462e08f60a19f11dc25550cd8b9638a2849c26d04d2170484950cb8e2a1b8a864c25b068d351613a8d44a18f145421e50c5843a01fc01681af0286078219bc1a9066d430e0d781b100590cde1aa8336a18305940c550bf836a079a85ec7430ebd42ee0d99014a173086c0a88ff903c142de0d7814903c942d637c86ff0dc542ce35b86e2a16319b438544458bbe1112857c6bb068a1886310870a8507177c14150ad843e404a855c05b010542a635f8346a14f13d437f84c2a14b1c1414a50a383520cde35783368f1714a43c550a1829a050c016509fa0960f9c07980ef09e64276244802c8fab1f5425a507f836a41fa84dc0cd02b6078a84cc7230ffd1cfe3bb873ea12f1b0427c509580860342849c1bf09ed20c636b875d8eba20c280bc1d1202e0402848c6450db9423e101820d033942360b78300a11715fc844c0590491421e2bf8248a10b06d427b50838b120eaa840c209022541fe1f384f6a0fb086c0a881e2a0f70f9c22941f38d5e33142ee825d100e1ddc3c681f3050507e635786d703f220a43bb8282a0f30f9c83bc1bf0d8213da302c705098917fe30286eb0bfd41d62b485aaa0e709746d750718146035a837c71f0f3507ce0f98336a0db3f8404250618bb6180a82bc5df0509408e2bf902e8e8f040c3a38602a02f1d0c3ac50058f9a1e827fec20d03453fee3d187609fd301bc05881049fc3015402b82129fbf1c9c3b047758eea20c23f8c1fd0fe13f5608086010e8f1d1c40747718ee209f27e8c5e508a93eee01e80cf1f6b006c0404faf8b92376a7d6c56720ad3e9611a8d8e9f3b086c8304f8f8bca182a7c6c12f0c4e0ad27b2c0431ec93de60218f8e9eef0db47c64f678782408a798c36d1fa93b562668f789a5700cc7f04cc58e1e3fa24cfc3111eed20f62b18f9c9077158c7d248399f763b5241bc2311e6120d62938cc4906710547fe482b884e3fea413c03520091ace3598fb4904b08b44cf481d86ca405a1c3c36d070d205e1b68fd0902716dc7ef480b880e34aa3f6c03b1f591fae3898fae8f7b08bc7b3428386ca0a0a131c22904c509861148260872f0dbc1cb439d86de0e72175c36305d508f6113823c8477089c11d428586ca0a121f1c37107c50a061b28280854f08ac153438386da0e0a3ccc03b070111f61b9847c87330dbc1cc439b86de0e6a23dc37308f5111629284448e731e6439c409b8f32026a3c9c7990f251e263cc87888eeb1e643ba47478f321d1a0fec7ed03f91d6e3f6875a8f2f1fb43de47458fda1d12007c797001d1cf63cb873c8e6f1e5c39b47278fd61c9a39dc7eb0e751f3e3f587ce9013202c404477990161de23b9c80b0ee51dae405876a8fab20743ea47df90561f7a3b8c82b0ee11d9641a87648fa720d43e9478d906a1e323c1c8350f05201640288128fd320143f447dd900a1f723f3c8170fcd1f0e40b87c28f6b205c3da47d9904e1f623e0c8270f811d8e41287628e3f209438f47c7904a1f1a37ac83d0de91fce41b86f48fe320ec37a47ef90721bd23b2c8330de914e63f885388ec71fbc29c47618fe614e20fec76303f91d7e3b081fc8e731d940fe472b8ebe07f204dc7390135003e395800e8e4f1c9c007471f8e3e003a835c43d07f90cd61b08334866f0d8419b44dd8a42137226dc52109b512d629184b4888f14942234f2d88ca3cb21f0c37107c10f961b883e487bf0dc41ef447f86e611fa828c22f20a13dae2938f6aa0631c04818502f845a40ba7ffc5291ffd40ee117903aa0d30c9c80c4fcf8b123f3a7e4c3791f913f2e1bc8fca9faf189c7eb4fc186f23f027c2c36d1f093e0e1188f829e8f0de47a34fab86de3eaa7d8c3751f613dee1ba8f7a9f7f149c7df44578a56115a134c22f04d109b6117826c84d708bc135438f86ea0e3a278c52709e10ffe1bc83fe87f30de41fc43f786f20fda7a1c2311e8511462958450889f14ac22744558a561152125c22d0495091e1168246849b08b4126426f845e09ba157c231055d0ace11882b2891f0dec2474245845a09121d5c3770755131e29484c6898b14a426244c38a52130a15bc231056d0ac611882b0856b08c415a4271845e09c21d6c37707590ea61bb83a8874b0ddc1d243a786ee0e9a1fdc37907f50ff61bc83fc897f14a425f44c18a521302825c5e51e8913e629384f889eb149c27a44f38a4e)) (q (ReplayFast.packedGroup 6 0x1c2437e860b172210dc2fc8b1a95e72f2437e87070a4e2e5c5798b8b093a2e7434f867d16712bce5e48b970126158401c840f07920e0c3cd8f5b07ca16cc5cd43db981a0f6c5794b5d8a5214ac2ba8573170a41145c64af3973a2f2437e8707172e1a7c33e8b0707aa0ef45a492051719104e293852b0772110457943db981a2f141ed841318c612645e486fd0e0e1a7c7cb84991fae136458383d5077a2d749028c269faf149c59c4f978a4e313c26c8b3898c72f1460683db082612645e48f970cfa313c26c8bc90a52149c2958b2d164a2bfc1c98595185648146314f978a52149c6348c5b09b2480c59644139792310c7cb84130cfa30ea7cbc6fd0e0e1a7a209cbc9187630d41e78b0687b72ebc3838c0d0dfa1a7c5e28bc917a20f6c33e8bc087b7104c1ed4c198a5214ac5ed904518552f7e01f81971633016404344138ac214d42ba8573082600e4294852b1f2e1e8440286330d962f7c8228c30882714a42958be1208a30ca1edc425007215841b680af0a52149c60c8c431f2e1e6c7ad8413094a0dec7eb8bf504561d8c1ed843516310f6e29583db165131b6294852723b5104e29485270a6e183420991db18b5306601c85611f2e1e844028c190949307e09182b4983315842948527024a123c306863318231b2c5e64afd8a522bf2606cc0d17050b5630e812305aa0ad2606c49b094602bc293843b183e31b46088c0d183213644198b1698db2f141b6882b0f363d6c5da85b308262ef260fc0af0876149c6208c6d18b2307c207903389b22c5a3f1c01520651f862948af88f2710bc7e5478580a615dc1cd47398c2a11f2309c60f23d63e0226dc7b52359003e30887510ace0db416287ed023218ec31c82150356184c15382a50a02136c1aa81650fc21f8c3c287930e72449c00790a2a40f14a429384cd16594816294852b23a91c9639287a0a407132457f483b84ee20ea900c5290a4e14ac1fc83f7004647fe2a6848ea35346a43d251fd89421b7a8fdc5270a5647e605685c107fd47de30e82b481c3006c06740df81be038438f51f5900a18ca8f9c5290a4e475a8f8c5290a4e14ac1d283a70a8a006c1ff51ef8e061bf436e4f97884a3e5a8f6c13d23d7413431d51e992c626d428089ba8507038c14151e78e061bf432b86dc9fe33fc409c51e58fb21e728f1c52b0a52450457c51e183be03528efc5290a562c8c598845f15f1318e2948c6323bb132451b4c6398c62d841e98c46a00f19e42949006a3b7049424751d9899a2ada5b5cb7316d6475e1bd8fd6a3ab016c1d351d38d8206fc1a346138c261abc153508380ca420a8e8c7190d4d1aa638a86a8a39f43542cc459b8792158434182510b3542060ff9080a2e745cc4ad51cd8abe457a8e5c57f2365465614382488827024c2099194a39315f41d451c78a9a09ba8e2c7190d3e470e382860aa38319f426851bf8c66171c2cb51bd8cfa165a8ddc26d2373151412451b78b820ff20fec4210bf2174a047c08f03f946b604985b3235946d6166876d039220543a78f809dbf16d413b8edea3670bb412551b18d6e1b7a11ec575047946be1e985f90b3146b620a83e2a3570bb415951a98ea204f28d3c4270705469605580ad068d447633a911ca347133c4fa51a186aa18ea23fc11d0c2a11fa8b2c18300f5200e00582a68f2b20144014095885e4592028c7af0f29003e113809500a2003a8cfc4d908fd3d3e7a7823aa33b005401180d2a337006c069516b807a45aa8ccc015004603428cbd00508f91db6307876c9fab171c7ea483b8b6a20ea8cac4d907c9464e03c87350b3146462b985988fef1fdc1f151598ede1cec8ac518f823604f28c6c54d04e1462e01a83851fa601e28c4c7a70f360e12395c7850e5506263aa8188a30f153432d51858b8202b413851838b6a1d8a8bed17d16254606008838ea2ff16dc1f1517d963a13344d7517182320b148b8917ba09a34aa8b8c55f058a45c28bcc39d0a6a11f28bbc47d22eb1f343d65173899a25528b8c61122bd45be7958af508ba25228b6c58900ca09328b5c08322d3006c0685167830e01ea1cbc573072d459626f8fc0a2c7016c1d55161813216dc1f2515f8cfa18e28aec12f0c4e0ada8adc041071d1d7e3bc875e8eff184408c915b054a1dfc3be874f10223fce7f9813ca2b70c34187813d209a18e28acc091017d455e1e58384a2ab19f45605153814209a28a8c04f0739453e25186a2a29b15f41d5514b8c2a047423e5149830a04f28a3c32b02ae067a8a2c0590489450e5828af508c625224ecc9d9155e0d54551514192aa118459146218c4a188289fc56d1ef51a1632f84c90d0944f610384f8888b038c222513b82e2067289cc04d006a01ec89bcfd3070144d60df86c109e944ce389864b0d4544c607280e7005944be03f807d005944b63578334a25719cc18151298cc605a4175512586ba097485145af83520d542d7483186aa20c22d7c5af21453f768928fdd14fd449e18881650cc20baa892cfdd167e173458d51238b1e28f2890d0071372269c26489b2a00f400c8038b32a23f2a0453484cf130133ee0e681cf19f541862c89060a23b05ec263511b835e0782766cd3910663b342138f08825304b40948212a233120425f51178366078288ac95b08ba2ca2889c1b3042544460d98346a18301c486050ff8a2e) (ReplayFast.packedGroup 6 0xe1a939c3b11c0949c6936926fa4de325c1d88c98a4df0efc1e58df29f6b004c7da526d994237e41da8e08a4d70c4418c89faa4d3296c2e38a50a4cf048c159526593f6281c188896aa4c73d640b052618a2a146406a525f8252123a70cc15705c137ee330868c818302f46fd84111be902f620684231c31000e060800301793f4e01a8fd29ff73fec7c2525d80b647227e9c0791fa6205a7a3c42f1e8d0a4614885f2a4b710642108d04a4b302840695257868e44440dd80d6a4ab016c1d451cfa39e0e0a09fc13f001602fa929c11909ad4946124924f803609b2926c0a904d91dfe165877e9fd3085c7f4506b8b7241aa7bbc5651eed428e2b190a28edb0b343b651b58ac646d20fec55d03f9430610c90c0a1df1b0487741f386a607ca918c12b2461492e08691048b3715d42cd509b8a2e426a7e1c3651f85098613b8260847b094c11e507f8a2241fa415c36d1055209e1b68826902708a44094fd181d63f42834c71720d149261dc83c51be5491e1e783b91c112e162b08b84a0e30114216907084c302442da8260a48b159c8ab524389be0ff2920c3eb01de114287dc67521f548fe2bc857b0e1546562bf9194a47b15ac8ad51438ad63dea792c50f1e490ba633082e89e4b12047784f23a47a2bfa782c95322853bd67828f2509b23c8a778c1b509e93b9e77a8ef109b23b9a91ec95708c22c9291dc3ff086548e603183a6a46f081c10081e292a7254c230846b164d254e4a9845f12b13cae2dc83fe9d9316041d44ec580be084a66dcf2b12a211845874cd799ae2564232895099af11ac2338b1a99a3359c1608dc2999b087407382129997332c6668ec90782336a666cccb19ae33341dc8cd09997332c7648ec519b5332e66b8cca9d8b3b241e98ec499b7336c76b4ec9878e3b2291ac3b3078a3812764c3cd076a3bb266dc3d307763b2266bccdb19ca0ecc66b4cdb878a0ebc66d523385a20792918c20b245f188415a47e78fce1f2a916c5e90ab148ae3808f60a4530284137519f8df61c0436e51978e261a7a874c221106a44bc29390e89f2f08740658fd898bf087c1b54bff8ca61a925fdc40708822c425f4c49118bd2bee62191fb17d1135e30882a488270b145d2439195e60814105858d09ae0e442098b7707b604cc24e81e30b1a0f6c62f81cb188e0ee44f1441395e60ef457d84d7092e2ef21c8c4d7092e2bcc20991af0e121bf42c6860b077a0e447cb8afb89621f82209c4d7093a317c8d78c3b092e313c26c8af3072246bc2098c3a8c2b046c8cf44d797822fec26b8b8309362ebc5c18af3173e0dbc57d8bdf174a2ef45ff84b10c2a04748cb52218f8e11f260ac4b122952ffe4138b4c97f72bcc26b8b8309362e7c7a082ed15f52dce2508bc495f71c1c2c686fd0d4e30545e08afb0d062c1a57dc7090dfa1634305852917fa2ffc5fd84b10bf22bea26bcbaf15e630545b98bc12442135a913c2d3056548868f9856100760e143d087dd0e732bcc5de84b109a5135e5798bc116e62e7c9108059175e30542b0803b070a1e743e087a10fba1e6c3e38bb9174a046439c8493242a2f1400a8417010a135c51280f90b2211d239ccbbd09621ce2912c11b02322fc2911c321033d4856294852718a7186c2474b73973e4884294852702fe2dcc30d848f002a2c625b9cbc102fe48845d78af3182a2e7c91192250962314c8f58b73188a106c90a8ae90a2e278a912caf3182a1f82911c13309f6129a910d2211782060c5a6522182660814107819d15e630544d3521f8c3a196a90ecb6903962f123e9c7d31031486e0bf91eb807a47aa90ccba505822eaa8f5c05923d5485e050828704d1485680181350ca62aaa909c023002a033a908c50113dd483e22d8a3295e714a42958af2a293046c8a4520d807a0434042520b891e12aa8d9c2ed056600748d9520980822c625acc7310e952d3e294852b16b241145a74afd8a5214ac57e5203814209b2209cc47082630aa8f5c10d010147668ec898ea083065c0869040a3b7028c1ff51af8a4e14ac2168fcaa3071fd42cb50d58ae63e7a7cbc52b18b2311461b8c270bf2110457b4c15877a0ecc60a47958f4e3eaa23fc2290aba460a1edcb83179a0f6c8fd8bc9174643545e2847f175e12645de8bc10f2a128c5e847958aba19f4307883b0f2a428a23fcbc11f2e2f4401c84290b6a09dc048855d07923ddc1c187210f361e9419887c70e7a0b5405f8ba50a0211fc8d0c49b177943568fd8ba30b6a09dc2ae849f175e00e42138bc107920e0c3cf880103fa2ee22e2c5c50b2d403686a900ca1471b2c3194fd7a1aa0e0a7cbc36d10763e2c4154c0d804605825cec12302c12e5e220878497270d348d04b85879a205a11dc575009a094c11d44798ac22e121edcbcd176a2ee420a83db08f202bc5e487090dfa17e4305849f086e2c6a5c7c19701012e161c18b5d87920f146234afd8aea15cc579cb9f208a2ec223cc3db17922e3c23c8af31716158401c840f07660e0c3cd8f5b172211048d68b9a95e72f2437e870715e612745ce8b970d3e19f42488afd09622e4a579c3bd172d11e65c783db17922e345798c0d17162e6c2958529208a2e149028b49009a094c01884911726089c049837116ba15742d984790fea46bc5c844798e3e11e43b14c63886e1472606cb9b171e2f24207837d015e))) (q (q (ReplayFast.packedGroup 6 0x1562405cd351a7a106440553938b9e4e467c5837e9b3b09446ce538f802a0074043537799fe37ba9b8d3771c5134a622d88f49017202c2108d289da3341413b8da899ff33fc9b84d3d9a7a102420d8ed09a7b34cc2018d3c99ff09e413a8cfea6e34dc4681538d8bf237b29c5c0a9067204ac0e05389802e007c04353879d760f1474d538580b63b22776c3b107920f0c7765383947e28dc26689729e5b0d444fa44599e5a116458d538188ca28f2593c3af078a3a9222ccf2d08b22c9a9bfc05926bd13ae05584eb03811e563ca879aa6fb33f41398d8aa41f00ec6b14cb7947a483c5164cb5997232dc1e183d119694d369a68a24a6df4dbc71b5379a6f2376a9bdc221033931c663881cf26d14d9e9b38ca28b07160c12342918b060a429bccda504ee34029bbcd0904ee36ba9bac15703414dce6ed8ca7049e36829b8c27704f2369a9b1d36318e54dbe6d882771a194d8e13b8c8e9a6f10842038d369653116c5944e87a6c6329a65cce8719720f4c748517f813245fa9b6cda904e634129b5c22520493f7e0298fdea6d334441298cfca6cf38ec1298d9ca6cb159c72153639b42094c7204d9f8dbe12743714d8f9b1e329464682511925363e6c78255049e367a6c7cd8f04a637629b0c5650ac239029afc58304914d76714840d1c254d6e01a8faca6b3183c31d5357992a37b41298d90a6ab055c0ce4f299e522ba29a9c8eb08ca241a8eed1dd147d4bbe38086fb25dd4d466e8934f993a093c6cb5349a692327265bce71196e0f34745534d92e6133c51f4b218b2a164c590534b9b6a094c6c553499c4e094c6cb4cbda692331c65e83c519814d269a483d3079a3a629a4ce9d078e3ac29a3cd67030237529a2cf4903454d0e01d8faca683159476d4e6f9a421024741478f9cf20f141dc8e6e8ef31e3c3bc8282a67f1c142c092d11cb93ca67948b04a67b163c78848df8882237a999c4c522410a06175933305014cee1f38450a5cb321c9729028a67308041068112a5ab02dc53d4ecd8b1e17f269cc12f09550cd659e8b2908be2c1a174c68f25a907c617481f1066920ce28686dc884b34e4766883308521094768533782ba07a299ac15d25b54cce3bc8786a6631ba4890532f807a0342747ce8b0cfa3a3a996ce871e2a19fc788502b829e40aa97dc2a925f60d12995c03d01054ca62308b28a64f0e84033520b8a16482a992cca107763822991ced31e26103477e5321824a129216acf8d05aa129a8b4c01122d14c7e1a789dea61f338c9878e86a1231c0437d9090888f1c043828446a63b269c22f89b0a637133c4715319967a26dc98bc4cd16614c562c083aca62718741594ef781d61142775c485098533667758ef707a60ee466c4ef799da0eec77b4eeb99c63bac1e08f10a6234c441e483d519794c4674e83cb198d4c3e0c08d7ca61b43ec8904e5d8b020e922f9c53b0be535ce7368d73058a397295ed2bd135d1ba696786e8a59b1874966530b921a23fc26488e48be714f42f953098caa467a983c5b907f54c1604f809d04254c0e02280cea603017c1d452ff8b7609b297ec0a904254bee10382fea59b4b3425552f986f64a1a97bc3cd18f54bd628584f0a57704d410a870d0c624aea979c5bb04d506260c4868ca5e3015c0be4ab38b92172c55942ad855a3cda969c50f25a54bbe32b86dea25308d489452ed8af216a2975c5e30bca1c143478171259e131463a801f07514ba62a3854d0be54aee0b2866125754b9e17f82fd02ee0922926c343249a0d12972c1bb04d94b8e24184c2a5c3121c1f384f0a5bf010c0b052dd81964b6e28b81e8a5b316ec90147f38e021bec36f47df8fbe1fca96bc5790b4948b62f6922ca5ab4b3c2ac52d3890e3bc2968c4c3097e05e41d452cf86f60ddc25f52cd84620dec313855890a3213c4288558914f22944538558913f227444f8558a5970b3471c52c9858a370a963c06306054b1654084c914f528162c7859514094b0e31384aa9aa7060c6a946e99e961312347c4831ffd1a2e34786e90d154b06527859513f14afe052826ca57b2ba42678b1c888f13e410384c682d3038c0b483930cc6111a73cce8b1cf20ecc73852bb83121a2295cc0b313a54ade011801d01ed4ad60bd8302a5671bec382869ea5630c8c35052ab9ad24aac72152af9c56358c1628dc0a55b016c22852ab858a371a3ddc3af1bf9111e3dd8446a5532c142678b3c9bf748d4713418b82ca0c440c58dfaa54f18c47615235a46a37da952c20706053cd60b282e8896b197c25a4ec79d8e3cd2951cc9d1bee0f3471352a19eb205f22b7c6590add4a7e32c83890add1d5622f8a7883171d540c5529d823611f294dc18b0eaa1a2294cc17b06013bbe6738f1d07823bba7bacf752251397e1518e5ea52f133c4cf5277a4ee2a023aec1ab0eba1b5a94ac4931efd4a4e030824aa52316b4947c32d0111491e71192471c694a367c68302a517015c263528992de04d44e3525ba4b637fc20d8d12a50f12140164aef8b92172c5775285a50a4a1c1e883c3192d4a1e6fb83cb19394a166508e23078e37e2941c1bf069103060608e1d1bfe102c71e528180ca0922860cca107a638d2410c6611042430211dc57504761d9e3b385989e6b33b479a8ccea4ff124c25f527d84da49ee009801b010d49e600880e0a4ef133453d52759f16) (ReplayFast.packedGroup 6 0x182a0c4c6f103de07dc37681888f8730bc1d78c1a8f7f03ac22a47af8a4a148c5898b2315f211942338b311fa22552283c51f276d14163828449098d13462f292d688e70f1c5b1446da6a6238a1efc57b0cda15621ccc28721e10e5e5e78bcb169617e42af839908e60f7c268846d0a0a15cc1cb87af0ff6165c33e8491182514162488c0889a311cc2fc8525083a2dea236c55f18ba460c61643df873211cc5e78bcb16960f7c23687bf0a0911ce1dc83cf185111b620e87e7189a0f3c2834399979e2f2c5a585f90a4a148c23983df0732141420e87e7189a0f3c33e846d0f8613421efc5231826303c1e7867d178613421ccc473179604fc5e787bf07a60f3c1cc8c4d080210ac61c847b1eaa0f7a3dfcbcb179e1efc626849f172a11ec3e388110eda300a3dfcbcf18ae1f5c3e3847b1775141662e83cf187911ce5e78bcb0bf2149423983cf27ee2f2c5e78b4b175a2f2c20e8bcf08e60f3c5df8c5688e72f3c5e58b4b182611cc20e8bb288e72f3c5e58b4b182611cc5ba8bb3179e2f2c5a58c13008a17e42af813f0d961efc61c842d071d11ce5e78bcb1696304c2fc85250f8a2d7c020805b0922317428287e50f8211ca3e2cbcf17962d2c60987db0f8a1fa42828bb3892231725a5c55f078a2d2a3edc52507a62eca283c7db0fae315c614850718991f6e3d387c7072e11ec61247c38f861f6a61ecc5d18a2315c5e1d3e908f52efe3eb87c708f62eec2488bc2976703ec2374507872e1eb43e6847a8733456c5af413f827e0e642b58507178d1efe2d983df1ea6173a283c3cf177d0e6609f853d179e40141cc8bcb0bf230f43df850717663f0428787bf27f1141e2838bc28f7f149420383df08da1ece3e087b28a0f17e42928521083a1b2c23687bf0f8a3d6c3f483df0a0e070c9fcd071176530f62fc8525080210c4216846d0f7e1f147ad87e907be141461e53f788da1f143ee8c56a7e71c643054b6781463e622adc05b010d0e662928bcb16ce17e4210846d0f7e1f147ad87e90ab62ecc574842b0731460e2b983970cfa1e9c8c153e380824e8a8e0c44b2601401609f856b178d3e4e13c8f9298af148c8e0413f827e2eb25d4c41d18392e0605180d296f711b43e287e90a092d2e20c93f30a4a10642fc846c8ab7149429093e2827f2f3c9f5813f16f62e045a5879d0f821e6c7ad853d0ab6149401a8c57179610641ef846f01f62d9c5dd809517652dee2ad8b4b006a205c62b8fe716f52e063d087e9179610641ccc505178504fe5e793eb179610642ad85250a462e04025805b06fe1e6c3d087a70f8e1fa41cc847b0a0a30946168495027d2e065e584190ab62e043cd837e97031f1c23d8bcb083240142ad813f007e02040bf837f0f421fa43ee852309a6141462e8495189904fe5e584191eb60f7c29e8bb317762e047c2803b0f4a1e843a8873d0fd214145e1809516ce2ea40e48279059a04fa9fac27f053d2dee20b841b08062dea802c0f90ab64fd420c8bca98af0e14802847a96f714f46358b7b187e025462b53f58a4a11bc9f9d3cd06fd4fc61e283c318c14fbe60d83cf182511ee30785210a4611ea8cac05923291f9e29085230c1e14143f3847a8a0b148428253eba7d62eb29f6c0a30059042e04f93051f0e042c99553eb87862efa282c6cb0a09319620c8c64a7d31f1c3eb53e78fba1eb29f2c09d01463d821efc5250a4216cc1ef43978a4a148c1cb53e381260f82239c47301f202129f0c12500594f7e2be916300b616ac04393dd8cd23ffa80fc07d203d174636685630ba105060718140a7b7118c55a53d9a2de2ba28dbc66b0e15208626788208b1302b48db406580ca1622793c5a30b421562126cf2704994ae605a92b88b1316241d4491780ea01cc48b53d794de293c3188a6ca7ab19c426253d38a8a14f42d553d18c420ac2311c9c700de258230fc6230c3e1c2a9e7c66d0e16188c26349a18afe092a4a3c9a1128e01bc511447588ea4f363e1879ea797186430b870aa793085c1ae80b103a14b8635c92e0a78f05240ad9048a0af038c82b53c58bbe08d440e53c38cce19942ac53c18e360ca462f468d8cbe133434653bf8cd21a7a25ac167099a12d29dec7130db94eee01283fca77319a4262415982b203340f44e5d874a39749dbc5850e1542867fc81e2828705340a19049042606c48504a198b1e28629dac22d05294296808829498a742941814285895a314c25341418bbe11140a08284a7670de41ba8432a7634e9422753af82a207929d6c08500aa016c22a53ab8b224ea672093a79b6a09d46f653a58756017c7b053a380b602123aec21706ba02c43ae53a18b7a0fda94bc595252d4e7e1938c5ea73b192c9cdc5190dc94e6638086f70c154a360bd90fb1efe43c494651978cae1b923cbc64b232d1dee2d185a101b10e46141844502831e5c3bd413b87222f22002c141000a04ea971c57d0b5134d61bb8d34a5a72cdc59f850113e54a667a490e8a2af00cc8ab476d8ac61db28dac03723690a462dd8290a51719b49714f3586223cd2922c03524894a0635c92d2855b1aec156468f8cda1a3a87ac675253143c62c49280a18b43d4878509f80fa431273cd0f5213d39d602d928a8f1f39e43c783c31ce94e5e8ee8a24a72b16442ca8b04a4ef38d41288d9a9a3310842038d189a7b49dc4c04d358b02)) (q (ReplayFast.packedGroup 6 0x156223dc4070832302a0fdc5470a960e7c3f3413f837200b207ec32b0341017e07e813f0a4a148c02f8b2311ea23dc57a81fb09f211ec246915b0a16120433883978d720e5c2ac83ed09e1123624683b707a22d5a246cc2907762d7a23dc52500be07ec2918b23223203f21cbc48d072d07ee292805f15ea23d42918b2303f611ec5a283978cda4b420fdc0fd072e04fc338857d18c207ec1e88b6322b601042859103040e43125a2c52500be2bd447b88f50a462c8c07e813f07521ae42ac9255002211ec3e6838f10430fb497a447b890203f202fc0fd08f6120402f47e7a45a113c22a83f1041a1f169ea855889f313e460983af185113e61db83c31811121e2f292ec80bf03f42918af909f20f9c3e2805f03f615f48b187cc80bf148c57c80fd09f20f9c3e28397027e121c630857d00bd1f162918bb2890f03f427c83e70a462be423d83d1090e12445d6448781fa13e41f3852315f223f423d8397027e1f1402fc3ab00be121a3e2c37b0bda15f41d18f6116c603bc020909c89f3148c57c88fd08f60dec1cb813f0f5e2c4c3f3846508ce15142a385ed0afa2cc43e2895488f703f41cb813f0a4611ec47f88fd15f213e41f383f10f5e2c4c224846508ce2cc44aa87e70a8e15f43e2c7c518c207ec8908f7b22b63f6a3f3c13f0756458c008838f0f9b1f3460983c716bd1f361e883c316a513e6291847b15f203f409f87cd09f20824243c4871ec11f3607e8b7b0a4611ec57c87011ec203ac4aa84670fcd1f2e103820d245613e223dc0fd07c211ec38284d18e02112489e84c288f70f841cf837701fa04fc268820d1ec20f9c23d84e30d72005c1c784a488f703f4268820d1ec20fcc1f3817507c20e841bb8397027e2f3c3e58c5518c211ec3e687a1168a0e3c8ad801716c60f444104b45872e2f3c0fd8c1b11c6159c1c2802f00591f2e1f084d1097a0e7c3e5482187ce2ba40b889a717963dec8ad8f252672278c4a480b316ea2d940c18b448f97147c385871b027e1c742d247b5982e2db2268c3e1073e0ddc07e813f09861bfc33681891ec20fc41f38559002e0e3c47181fb07c20e7c09f84c30cd216aa0c4c209089613e207ec397027e1494290852301fa2cb4592818907c20e7c57f882109a21f2c26180eb0df219a44ab846b0f69208629080fd0a462cb42928b2507c20e7c1cb813f0e0a1bec2f287590b521a7a3e5c52101fa148c5968525164a0f8457f839f031224044818397027e3d8426884c30df219b4334855907d22c5c23287b597862cda268c521120624042918b2d0a4a2c941cf80d915fe147c0b884bd1fca26d43858b39099e1c542d28c6087c3130425f820d0e0a11520c4cbcf027e03f42908b3b0a462cb47bf8ad10a4a2c941cb8aff07c22ce43188abb031212a425584d122b601042158bbb0eb23d8407593a28eb3148459c8aff0a4a2c942918b2d0e0a17947ff92d7136a133c63044d1979e04fc07e852116760e5c2918b2d1efe2b4457f83e1167218c455d8189095612a42928b2509a22c5c28e8f7b08ce255c10e8fd889a303f425584a9085613420c4c5210266055c4da83110311134629083e116722bfc07e8523165a3dfc5688525164a0e5c37684a90862134426187051ec2080c075819d12ae26d4188882089a30f842908aff0a4a2c942918b2d027e08340b893391ec213443ac43e18a42148c59680fd027e19a426183e1026612a425587b508561f2a3dac52115fe2c5c7bd915b08ce4ce44ab43e181fa14842918b2d0cd2130c57f89010a4a2c94481813f07c20f443da87cb179612a45a3842b22b52f2e7d8804707d63d2a3e5c5210a462cb42928b2501fa19a425f839f0986083409f8f610df617942d493be8f6b148457f83c307a203f42918b2d0cd23ffc261817909562f2c5a943e18a4203f42918b2d0cd23ffc261817915fe24042928b25120604fc5e78c4d172a11ec3e587b507c2304c1e38b5f179700fc04343e18a4a14847d8838b08023d2c04683eb07c230e25e3d3bb0ab12f0e2d5860a8313133c0c44759872e31840fd83d1076e0e2c5b190ab185d07ee1cb8c610786306a07ec37b027e1494290851f03ea07bc0fd8523165a2c944808aff17860e841cf84b7178e082410180eb01de112c4ab846708d62c5c59b8bcb181e300c2ac86b3213610dc2198b3b13e202bc021803d09f629f489d93c9136a1d6403880fc981f1484480852325f22cb25e5c5211202148c596837b07164a1a5e3cbcb0a42148c5968bc3096e1494592839f15fe24041bd8397027e147c7b08c0f162e119459b8c030ab216f47fa8bc6982f0f0c6324b6d982630741e8842116a600f45b64c0f8a4a14845928bcb1ec2148c5968bc3073e24041bd813f07d2120c2ac4c038a42148c2418b2c979714842918b2d12021494592837b027e2f2a5e1c52115fe24042928b250a462cb41bd813f178611545e5c48324592f0e29089010a4a2c942918b2d027e083407593d5098a255c382866d08ce113c2ac83e9162d2efe1f485589777113c2288705041a131a5d9c44f1dee17944aa846b16612eb622784510e02436a5bdc4f109e61c048714b4b837e425a243c52311fa14945918521165a23fc38085e5245a2cc4243846509e21f9e2858b12888f111c22746b98d721af42ac47e58bca3d823edcc17083231aa3e2c7191e4e) (ReplayFast.packedGroup 6 0x1f6c26f84c31ffe3d2c7928659094207d20fdc18908f607dc0f784b721cd06260fb86f908924b3c0f781890df607ec22383e108da15641f88f6101d6112e66b8b62888f07dc22381ee889311240c481f70a461b5447e88ff03de439c1f8855915ca0f8459844498a4611ec57c44478a1643aa1f0c71d03ed07be29081f703de0f8457f847b1202148c59686790df2017c22389b521f23ffc1cf849705d24f4c5a244478a420c6451d43e18a422bfc0fb852107c21c5c59d43e187c207dc290871d166e172453e43e183de0f8440f880903ee1bcc29086ed0e3a3b3459b43e180be18ac37886ed0d120f3c34341ef83ee07bc0c486fb0a42240c4808b390e322cdc57f847b08ca11ac58b895701d62d1c5df8f6083df14842918b2c8313062402f861b0aaa154c0fb86fb0df214842918b2d15fe07bc2618f7f1ffe081c100820d15a226d47b083eb1e96191c322864121362aec59d8b3913e20c5c26792ba83df062429081f70df62bfc29f854d162e119c2328957166e03ac7b083fd00260e3c3048b448313017c30d81f70df61bdc0c483e703de13d4778820700be1914323852325162cd458989ef156e140c1ad8c0483df07dc37b86fb00be186c0c483e707e615542a984fb0db6128424e850f0c8e19040f7868f25163d2c0fa89eb135e2ac495e8135172907d65c487b513c6269c09a8aaa83df1bbc0fa81ef0a462cd458989ef156e2ccc1ad900f105e1d6c96a81d08313113c0c48f6083ef017c22581f7088e186c30b83e108921f2c261444980be186c29f85210a3e2bfc24e864127962d142c6875887c3017c223861b0896147c9e5844907c1111e22681f7088e11ec24684b789f2142c574448d80be111c2b48f8f08f6150c29e853b089a07dc225851f09be139427183e707c213440c4848d15d22c1425e84a10a1e196423482131712278c5558949044204d44d344478896113422381f700be147c25b80170902127428583e108da238c7c793df0f99111e1bd837906ee111a25bd22d03f61f9c35c855907e23d8425b870a889b07dc225805f0a42147c4818901092612741f0839f15fe2d1423d922d0ab2113433493d2889b130c1068f610b7a1c2a0fbc44b00be148428f844d120624040fb8505073e112457f93cb08f615642de83e9162e119459b8f8f1efa4f4a23dc05f0ada11ea282c44b00be141430d83e08a0b112c22685210a0a07dc4808903245a115410680eb12ae2bfc2338b1707d21f12282c05f0a4215b42b487c315fd07de290844d1202240c225805f0f5e07dc5dd844f0c3648b20fbc44d0f5e1414290844b00be18ac378851f03de07dc3768aff0a0e191c320861b0c2e1a3c55d8b39136a133c18b929b07a61d643854507889a1ebc2908901120648b428347af80be14842b684f908662c5a283c44d0a42112c57f839f0a0a2404481805f0a3e3d84075870b12ae19a42358b3716a615649e98f8e8a0b1484226844b00be1bfc3808f6115fe0834075895708ce2c5c219849709851136225844d09022dea23dc5691689113622583e708f6082422690f716ad11ee1f383f10896017c5a3847b0dfe1c0430c848d002e150c475838f16bd12361bc805f0ab215b42b48b5f091911ee28f805f089614145a383f106f2141c2ac856d08f5141e1f380170a860e3c23d45058c3613d41038505279511ee1f3844b00be120427a82070a0a11ec2b487db091b2d14574447b88961f6c246444b80be14842918b2d11fe23f436a847b166a191435a8655245a43941f885590896141c22a444b8a4623fc47e805f08f62cd432a86450a422cb436a86b5245a43941f3844b0f5d11ee36a85230a422cb402f847b07ce2dec24b843288f7148c36a8521165a017c589895516f6125c23d49558a461b5454c895516622c4c57288fd11fe1484596805f0a3e0fc422487db0ada4f2c2ac49558a462cc4589846912aa03ac2e38521165a017c22a87010fb631ac24b85031de227ba572c5210a462cb457283e71626119457c4ae58a42148c596805f16f62eb424b857d168a2be254cc6d50a4623f42908b2d00be2a644f781b516f205745d081e315ca017c2f28b530daa148c5898f7b0fb52e862908523165a080c10e904b12aa2c4c2338af896f323fc47e85e516a64a040da8b790d8a196c2d08f8e97330c8c62f4b798d7215641f884f695cb426c73c4a998daa2e640e1852314f62a64589829d0a0602dc06a8b789533148c53d8ae50a422cb483d904b153203bc12e826917412e66291805f0a422cb436a913520f2125c3ed8b128dab148c2908b2d0a1a143c59a89ef0daa0d7453d46d580be148c2908b2d0a1a143c4f7850b16262cd424e84fb0c561bbc0fa81ef0dda1b54417875b03a2108420d8c1c9713017c5cc8419093a2e225bac1bf0d820d125b6c32d20312d962be916296a715a4305447396a611cc60d4b6395d225242348b04896f1bfc25b818896af03ac106851f0e162d8c1bb839f0896017c5ab86b90ad213e43058cd715d12d8e26384e9089d2d5e47588e308ce21225a9c3c507a62d4a3edcb570fb52d7e28f8b570e16138c3ed4b57882e2ea25a3c5ed073e11523e1c7c3078a0ee46044b45a7e24fba246c455073e3d841f383790a3e23ac24644f980be15b423dc47b187e100c60e44d18e0a13441f0448d8d721c2c7b0866d07e2)))) (q (q (q (ReplayFast.packedGroup 6 0x375444085410a920ddc1bc82551c2e382471a85a91c46040446f4027916a154c015837906f6385c7168027118a0acc6e182a303a213647198de91b860b0c66884a11c71009e65088b5004e3ee442c83131101009e6ea88810a82152401390470646366c2d582531c691f2e6678cdf081a33ba3a3c6ff0dee1a8a2abc6ff0dbd07e61a981f882030ddc1bc8c50804f0a5c2ab8101004e21d206ec71101ba118c2ed85910e8d009e3ab80270032145c069475786ea0de421b880b11dd1bb617a824a8a9f17246f742178b92329a080c5570a9e212c08081c3004e0064067837506f2085c05986ec842f315c44b80dd1156085c1ba83790532228c23185db12021bb621b889482030a6408041d186f20dec4668b4b11c1040642580b10386009c00c80cf042e13ec62b837906f61bb447c891301ba1f2c08087410eae4f240e881ab11ae2d2c48247cb86ea0de422e843711e11bb642580b1042e13ec62b86ed0f9623ec46e80dd08c606a41a890168f9702c410b870f0b9220c466b88d08ddb0dec1bc8b4b03860dd41bc8c628a9f212c14c87cb0386009c00c80cf0aa615042a78549113e24244438837065a41a4376890d117a16441ab8dec906f40d441b806f10c920de0588c728f97070c0138019019e1c5c42585530a82153c2a4836b044640d444f8865110e02c40378c728f8b07fc1b5455790960dd41bd88710f8a155c32584a48aaf009c00c855702a234da2abc02700321f2c3e282991a66087c01080270a9e006479d81e91e7e079c99b9013106e0cbc1378c5305ea224c2ab802700320ddc9984893a06a1bb41ba837726de3b1c44947c585321f1462b88f3065a0c8c81a903706ea15241bb837b094a3f144734d378f9607a2635ce8726ce1b449ab48f38aa615041ba837b094e31ac25247c5804e006414c8c5f0e361f143e5d3b301a51f160f4933702a200640158021004e0dd41bc843b084a1f14479889511e21f2c7d74d33843e4092473cf0519964d244404871804e00640678c5706ea0de421d842511ce21c414c88f108c622540588d0899af037423185db0fa931ae0ae865a98cb0ddc1bd8c6182e2130262ec669259d315e2f8837706f203d422b4c55840e08040f246e79bd61b9c71e4c518bca113a626c0f51ec530fe1a383410dee48cc62f4c3d843e079261cc21b222530be6178d6d0586355a617c2c1059a3722616caab099e263a614c5850cea458a612c32105f5307650f81f11455306e03f9298982f02ac1ff4c138b0a19a48b14c0f8bca4e122efc4530bbd302e6058dff08063872605c419080e37d2604c53d230d30162068e7a980705d45a24bcf8cd23baa5e5c7050df61a9a1fac0ef07e919269b08dff0aba37f231fc63f0c9215625e1ce350cfe38e23edc71b0fb52efe10d8143033d2eee24284aa976705d42614ba98cd219d41974ba18e2e46c25ccc26d04d22e562df83449713106c01c838296f735a45bcc2c11b8d2db622e8a3296c700ec1c14b5f8ac215d48e748039bb219f46ee42638666200c13143f587ea3d825abcd11039635a25a9c5e526292d1633484c29677146c21e4b33872e4efa592c16f252524de82f8004922b24dc592892900ea2452592c07300e225aa49bc9ff126e01bc4be4af18cea4ad2572c3cd201a2e12568d1591dbd1f2602687c88bbf177c82247c9849e459a3d6d2b9126d1ea613f82608c6716f427183fc8b8b168c9e14539815a1704136439d89c64e82006c4b10ae60dbc33e860f0f920034004839d0f5a1e9c3d488050fea14e42e286328f93183c2b98563096219f423e87c90f8e1c8c40891be8e5705943958f3483a306a41aa81d095331c6c5b649f18a8e14fc2d549558a5242c2481c621056d24063878fd491ef12b492184aa837306e424484f290bb0a34124485b843a07920f6c03f27c1041614391b90f7903fe07f81ed020920be35b8fec901f091c1228545249d1e263c4880e83e30d3c0f848098e362e6239fc269014a4bf2081c23501b6177440e873f02051e1e3b587868fcf1c0438486fb247e3f123edc3230cd61a9a3e6c70d046a4a5a3e5c7cb15820c6450a47cb86260c5c51847c590ba216c01647c3883e107469947b58e0a4dfc18047af9d3a3a641dc8e968f034a84109448d883212323adc56126c91d6620d84271c511bce7e68421083234b2378c6f11a6e3bf420a8d3e8de33c4c6a584091e0d1bbe2a2853d0b4d1bb62a485410b4d1b562a585430b4d1a2611793b48bbf3dfc7654507a1f643c487a45058cd60bfa27cc56b0afa16aa268d0c303c112f67688dfe896f15d42cc448d86fa20e420d84171a9d11ee0b7870b211a0c0c18f833d246105a62ef816888e716d42eb446d844e3f7a226c5290a5607da224cc6d0949111e22083b709622bc2167c42d008a03420f8c30b05461abc31881f10f020b3a1f9c71d0c1507c63c1878d03e10fc606d90bc87c319a425f43978c9e19042ac41fb8bde1c2a0fbc57d074907be30d8ffe827f06f409f4189807a4fb202fc52503122bd49f581890a4a2bd40f788f711ea148c5918521164a017c240849d03ee336c8ad8f7b2672420485341f789020e2c1cb90c50ce2081c88141f5890213ca0f7c05f0ad215b429d81890a4a2bd43e1925508e506260c4847b00be15b42a181f70df2112496781ef0dee07ec1f983e715d2) (ReplayFast.packedGroup 6 0x7e40d80210d1a1c54140814f045a08bc00f883f108209741a58843117a211411a8d8a803f221414080210d1a1c542898d331036053c116822f0eca059c11a82e7029e08d4118822d114a226c29081ad003e4e7c44682a31b19007e0a780db06ca007c00b80810e56213a0b3c14f01b60c141b28231045a059c452889b111e14840d68af111e222643f7884e82cf0d2c0b3939f11e222c20b3c34b029e097400f822f002e02040b388bd10aa01bc6474167829e036c1828365046208b419788b91582214c5788521035a086403788b7099a059c3a947658502206c00f801715320bec40480810eca223c1a588b08ecb053c118822d046a1d94446884f054601bc6564765829e09741a5876510a5206e118822f0042321c469472b84321cac19987648fdf13340b3821900de1d4a17ec25d05f91d960a7822d045e08d40378caa8deb145485a428185022272346d3f5029d0a061408231045e0084643814f04ba234a140c89d046208bc0108c8711a60a0411783511b4d0a063468231045e0084643814f053a21dc2ee88e510d641a417d936b063a213443c830510ce21b411a81650cc20a02346c22f004a005c0678cff05fb08bc6db402984364eba010c14f046200a4116822f002e21cc14e887f05fa008443e88a9046a1c3c37a8101068621a435586f70d1a2144446817f06b604d40b08d6e8deb21fc439802111521c3c0a782fd10fa08d414e8231045a2244357868d115e22341518e488d1b053c43e82350bba0d9411682fb11921b54452884f0b2219848938bdd0de9008617e887f029e08b401085c91bde21d411a8da08043008417e814f045a08bc44588db046a0b9e12e8d8a80430bf443f814f045a008444582351b22053c17e8873053a21fc010888b046a08c4117810110f608b41ab937d1182043417d88ef0daa3a1c13a934a804308c411783430d56040401082e3029e1774116870f0b920b9c4738da085cf053c1b28231045a301c7258e61046a0b9c44188670eca140441486d685fb21fc118822f05fa040447f886d1196223c291c35d0a9d0bf643f82fd1196223c461854e85fb053c43f85dd06ca08c41168af111e221bc43e88a9109e224444c870f0d5e148c17e88a50cbe1fbc40d859106321a3217ec231045a0bf2437c14f045e21bc46d825d1b4e21bc46d8231115e0d4418e82d902ba21ea437c87f046217246f788af11660d4c18e82d902ba21ba43fc873053a053c11788891222228447d8235118e23fc43f88d491ff08c4116822f06860d0437f92a491f708c4116822f11f62354080887706ba364247dc14f045a08bc12e83531c8d23e6100836a91eb087c85f48f3846a323217ec32305f923c6118822d1849230e4658353118523be1168c8c91cf053c43a835d046a21b2472c22f1b4d21460a785550a861544116854b115221441118a9911920dac452865b111a0c84318888f046a368a43fc35311bd21d6118822f10fa0d741a9887f0202219a439c90f10ea2274118822f06ba0d4c469810110e521d644e8025045e005c43a814f046208bc08088d311bf09746d348d9a4ee375246bc24f1b352326118883091670d541ae889085f708c419482fa90d721ac459889106ae21ba459c34b069a21a2435c88d11660d4443548af915e22344598353118122be457834f06b22242457c8a90696236a424c22f04e636ba0a7c885115e0a640a746898e2a182a17dc65305b5053e457854b11be241c4248689029e0bec36a8fc5065222ec11888a79bca37041618e2a85f7007c116801726920204193832d06420bec2c88e2685f7155411885430aa2152c46488a7158223641a58e5e829f1554118801f0a8600942a8822d0a9608bc00b8f3926a202041118a9905f640942d38dd111ae229c5609371029e033a46bc30f0b22223c46588c306a63ac2424c849115e235c23188f491c337046e882bd1ac5237e14b88ae8d1308c4117834106860824380868891bb4da463948d781ea17c4344414f8462053c16c48d18b223762466c1351ab500860df8020918b17ac14a48bd863a317a3e2c6ff0df21f141a2477f8076159c3bf48b5868a0d043e9c5bf240512d634687d3096922b64c885c9132522ae0ef88a38146425244fcb0913c6140457f4871a1061d5e614908c88db00ec23645498cce162a2a0c03b023611b67f8838486ef0104042437580321aec35f8f26869315dc23640279a4a3abc0e58d74804308c411786c1069100662a080270a9223942d48021003221c404283750ead009e1bb802100320a740428026912f19ac180462f84464092316c62f0c5a3fea44ac21f036630fa449c5190e2a42ca443d363194d22061898319158121d6067937690e30ddc01348658e3a317a42cc6f706d5133e183912886ef0ddc26788ff10ca132c4724377899e2a64985437586ea0ddc0868cca899f133c472484b84360784423c207033d20de8f28380899f317441b84cf121920de63288649063055c19382d8820701bc08147b18cd61a8a14dc29b0109154e105870a86f73adc75584d91d710bf633582fc86f30ebc2208b890f6246b2080c1b3068100ae2d9840d0ba5009e1ba837724da009c08088c5206e32841bc85410a9216a42d58ca1110200ac195885900de211c14d88ad046a366a1bcce35110207461298d9a82033284013831d0057)) (q (ReplayFast.packedGroup 6 0x4e49028bb10826125c5de84b10fc2110e1db8bb882732e7c209820f0a5208142938b4d009a2f042218baf0946125c5c1819d177a046c01981832242192c34d91e9179213740e183d500f62d6409c444397822d345cf8413072a10041078529040a00d41e583810f361e9c2218bc90d3611348908bb1033a243c8d0444387960e542008afd08862b9480391388fbf0e5427d85290a4e14ac0cb93d30fbe0a12488c03b126d243e2588faa8f2b2e7c5e68bb1175e2da45de8bc1105612c43ca490d8a4e227a480c19701112396293852911ca475c5de48fd89622be23e7c52b176a2f043d1c441076e2bd23b0c3b7155515de5a08529166a1324584441388261bf438184fb0dba23b4294852717a22e7c5e68b830ac623f411386cb120e15dc5da87cf06e21d843d1844d176224345d78499177a24045e084b1165d24361ca840106fe0ec45e0457797a22f3436588fd0ac60e5420091fb174618541b78577204e2eaa209c8ed072a10045e88b9f179a158c11386cb120e24242098bb523f62e8c8f88bb106de15dc3b08f9f0f4609dc7c28b69085a2eba209cbd11212089c5e687cf08252426307861111d723ac5de47cf8aee18562268bb088270dc44838bd10ac61d843b187cf1022185441e84131779241e2d985b5176a47ec5d149058a52149c5f691d7186d23fe294852717e6475c62c48fd8c1a183c6368bbc91db2f445e484fb0e121c0c37e8bb90dba182c5e686cb0bf22cfa475d1f3174923a62c78593139d239e7c2803b23511f7e011923a89bb2f24221813a8967060c0c28b508887094c5a6440597da2fbc2208bea874f12c422084b308861f7c26e4395874e10141ca88fd15610e9e2028395156213ec10588fb11d50e562938529072a475c47343958dfa1c0c27d83950dba23fc4754395880a149c58b88ed11d214ac58785291626241424d9201242a125c08a801d0a5214ac5e68baf17062ed401d838707ba1e6c38f8395074e2ec2482c52711cf101458b8a7311ce2da448091fb179a09dc5d14901976a13645de48ff880a2f0447288ff02a226ba47fc5291626132c57448fd89f6479a47dc15d187923e6086803d23360212478c01b010923be27d91ee91d710142938b1f162e14044f54413a3e6104a473c5270a563f2c5da8bbd080a149c81948e59706104e2098bd08893112425648e3809a013c57948c391862b0a46dc0112335134e02784d2880b236c202841d082230d2202cc41080a312246dc5270a563f2c46d8b7d083e312246dc41d08522dc2321c6430d451f1618e87c525f60bfc37b88f88a0b1c6c47c85048ca300f486946438ca2190c2ac48d5a1e243ea3ebc51522f9134e25881830236134c3eb87a70f8e45e2469c6110ac61b342da863b10223d5c3be8262919f03bc07988548e4b159c21186cb0e4a0e1a465d1d3056d19b63368175098123262b4869b243d231e0df86c123a60d1429c81eb1695230e4ed85011575230624083aa917f19a435148bd843641f40a8884691731204260477984ba1de489248b7908a0672459c0631d891d76280875c91631d0c0f148af843a032c28b887703c522a615a8f2e914b08cc816857f027522866f882c51b79226e079802c9133145437248918436081c0f080c301922112014c50f036a00a2447d0f108a60192446c463125d19b625f90fb0cda0aca000c001001204f2445c54b0a8616aa444ccef1dc20f1c78948858a9615fc2be806700591b5e38785c70dad167e06281128b3b167c296859c910700cc8b2487f8b024eda00cc019183521f600c8bbe8c7f006431f45c58032171243dc019166507b600c81ec872f00641cb41898032062235cc0190d710f7e00c83de827f006409f44d18032134243cc019278d21de00c90c28ef700643bd487580324f0a0a1c019028521ce00c8f2690df00649a2486d803248b2435c01921d121a600c912e90cf006489848558032441a429c01921fd214600c900a8e8700643a1484f8032427a426c01918e9212600c8fe481b3006406c4173803205ca422c0191e91210e00c8f4a805b0064016455980321562420d1d9158120fe00c8f7d0b7e0e5a419c2cb100a1d347f9482986da2e2401c906e9037238c48584c911f91fbe14e85a88ea733f43a98da08ecb33f43a9c2771b151cae9a58c8e8dab043421e4025804a10da346cd111b6a09dc72042fd8a7e0bf21bcc56506f1154635a88328a43336c9ec451382da407a167c0a3059d144628592e087eb17a41fa445980be2eda1ecc01904fe053c824400f8a42003a1c8d20b09590bf62a392cc85f711647944281a49248d2012c43d0a220ffa010c5650b9d007e0a7822f003e206c46f889c803f006400f828105fa032c44e802107b208c41178c87029e15542a180250aa208b42a5829d0e2e234c7cc851304ba0d2c5e388bb25de0bec17386d5196e0e449a5868d11dd0bf644e822f19fe00841188c87029e0bf4469468d80421c5c44e8281046208bc643814f11aa22241a58235117e22f446343d987b208c41178021190e224434683331b811a361178dae87b3053c1179073003e0a0434680cb07b11a363468231045e008464390cd119d1a36118822f0042321c346872b029e08bc83988d48e570a7400f468d803e0a7445043d9845e21246a28d16872334a447542e781d63d820b3c3d90721) (ReplayFast.packedGroup 6 0x169a452c2992035110e19484428b3700845e28bbd092a2e0a221c67908861a6c3ee813917a224244528b8326b6166c5d748a58272083c1028133030606744c744438fba1bf4383869f0886060c0108bc509262f2409c849d175e2ef4221856120b920f62189142904f10c47bd47dd87aa0efc1e88bc9089a308a3a6c02109222f12162c56705891cce09c87c90e661cdc3a687a522920e142b28b9a8f6f320c1814211a3e62f8a09dc021093a2f1209ccbcd04222f0409c8bc900422f1424e8baf07921584221803b070a2ee43cf88011756241c2fc84190b9e0d642e94139978204e41088021178a1edc24e852b0276497441e8bbd17622f345d783b1121e159401d9188827304e409d87b724320a6c5cf47b78886084209dcb4d17821edc5e483d5042204ec12988e300422f14250849d1706220c39b87a5104e2eba3dbc21102721edc15c8021178a083c29482050a4e14ac34d8ba511921454250849d179a2f040ce8baf22fa10342138bb51f962da2108cbd104222eaa14dc05923950846452860f02721edc15c8021178a0b345d28b83024623945d7856704222f241ed8b6903be4b7c5e081970cfa2d349228bcd0f421b348fa421191ca2ebc1668b830f6e2e9409c8bc10fba1e6c3d3829b173e15fc17691cb205e004410847dd8ace1edc5d28139057200845e2852b248a2d3401f925d032e2e745d881df07622da401c838485370b345e088a511ca2ebc5c1852b0536084492e8bb10762243a14dc011007e0a6c5d89271121d084645288e5175e0b345c187b7174a20f415c8021178a2f040708b9d03be145c5b48b4d042208145dc811301f6106c4a840e1969a49143d087dd0f4a1cdc3cd87a7079600d4107817f1f3a1ce4026890f096601dc5d88b6901f2038414d48ed8d9a3dda472c2cd0b362e0a452cbbd107b00845e284770926125447247dfa3e62fd23e7c02304dd04e609c8ba68f6f2eac16182c108862f420f1c3bd03c5185600890ec8967013425980768b37008424f8bc48aef2ef42588af2888700845e284a1170504e6182844302722f441648baa872b243c9f3900882732dcc010c39502722ebc47681390042083c37e8529040a1c1c25186a7033e44845e0439582722f242b0839508022f041e4857706fd0b1616290528aef00845d3879d0e4604e45e485770b362f022bbc021174e1e844028139179204ec5e8867f12121f7a259c0fb17711126224803b006a2d22224cb8b00662d52221cba717060b1c5d54413977a463c5c1429b8a5214ac14d42ff830a40f214dc57d0759078e258890f22ea452a09cc021174e2f0430a8443089a0a6c5e0813903c60084383820f072a13ec294820505fe44cc890815502a2068c2d688ef053a128c042843d0036437217fc90d02a2269a0f1c0210e0e083c18086fd0a5205fc89086a30ca6128c2098aab06122b1a09ccbc1089a008427d820f0a5208141058707033e44848998139030a0bfc0c38b49011204340f18449172104e638380210dfa14a45e08205041e067c89086a30ca644cc226839509f6082c29391e9131e078c5d88b83057a2e948eb84a7085a04e2224c3b71219104e5d883b1175d0bfe615818517190a6e2bf84490b5208cc22684b30536104c3db429b804213ec10785290e0e149c02c902f21120bfc14d91d7008200fc25344b3889231f43838021226608cc2268395041e0814105890d213615dc0cf8b19096515de10283950416426c2bb8151163111262b484488aef113411984b38f6e2f042098021041e08140d186fd0a521c1c89086a30ca62aac4d38af9144a12cc2588313170e126c5fe4413882615dc5b047b78042083c10281a317ee30646118b4f030e0f444d34799a3ae309a3b0c03f02c115de1dd8c46889313ec29f856b089113762bf85a888270efc1db8b5a8043104c5e88bcd0d96008209cc7cf17710086010841309ba2ebc09c823315e62f043cc8761170613ec25491f3174a04645e88909072a0e2c381820f0dfa081436e8bcd0aee20f48a3881516321d3c6958b4c8ec31d845dc44dd8826008409c8233072a100427d837d089218345e88af31782159c1d8837f0f422014608863a882704e411987030dfa1372010c13904661c0c37e8021122618ac452813b0f6e104a489c02109f62ebc3cc84a908ee23923cccbc1027208cc579849917be2ef45a684b1077e1f82010c2b9072a100409c823306fa13ec010844915e62f041d88bd10ace0dfc3d088050c1a1e644898bc90cfa1f7a489c395080204e4119837d09f6112429f8af317820ec45e8856706fe1e84402860d1226320a3ccc395080204e4119837d09f600842248af317820ec45e8856706fe1e7439187a1100a18342fa8799179227c4489c6790fbf428c5e6479995fa46f2010c37d0fbe04e4119822d072a100438186fd114a04ec24d861b0ad21a6c5c18af31782156432d8c8307621e642d886c50bea1e7c5e6880100411f7e09c823309f61c0c37e84a509bb229409d856908271a6c2d54139973e04e49028bb108260e5420084fb040a082c5e084dd175e0ec43ef8bc90ac20dfc3cd87a7121e2ef424d89130c9607944864913a40a2ec41d88395080215841bf879b0f4e243c5de92150046045424d8b831f5613ec801846d0386492c90e47df82722f0426e84130a521a6c3ef912089bb))) (q (q (ReplayFast.packedGroup 6 0x1df45cb82a517b202fe1719022811f2ee40068021178a1064201844918de124c61b400f9772003405f808f080611240078904817f18ac06f408f811e23fc007c00d0ace04ec01d83850f4220143d287510f361df4209858d0886026c03481390a52149c30882c502321dfc26b87ed268618ec1b182150e1a003c76a8b2c811f00342b3813b00760e143cd8f5b0a56026c209925d0a52149c04780bf038a08a42da81fd040a03845b54205977214a4293890522fe1014220879883fb00342b3813b00760e143d088050f361df43d284130b1a110c1b681390c220b1408c84d7268618ec3b183630e1a08e40079207133d0716047800d0ace04ec01d83850f4220143d287510f361df409c8021038a184416281190fda0a9c31d82150b5d071e1f180070735071647580bf801a159c09d803b070a1e8440287a50ea21e6c3e384130b1a110c04d80690272046c3078f8126b24174419929d268608543638ed4811f104c05f81fd011e081436381c7038908160068567027600ec1c287a1100a04e4484863a838b14ac04d925d177200345d191fb120a0de45d8408f844e00342b3813b00760e143d088050f4a1d443cd877d08862ee409c851f0c220b1408c84d70fda0b94153863b042a0d8c11b81c5066e20a4047879083fb02fc0fe41c7801a159c09d803b070a1e943a8879b0f8e1e84209858d0886026c03481390236183c7c0905d253a4d0c41981c71da907f60068567027600ec1c2879b0efa18ac295809b082649745dc813901be07f41bc820520460b8c929890523f608445f240bf801a159c09d803b070a1e7c40087a50e7a1e6c3be87a71eae18ac295809b082649740998bb906fa04e4294851f0b6a02443908f9504ee09847bb83610d5e17dc2fd80bf017609fc06d81c7038a118c8458b230fe207f425592530f0a47cc5ea4413801a00ec5e4820f08f21e7c400841323f60384006856117722e8c5b48bcd0bf23e52209cbb50e121bf4305800d00762f2410784790f3e20043ce87230f4a1d442b08afd027604cc1b6813900422f14294847f0b2e11345798227179a241c2e7862d17822f4498b849308251136226847f97722f242fc8bcc889b1c2437e8bb90c16003401d8bc9041e11e43d287510f361e9c57e813b06fa026c09c852b172e11045cf839b1622000490d8436889300345dc841b083203845be4443827628921eec021178a31a42498c4e841f2ee400684191799082e5b6892e840b2f5c8fd8bd283fb2d0c006862b0f4220143d2879b0efa04ec01d81391856037c61391f317d61844162800f240e4d0a09dc00d1772026c294852b075e0f0c8ea8c2a81bf0034099837d219d00365e08baf041600340108bc5093e04ec0fe80df0862081414e91e2841700340108bc5175e127c09d81fd01be10c4294852b040a1f84598845f1645081604d9205096230c45b78b8d236a300209dc1fd01be2ebc0108bc5001a10ac04d9205027614a42958c33088e310a0fecbaf00422f142488bbc81bf2ebc006813b18963124623856301be1d3462240df82762ebc625860f00422f142188b710136481461184b1093e2e4408d803701be11f2006cbaf0136481409d86fd0a521c1c91e8bc90d3e07f41028c4b184631241058c45077a19f42af84b1001a2c52105c74d175d08160fe8baf013648f437e813b0e0e1a7c5e4852b040a17e4637867d16522c72102c1fd175e026c91e86fd02761c1c34f87090c162f24902852b167a19f46198c6f17f6310c90091df0962316a0fecbaf013648f45e48afd0e121bf4305920502760084293852b17d231a46158c4f18ce311c1b7860f0bf22fec61d91fb235e0fdc5f38b770b6209dc23f87fd03f906b62a3853f0b5104f65638235152504ee09d8bae823b2e5c22084db0f55026e0108bc5023a2e0c250811d17062d345e087dd013604e40108bc517a22424340849f26b62eba08ecb4d17821f740108bc50266047409e849323e6238c5e8413d969a026c5e08187023a2ebc01981330fba04e45de84130236417439987490a6215dc910411d969a00cc5e087dd0136061c09c874d177a45243a587310fb21f2439c40e180422f14293852b0f25026e5e0809b1699037e08d860f02721f443e38751102204f4803863881372e9c22180e1023a026c1078443023a08145c181831371026e0708021178a026c24e8bd081372e9c3ee80e10886047422684cd041e081442f8527136a14ac4d888630cbe04e40108bc50e06082c2248bd117062ebc249865705a648942bb841313762eac1a28ba5207a01343a4874b0e1a267419985610e3e037c39881ad0d0e0f74259809b10451136221811d040a14a44d981831706083e16b8bd0840b083c1029354823b04e40108bc5041e14a41028ac123b206742508bd081c32e9c221813900422f141078529040a047456091d9033a127c5d3844302720474560867d179214a48ec820f040a06740aa8021178a1254099859b01c22eba08ec44d02ae2e9c22682d1026624243ee813900422f1424f815d0b362e945d78bab023a00d49228fad0ace1e6c3d0867d0cf61df43e38805054e30548a58b93096a258a226c90911ca04e45c18bbd0066060c08d84130e921d3c3e3881508fa47342588bb1089a2f22472c62b00422f1424a91f305bd238e5d28b83175e060c16248c98a7e) (ReplayFast.packedGroup 6 0x1dfc00e80410b5627c42bd848f07c60976276855283f7497400c805701121fb43bf819912021ea4303860900b2015400e801b0ad6010434d85ab27a615ec0fd827104ba11ec3a1425d8d3609741bd4271a7a60dc4138833f07c50dee6f2837b099f36bc13a8e2886f71e4c711425d8ad61a6c2d5857b27a627c424b862b060a181c304858d0fde195c17282b304e21b8c35a8f2307fe133c1bd825d151a0d2c6de82a31bd237841db8a8e86f71e4c52b8cd106f509763ef825d15821e1472c8e5309b2396a267cadb099e1d8a3efc34b11bd133e3ef91410fe21324773868b0726206455a8acf0f06133a3f8d32912b51fbe193865a83f7016402a801b052a07ec1f1833f04dd1fb63d48609203202223f0ce291c4a1b446f247df952e118449f47dd96122cac230895c8fb32a6404447a98112006402b856b0b5a16a42bd929104461ea4251819e86eb1ad40e04371866e16aa1a4c37501bd024e7c6907723ad00de08d83710b66024c2238e2b1a1200dc6cb40938b66046c1b88d9b1a1a38e401bc093006e183c2b183488f93385c7098e151c3e365470187c7876e1f16258811b0c1e45dc48747ab9ac635846b38d65088e357a3c2c785155500661bb829d00311e162648ab68033010404387850b5a00642bd87a9865a1e522a5c71d066d00663c2857f0af2152c1bb8041010e088492e923d0946125c24e88af053a16b434d864b033e211400c81fc87df38940e58d0880a70fbc2794019818a02342a58401087200641f78fef0662014c3d487c51c4a34247148d630f5636ba3e2ca69076e382c6838e0f1abe36ac3d5c03703962b423d4d3710f520edc13bcd071c1e09dc6d547a9913e36cc68782771c79014e71b8e091c5a36c46cd8d671a1a0dbc029811b04523b7c01b90d68f330a742d647958e361a8a3c9d2c514d11e460dd81b700591e161bb856b0fdd1e062b5848700821ce23bfd3d527721c223b1c92f08c228ca3a6c0ab07f91d2e11a830f1ee91d2643381128e8705bc05f4153828a054c1ec40e9844203a405f473f9142356a39cc7bf275900660888109015a47e400c8087047206fc8084733947a289422f892f0f7e28ca398c3df0dd11c8618f902a85530aa43e2470b89022082384c56b0b551c1e0b8819e8e070f6414a46fd850e14e2030c06100ba02fa313c2091f923cf42f48454825f04bc31391aa8dc3157c7a646c780aa08da359c111017d1abe0e980be8d5300fc28f467b8e220c3c2c890f31ee61a1a328c6b70dc118e605480be8c5b19ac9584621843e445a2e6c5cd14d629942e38a6e8b9b2bbc57585cd1615187e05f88770a3d17ee382858505ce0ea22d7c5af0bef17dc0c381831ab117de6498185190116be9a38ca08017002c459459b8016434a2bbc00b0ca114d6005887e8a57002c4584529801620fa293c00b27a1147e005926289b7002c61c44d7801621f225ac00b0f0112ce005873e88ff002c48141fb801607ea23dc00b08f5042e005810a88f3002c9e7444d801648ba0a1c00b0285112600593048887002c30f441380164f2a202c00b1cb90936005824c87c7002c83643dd801646da1edc00b1f0d0de60058ccc866f002c91f42ff80163fd2172c00b0d510b160058620854f002c8894129801604a2152c00b0e850a6e00590ae8473002c7f0423780163de2109c00b0d650846005902c841f002c7f14205801621220fec00b1ef9071e0058fb6838b002c7b8413b80163dba09cc00b1eb103860058f6481bf002c38540bf8016084a05dc21b246e067a04dc00b0c3e497a047c03f171d008600581d324c5003e22990d0801b002c2dd883e801714ac0108bc5013600341be8bb90016003c057803907b649745e68b83176212541d783791fce2ed43ca879b23f6422c7ab87a91745003e5b4800d001e15945e6400f801a003c5e48b5d0016083c1bf87a1100a166c5c1813900422f145e084a117a2183c8af400f9772003404d852b24ba003c1d78bb0801f14ac04d925d01c22ee4006800f00b2083c5d88bb506fe11043cd8f5b22fe04145d1400f8a56026c92e8b9f176203845dc800d041e2ed41bf8fa1172d002e006800b007604ec007844907021e6c7ab80e123f611dc295809b082649741be8ba30f2a2f345b4826104fe422a007c00d1772003c20c84031881003e006800b0a56026c209925d027600ec09c83810f361e943d387c70ea2003c61d8c212292243c60a8bf917ae0a6c5f6400f8a56026c209925d001e2ec4006800b007604ec1c0879b0f8e3d6c3d38bb9096211040e2929c801f003401d813b07021e6c7ad87a7082614ac04d925d177230ac2208b9722fe2f6c8ca8be68017003c295809b0826497409d800d00762ee409c8021178a023c0e385651fce1e6c3d38f5b017602fc2498c27186e11045cb85b3038a0f8c5ec80df0016408c5f882ed07ba0bfc5fe40bf8176003401d813b1772071c7f3879b001e023c6218c5b017e1f7a05dc00d007604ec5dc81c71fce1e7c40087a50e7a1e6c7ab8565001e023c1eb80e103fa2bec5bf80911f2a09dc13085f51f5202ea0fec021178a124c5de41c7801e00845e28c6f0926316205fc1191772003c295809b082649746198441027604e43d3877d1eb62e5c0e28be1017e0a920e2c5370a6a071a06fc1190a56026c209925d184e04ec5dc81390f4e)) (q (ReplayFast.packedGroup 6 0x2fee2658b1297f319544264bf786760b7a5fac84309852fce10e850f03cd2ca64268b2897e31dec5a64bef894e04a4142495592aa037a5f6c77b041d03a6592822100c203a41244beb8bce160a1fcc0ab07f12fa60308248806f00dc2ac4be78d9a33a2064c0c3019200b25f2d0fb14f51f36540898114be2a0c53487cd14912f8e11a8a4a97c3297c11a8a4894f729a453d898097bf074c8404bdd8d6e2d3253dc4cb14f5074665081d11c692f6e9cc86de96a72d4c3054bd999863aec1e98eac97af32541278d9097ab372c6f6825519292f4e6e58d9104a237b25e8c3cf076e3a925c5c1b710d10eee5e88b8b07a20eec7504bd199823ab41df8e9e979b182c2f085e3072d2f267ae8792978f1c645e5860a978b15949c885d2977f4c245df4bc18422091a5dfd09110992ef607280e710a919de878857d258e0eaa0e3c5450a9a19dc0e34bb98e32181c34a834891ab23545784bb7803e079c0f4803f10ed0c0e06180c906052ed69f28b1e8e9b0cf409582b6860705cc01680bf02560c0a09fc13f0e992ec62018d3a90a728ec2808a4086f3032c10e93392102044c1bc88528b2f15847eb8596875b42047ec83ac975f28ec27f89ca958b3d749cb4a9194462b14548447988f24f542ac455b8082156a5d5c6710b152e9e1288d92974b179c9bf47678e2a182c3808d9e847b15d43b3823c8b6f16dc1e993a697471be48e14b9f84da02a43c5927a97130d0c0e044759712106c23a4b9b991e09d464a4b97a61a37a243ec25310f909ce9bb8d1304e636da3d9c4210f652e4e1ff84e508790ee677783b91df60f4c66e43b987720eec6794b919c0a0ef47114b1f963e21ba5c7cb7f1c0a388c1df8c9c971b10b48a14b8b997e0edc66145b79b5e09d46f240998b6e02625c3cda504ea372a3fbcd8b04ea3642220c5650d964e4a04cc09908821fdc5cb4ac5846a2b125c1c845005a04e40cf4afd95fa3be41e88cdc95fb0edc57e4b7fa64a0f441db8c9896fb3ec424f843896ef16fc13543af875e0edc1e18df296e749cc6fb4b71a6724dea5b7c035226e01da3b2d379110e093c3b2937296db006427c878096d718447154b698b7e037a3d9c441235a1ecc2384b619ba234647374b5d9a0209e46e54aef86722bba5adc53b0a7a49425acc17b0cea02fc19f80de96ab38d412a8ca096a3091c122853b23012d3e9ab8e8704f2237225dc4bb09552d3638a86de96970f4444f4b4988260b1416f4b43841a3d82599c66f20852cbe1068203033d24c64988071145109361118fb91fee0932594c5c30ab12c9e054826e963f010c0d045678ace4d047224b178ad2104c32d424d8afe0932429c0e510a52c5638286fb0d452c462be93d4961f037c4cfc1c7133d2bfe0a5802c95fb0eec677488991122bf466983c319cd2bf61e583d11db12bee1e583d11ce10ebe6fc83af1c112bce2658b3095df02fc3ddc1270fdd1b06360928285030a046fd87bb1c19035e22480d69203006c48043ad80160eb2572c3eb1ec124fe56d8ac7127e2aaa568cd490cfe353255ec71b07b92a5e00583aa951f018412249cf8422092a4d9c2f501bd19b60f5866c933f1aec2ac495592aa19c42ac49939ace4b2471c49519dda37cc1de8dfc927f07c458347c78f8e32240c28cee926f346c33e8d1e922744348fc490f8a6a0ea2337c6730cde15622f7d173123917ae13f814f0bde17ac486c397256524262de80de920f127435249058e222c12481c6930d32037a480c02302f923fe1628f42855b17ac42882ad04dd239647288ff1d861a0475d48ff8cfe1a0c75f47af807222ba1d9c7af164e3ac41d98e9e91df02dc05a892491d7352497b8d2c91cb39b4735867d1cd1238e05088b504d1237e04f80ce8ddb161c37647c7830e06046c3464d8c9a1cbe38986de8a5b082410181e488db4a8c2368c9707a637f2236c3c5078e32920eec1dd03ae02fa03cc035009a01e2004c18322ae11b43d280090e6e220a237c7c71ac501e603c8fd30e5e14b47a7438188de4f341c048b38c8e0b8243ac573115d081643a82049163211426d48af8ac2473a450c1990322112243fc199032202fa43ec04d0aea464a431c2cb1be1217e22480d2909321dc05f483f824600b2419c10f020e02fa414c0552559208e4228f908f471e8c49d4821985a2b0240ac0ab017d13d609f84f4900b43e43c947f18fc238947098e2109b22af23e4c12702f91f1e1658e2a8f571b443678f208f4729a42308a788eff210c260474b8cd24b4223dc785158107ee330874a806f3efc1ff4019a4ba006402c81fb093a124424f923d086210ac02b877f0fe200dc3d1847b1af639347808f0b0f8e3ba223dce0f088e11ea3d1d25d1e063c343d18ef2806f1eac3e480371b3238846858e07076e047201bc0371c22341c8da8de08fe338dc6b38e091c2e00dc71647ef858a0aca23dce290f5600dc70241fb803207ec088847b04711fb622f8b3e8fbf117c4f647a995562ad422f8abe88f715ac23d85a90a8a16b40fd8019021a006c91e843907fe13bc276c71b066d11ee14e81fa86f7132c59a42718c0e4bb212ec5bd07fd07ee00c805700aa497404487a90c12181c3f6890103321dfc0fd84a904e21a541bd825d01350dee04487ed033201041f142718ad6006404487a90c12181c3f68199120207ec254925d00ae) (q (ReplayFast.packedGroup 6 0x285a087c747162a26fc38d83dd021e25dc4fc830d1495043e36b8747277a26fc38d8b1507ba27443528aab1286285c039810f0532406c5eb937304f22e6c6518c730142424c461410f821e1d1c38d836b04061a9419b89d10b5215ac21e80e1095926fe3a38b151e5e1c6c1ee8cde8daf0a744a885ad0dae30bc6ea911f269a2f5411283591926200c8128b0d00ea26fa36bc29d0b5a0a5c62e864317862b02321cde9059238e2087c6d7021e03544328642984320846ea464398421b5c08780d519ba30bc797829f043e317c69986f719fe190a087c6d719ba308414e8c2f1e5e043c083829706d6409437b8643008a3dec29e853f240633ca321c5ad196a190c2e68a231d2930be2d6882114323a42610ccdd0dae308406a821f18be34cc37b871d053e315c7978c2f19ff46740228f7b07b2496429f8cf3a4ae33aa617d2850b9a37bc1648e449843337436b829d052e31746178c21044a0dac37b86f9020e0a5c0228f7b0a7614f429f920324ae33ac79792e7117d33ae09382b4985f16b45118e34984330bc6104cdd8dae31ee4a880d513a31c6c62f46d793a2254436b4c05a6e61f1c4b64989a26a07ac5ba4951844a1c6c1b546d793a20a742d68297044a40944a8911f1baa274414e85ad052e08948128951223e0dac37b86f91312301463d85070dae14ec66e820d01ce437a36bc38f1f62004c2548ceb0e7e38dc36b8a5899d7475c8848f8c99bb141c29d853f071a4b9c09382b52026147c25491d70127024c29c91d298f716b45a88d8f140525463e19121269a208462e850717aa2d3c1ac8ecb16a2200c4a88b0c93a3274438d8747162a1a941b586a3066e080c3348cdd053233fc48a8a7b19b631ec6718cef0842262266ec5a90ad612345fd8dd50f8626225fdcbfb15d1274666e8cf3053e1c7462f8c5d0f86245463d8ceb19e2330c0e782c913a13176890934d1042141c440831518b933ce66e8c59053216b43e18273269a0a1c5a74cdd99b6337414f871d06d6080c679860719ff322413985210a723d82679ccdd053e1c7466d87c322424d344108507169e3cbc2c18cde99bb337466d4cdf8fde07ac09184a899bb1f0c139934d050e2d749b94cdb922a324a66bc4691285334e6f28d6305823702668c86d089d30be71b84231c651a6634c8413185d333e808845289bf0e4426f44e3887a10dc271825c999b0f3c1e18dfc98eb31d41d54c8d98a604d43ef4839a70e0f0c79947c39c6e323468645ef9d7a3aec2fc8eac891b20e424687c2899b13342f747c38f863b942108d2e997f182c7c79306967f2cfc4ae8463165532b601f81db03aa166a655c45b1569323e9c68c88991b09e46f44c899c52342413c8de496d72dac6e0427399fe09ca617c6c312052ec670082c31b7d1cfe617873e8837106c5d84c5ba4b6316a641c5f91bc931d67f785348cf7081c33d45df8bbe43c2637c0a117ed283e29d9058917f2b0445f8ac1141e0c444b64c6da4d60c345304c698bc6162a60eca1b183a28a245fc319117d319e509831712dd2c864ff8a6d0b2229aa47bc5b907ed137e25584ad11ee137c8ff4a2fa626049e0958127017d28665608a19142616445564a198b2a2862511ca23164228bc2c78a3098cb16e41fe4c5d860e266262dcdf70eb2342262ccc5715020c5c18a896a98af2b0450b89098632263a2dcc5b9121124362dc85ed1219314e98e89b6989f4dfc3df4b7996f237b2625cabf27b6250a207ced7081e3bfa624c55b0f01311e42887b4988b47548b185ed05cd310e1ee89ce9883048c69c498994a22804189897e917f0c3c4c446058e3622fa23cc60508f117662ec8538987f3abc6a081c91afd103e2078d429877351c0e48d8298730ce48c682b6986f3ed43744c358a8a14f42d44c33a5860e425fdcbfb135d176688685d897ef16fc5fb826e98631bfc37b869e939b27348c245898b122dd48c24aed9afa34fc0e48eac93ef1c14380862910d927365ba91f89193151c46447df93c61f7c4f948e991d227dc2ca89cc911b28f44468a3295d721b422a4a2394462bb42c88aea985b36fc6ae82c11bbd1ca6409872922c12ace4e88a5b06aa293233dc20103c10936845824c80130f2c00443498e320d22331c6630cf5234e16188d28217027408544d1803e13420a1c21b02851b5e559926889fb13f436b4891803e224217ec54d05f91c2e35e870a8f031e0400c41bd8c3a489a029c1bd00a51c860b787208ca31c5c328450586461412455c42f11551d36312874c979f05d45e74c2b90c24cc2085c01b021530a63889060984f19d49464b238436428211dc2530475213e00f884e899b117488a89b1099a2c8a602c6f31dc2352c20d8f129217242c20c8c0492173a0c2018e8c8c87242c3214c25a3a6475a594c01f1651308e05280a907b50c7e18f908c98433b84769841d1db9306e25584ad0a1e123a237c46f1ba12e4e5c98436983310dc1ff850b087923c600988f0982b0b0c6e2490b9216105c20e8e769823151400d824889c3147427084aa92173a3473884231d112186485931b10c1190e7498e7308323a222e2c5a10e3217143214b7396e60ebc7114b73875e2dca603c01f10cd1a8638c86a0828b05140cf42ab85560d02600ccd11bd11c3638686310d0d24fe49f8b0897fb285c520835b139527be4b184cb13dd) (ReplayFast.packedGroup 6 0x1d1c58a863d061a1e1c0c382168c7b194c3c486050c791e266ed85c9180a2c22326c6530e8e193231ecaf3160918de55e8ad28a6318f429886368f0f2af456b431392e61e1c51f9383001a0c4c32b87890d020c440c38185191628747bf84950dc91e263c38a3d12e64e0c0068789145a172c6ed47898626195c44c4313947a28fc52085c91bb61a0418881870f8e28741898cf48f0f25cc006878714491d762e4870f0eb91e1e2658a370e3f19a432987948d83057c57f445d94e624ec22e8a788ce70a64283c5072035186e49b8d228bfb0a6487840e1820e03822fbc0a10a9f0a2c97f45299c6e36c413a8de8870f254414f431786b2153a189c49b1efd0bae2ee82350bfa1e24175425784ae1e1c175410f8a02255a006c10f1116043c501810f001a295a12fc29d1a1d0036006810f04be375446b88bf0e361ec212fc00d021e25f41898dd4801b043c0068a7b113a19a412f871923a21a8c2b485a10c82124c1cb92d1109a2d142dc8b4284bf043c53d8669001a1e5432784930b0e0f849718d8e821f0e1c50b810f070e4d342948ca104be0a7418b425f821e14a41c3934d04be16b42fb8bc312e917de294810f070e3082294c10f19b60e1e087838710422b044848dd4870f043c1c389311ba90e1e12f810f001a44841c38c0511020c541838c5d13323dfc248849505320c542d689bd2622164c16482c71b110e1e4d3810f12f20e1c14e8cdf19250e1e0879121001a16b42fb8d8f061312542c3425f821e097c9a68c571ba9097e087800d04be25e418488211a3e26ac14e8672861322044bc8315060e26641848cb5123e3282184d2952241097e087800d1baa448443084930b0e363c2d693d313e2418c2b486090c0e1b644aa410f870e285c1c3897304be043c1c38b150e8e0c2455e8a1c870f097c0878387162a1d1c4c7830d157a2a821c3c25f162a1d1c087871b07ba25aa12fc25f001a1274942425f9556289430d810f9baa245c51289a7021e324c03786a5162a1d1c4a4871b052e0f7480d8a931f4a2b1a087c00d021e363c25085af0d81043e00688fd053a007c2d086910d2e15a464982710692104c6ed8873093a124c25085290b7237346e985af1ab23694485836d006a0e1c42b89191336046c12f879b00d61c7a006c00d021e222e88f8c591ba9043e087800d111626544b389a518ae26ae6c78d1f053243c466c49a5a2424d344108c5d1b1e220418a8bd50532161c4de82c70936164c6b4499592ce222c66e8cb892cf00344b3897998ce22044d583151315259e087800d11163754890934d1b1e161c24d85af134d161e7bf8ecb097e13042c392929117003408785690b5615f45c7800d0b5a27c40879063111615a442685ab0af60b942be829d18fa25e46ea867318ce2f5c69983150626259a4bcc5ad269a20844d4930d060e0c54565400d92f229a40068dd512f22894513810f1b1e25e40068a2b0d831c6c4c5900117961a9c20983dd188608443348995048e3b2c00e89a5050e373c98984b11b76374c151848f0d82266a515c00d1926289c4bc806f1a262522513c979001a043c47e8a2513530a746798c9291fb37542b485a9144e346c47e89a90b92192c4d648fd8afa373c2fb8a2b093623f46e94a2b8afa126c1f04a27944e192c7d78a2a92f3003448bcc051ba900360878d0b001a245c46bcd1f0e32235c6c78bcb20020f747658cd891af347c38c801f0ad21a442d08c9f0c3215642dc8ca11a52235a006c00d1a16245e555861b8626269a006c10f1a16007c30d85690d2e1a440068a7b14ae2c3c45f461b8c361c6c3ed86a70cd225e230dc7db12d500360878d0b12a2007c2b486970d22186c48b8c9b0b42327c30c8873001a16e4683888f24e2334424b874b131e132c55b4d0797364dca64fc69105fd326e68b8d1a8c37043c34886970ad2342c00f83131a0e168430d81fd08261ae443985b9250a34a424b935107a2328c64d8c9f09b226d2694c88f171d186e2b4884d090e186c692d33f171d347e6508255049e38d46cd856909b9346e2b48d198b5215fc9b94d17957e17243258ac29a27363c800871b0fb60a5c5e04d0b9a162892687c9151941342e4a88d0b12e63284038892e9a17043c5128a171a16007c50b89730d221a5c2b484cb061228dc50e8b0f8c822f3c2838f8921ea090442891f7161e16a2685cd0b12e5343638d86a69a170c243ed8a1c9a0f15a42d48cff8afa2e3a679c9a719bf01bc4a44c05980a324a66ecc9307aa376265dd2a900ea164c65d4cdba69a3752498ccb511020c5465089ab123f01cc48f431792e60c5c4984cb591020a742d68315135626f42c98e3498cf319c5144c57942e25cc610c317147d13b627685a8980b0f446e849bf8ad64b8a4bcc98f09960c3454f496b86260c1c4cb48bf917e0c4c1838978917f25ac18489fa8daf235c650410f917e043c61086d7117e336c0878f2f1baa44849a68ddd1b96375c16686cf06ae0d2c6ac8123137e219414c81610a0e011c0f584a4937f324c2d6829f1bb2363c40183d5050e2b7c58690bb13cd22fe08786d7137e315a339c71d06d6080c10088bf0532141c43293d30f8603849019279210e0c04602867317361fdc1d5824f171e284a4dfc643269a220418a891f135601cc65482c91929043e36b810f137e324c617caab122e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc61b283f094eb35a41668e4294e3378c8bf8da69173131445c86ff1711298625581eb0e7d28ee60a8e3e945737a471c82c31b8527b64f9892708c627b2513c6ff0e0a255250dd10d1d960f724f7c3dd1d9631324dec9bd156127866f58d5b13a7072c68149ab935637924e4d2b30fde1cfa4deccd7157d26ae71582cd1ac5247e0ec885e8ba7247c2e94375848e084435b8374935314ec2a28547183e2cca1bac247048a2a3c108801b003a0dd24d2c35106ba2b823e7c5bf06761f3c23f499d8e2a2f6a484c04d0aea24224ccc2090681265e34086831aa11e563ca89fe932b2c742648b12857f265416582bf1ae126566bc82bd1cc525d606c86de8daf49d42974639814a18e2233c46712750c2e18586d715820c3c525496f819a031c422496b889243724b3c12308991eb63d689e091d723ac4b38c7f079231da4b3c3cb07aa34c20afc15f24c923be0518cbe8f5b23bc3d64957803e2f3249bcf6119a203cc1d5478786761e1a38fc6670e3d02de05b89c9016224b21aac9d306aa298a1a4c719003e0d24226493182f224c2443c88726e124c6079932692572da491449238bca4f92443c4bd078e221a48fcf8b0705245e4e5835d1481242e0a481d3001600b2105c20b145914062808b38921340842cc48fda3324b7a46bc6450caa1562468c2b722ba2eca45fc9ef13c522769d281f68c271b34309488b9d0219f474248618b262a1242bca7501ba29c23cac92b0162271a3c3c5bf0d85197e1088be8874b01941d24479824e0aca0f7c17112aa11e438281ef1a69190e3218dd4801b003403dca9900f517165e18dd484bf09cc501407b84be01ec006822314062b14294425f80f6280c0068fb9003e097c03d81a10626055c2e28a1684bf097c0d0865f0142088458f47658e3a3e3a0b3ca0d145a28cc0b38a3a8ec71d8c512471f8dfe1994594465f845e010c0508845046d0c2e50389fb061627e22e2ca1d061628fa12fc2031ff901ee03d8a990019095e8868f04849b2c542b492ec80f701ec0068ff704463ee47e381a302da17141268ecb151e0a5c0d08795221a055c782847b1ba20c541838b8f159509366c7807b8b5a0034303858d0342088c7dc8fc70532068c126816300f62f2412f81f702ae11ec5c78b0715f22b1c54983150cbe08d412b46d7862a0c1c53045c5853209146c745af84461c741b5425f803e068c1068f610a722ed43b240798be2313407a90a4801b003412f80790f2a280a12fc25f0b5a254400680791a1d097e006807904bd15be3d18ce28a0f136439444ed88aa03cc843400d80f2003453d871f223d0e1e21e848d14e5057e6368507130501e62b7800d17fe01e42b5856f02be0034329874709d9085e19b855880f71b5c6ea4079842e00342e282170f86003410b815f0ade37546fc8ca1250a01e42008c7a80f338dc1c3827f0a521b5c01a85651b36205c02680790f4a03e439b807b278240e42d746a38cde0c021d2d0f5074a48e42c28300816f02dc05a89228adf085c2b78795144a18f68608e228b8b093c294456f82be16b21eec5f10d45057e0af82170f85057e0af863d0add057e2b78719003e00342e286070a9a194c3a383dd02bd19ce339896e8adf085c006856f049e1e1c9b7479596aa37523c3c7870ade0a7438e829918be49e49af83f28f0f15bc304829d0532317c93c90868adf085c2b787c2878332841e08e088d4703d414a456f853a085c38e8c5f24f215bc35181d127323e3c4878cd914491a8e27c8dd50dae2e3c512456f801a085c2b7829d0e3a317c6ea86d724f2182c2f28ec91d8e2892339ca1b062228a22b7c29d0e3a375436b860718be15bc9388a248adf49e42be91c90b564f942b490dd05c1093e14387d7055209ac6088268842f085c3519120842f093c35182170ce6161c24c86a3049e085c3398587001a125c1704217801a1e1c2c3824f042e007c241856f109a093c1f982168f0f093c35186739b1e4d32283c319061e265a266c4cd22f9093e42b86a3042e19cc9a693d322420a649018507049e4dca339c857042e1a8c9a691210ce61e1c3ca46738ce61d9242bc2170d460a749a68c9310ae4d342b58c7d26a20f444d4485795f633ca351c00d0ca6085c38c86a30cca2c543a383dd001a215c0afc29d05c20b6c0a5815d02be0adc81c88df068d215e10b86a50e321a8c33484cb0cca2c543a383dd0b46168400688570eca40ec1708b7d106e202c5fd48578532091a41bcb7d086d132e5128973099628da407c6810d06390a3ebc287101d093e3fb824f17351f1e5cd8ca689ab20dc26a4795a6e62f5c13c8c73049e33f23c4d10d053d193622784530b0518f65ff800c8c6f2e1c6ed431396ba376a184c127056d085e189800d0c6e19341848217136e26e42c8830f132e0aa44ce87c70f12390210bc319030e0c3459e8ad505522b9c3ca82168613193431b8313061226dc46889b8861316bc006863d0cae0c2231ec3130c9a376c31b8cbb255217245844309862619346ed8d8f0c6e1b94184863c8f8f34cc5ea835112c51e566998f2d17a90376037821901b91e264db85c913751e1e1438506842f085c5a0464d8c6e16b231ed3190b961f5a31bc00d17fe18f431b89bb136e172418989a7111215ac68c463d8c9a003231bc313001a194c3a38b150c9a18f418686370ca6) (ReplayFast.packedGroup 6 0x88428a838908620a5c0848369017e07bc0dd8c1509661cfc1398ab30f2637a21f4c56b07d103a619380bb0952064414e832d16da007c19080e903d61cfc50c8e3b0dca230a0b1c993143238d2074c221091220d443440bb8ada128c24e81630342456c07480cb017503a614e856d0946058c0d083e922b6127424b84f501d2191c16c856d0342456c03f8221033e007c42280c502de05ac15b836b0dee469421c40e98c5e03a2151d36f140503a6110819f034205c4103807f053a283c32d80e91f7e15542cf82a28aab15542d2cdd71b3a38ea2cfc171103613fc02988448aab4e5c7194501943211ec74844f582c625421f4d2e30f01058e24e84a302c60fa40b184a30ada4b748ad4163865a058a0ddc1bb1715058e193816283df3ffc6308ae303b5058e0b1856d0cb61a3c24e849709460a742b68a0f0b4a196c30c855503de01f403f84f5054613fc1758e3a89ff227c28084c9166a484459642a39c66227c2808e35272a448a0f7c56d0cb61554110908f03dd058e24e84a30546058a1f4cb23019644fa151c85b03623fe4086884e83df044c110913f008a031445b416382c60a7432585ad093a125c2b687171c660a8c8ad8e3b05d63ffc63086ff0e0a19c492a82e707d2007c0f742eba72e22ec2c882ea85470a74251849d0c96058c71983210b5a088489d881b272e167c9b3829716a1058e24e849713ae15b425184970c96195c4f98717053a127432289dd14fa13fc2d693970f26058c15188bb960a2cc42648b3c85470a74151939505d7164c58342a39b8e35a4720810d0582323a0b1c221053a128c24b849d0c96195c4f9864513ba29f440d83210c563fe40ce902902c6167c17582a28b3f128c110908f0716167a27fc2211176276c55d847b09fe3ffc63081712276076c5588ae38ce2495402d83e90bf529f660085ad1432276c55d8d8503963bd48388d4893e7127424b84a31ed6081c1048ff9003e21aa4eec3210442198c56249d7a16a3ffa331c221021211e22cfc59f116d0a8e5588b1b145a2c745668b1315c60a8c33142eb853a2ce45d78c7f05d627cc27f8b3685d70c14388859114fa27744ea86610b960bac14b89d694fb13fc53e83570b9637ba63fc9db09fe2aea2e3ca3d145a171c52049c596aa271263dccad20cd2886135827286970d2c1ac8a2098ef229c51d841713f531c629c82728127475c0498f8c899f133c6f24be19f660bc45ba43f197c2280a10cc21907e131b6743872b04ea4d5a336d0fb0cd9319e5158f43182127ee5d88dde8263007c0168131019d247e06a8043123d03de04e80f6938b27f450489fb03e2281a207c35706962712204c409081d26a684489a9228931762f3935e9873073416089da8b171be42c54c23983e30845604bf3984621520a9c203041a054c0cf441b84a2389a204c41b08112f266e88c9d04aa389a053c0a715d504c643b813087030f0c1c042ad845e0ab2174cad505d12ece8b48bb2973f02a461c4a0b836a2fca469c27511a520fe2f68a0a852716ec1494231846220fa292d2bf173d0e9e29283a68607087418149f59792447a402c805223d0e0620b8380855b0ab497f402183fe0082220c4230881140628089f498b30d344fe4651a33e194438b844c98af21dc0f34c4d8162276a606c013181931060ad8149005930fe90992de804f009c61f4aff8246499c57f82ae986728fc50e831112e530960598a008f9f1f3c06f486390c629ca508c185030e32124e1cd3d14550d464e189f906a22842158d371269227e2095c2b3056204ac80a429385264afa431c93b08d229fa164cc250592218c6ad42c985920b1c6b64c259b9637741668d589843374471582c91bc92ce64fa84ff167114c68268530983f4cb474786810d063c7a15fcac1057e35ca445c88b1cf9305609382ae982337a49658d6696ab2d549ab4c0597b20f3c1e88cc697d33d8422885ed07552ef65de8aaa97b73ab4758867d1d692f5e78d867d1e2d1936765864c970f03bc4368f60804f2e1c0134bd5919e11525e6cc411865023e0cb8615011d1d6e3ad8e010abe37f2096c12d00592f0e0778454977b2afc235894295cb00b40778ae4976b37940e78d088b0316048b1418981de06242284bb3803e46640c44b85894a2e1424747518ea200121efc3df21f1242e0ec890a97570cb42d64b9b855e18941a34b898a2e3cfa5c3c1cd039e33e25c2d321095914062808b4096d3371c6f682c31c852d7686c8b8495f7420c7bf916c83c3082410181e095c30bbc1788afb0aa602fa4ecc9d915c24c7c4f44ae186b60d345704b55956e0b0c5428d8d04a6371a5a1cded136337a433e8df09333007c1f38aeb13323fba231c91d1362118c4db489b967e18c488740ef81de226a594d3390442044c5de819c961f30947c64a27824e11fa121c01f03d23cfc79d815b2256090c30f458b8df6162a505c39f17550d7e2ee85db1415040e544898b155a250454d8a130432040a0edca27098507560ed81d5017d0146028835e88133b3c2048d3095ff18948884afb817e0cf46754af398e24d9a573cd0301f637923dbc66f0f6d2b5e7c18ef095ab1be451345ff8b2217fa279c1b509e52b2e35b8526958b3d0c159816b033928ee51d8dea957b091c547874d042113ae09684ea956f32a472182531b452a1665482c31921)) (q (ReplayFast.packedGroup 6 0x2a617780a9017d13ae26c84110e5107c65278a6f14ba07c453144d1858a1e1c06f44bda3f20d020eac321048d05ae60381d4828b05ac0a242b1914e0ac2244d2bf172a12ca073c0e71425103e29a83aa87d34d746fb412b8cc628b2055c0ab0256154a1edc8e9138e279c2c889e4870f4de434682510ea50d466678a1a84f71dd413d4339a406238c2a68478861702842a7829706d21f4c2a942eb8ace3b6a148c351081e31644e042218b6e3b041e98eb283f717cc976416d84f23252095c4ef07f9049e14789b2815302a419c91c719d501fe30e812a80fb049c25e404b82da01fc03e804b02a2088408684d082db12240254163a6922892072c1e10225012e072810d009504ee14880de80973ee4072810d009504a62b185d71f163e12025c04b0019035e3e38a56817708d4550404b81ca041c00f80bb04420a740b68157031e05540a380d7089204ec200885500960cb45d5829706d211b40fd81290d1e3d0c185893102c6286454d8a1315121ea411a8e4e82c7039c0b19348825308840bf829d01f204a41c382eb157a1d6c5d88f31150904a65608a1915362aa45098a8908f604a21c3c0e703a21e4c1ab89e283f702ec14e8bab08da05b400f818f0442039422488550096055406b840102fe03e40fd430b9d961f5c45c41fb9bbe2dbc64a416d8176088489d819d02da06ec0728ff9053a0c9c1968bab052e0fa412288e3144a07446368792837711b48a692708337192c44c4129920a07ea073c9ff06ae271a072c129003e06ec10680e501ce2154084819a8377150c00f812904420c2c0b78743033e06ec0ab807f003e08841b582970df226a480e430b8a8601fc0948513003e02ec110836b17061be418581710f163ffc0cf80a9092a0e1a185c1290442144c2a1807f003e2e0c0118297228a0dac37b829d153216b4185815711660b6470c8659033e0adc10391a5068e099c622858b0ab10c2e09482210a26150c03f801f1706008c14b836b0dee409454c80bb053a0c2c275818d07b62fcc43580ab18c60e1a275c5ad14c23024989924d144213aa185c5ad0a0211ec3e1830a86ab0d544d289e906a6277a1aac35514dd12f623c92e90fdd0ec613b936f076212f22a1c129001913d65129395160d05a627a8b21140a2182094c01f0bf6150c14e8bab065a0c84193807f0322065c05d822102120a5c05f81bb02d212cc094827309d6293c55988390b8913ae6008cd309d61fc65bd8dec870f09cc1c341298c8a1954094851504e6316c53944eb879e2c82094c01f053a129c09484eb086a10945c382fb144638946c08e6718723ac22fdc543064e0cb414e8321032e02ec5308a19003e12b42558bab032208840848297017e45140dd84eb0966102427285150b8a295c9b78ded26da0f0c4ec45c5a6e2295a272ca51142a2a2c54e82350ea50d361a6935687f313941fc4543803e2ca21d6c57d0759111e37c86ff23fa42d21f4c19d02de0bf456242eb848e0dd450741698412049c0de41638fbe0d5c534413f949e294c52a8a4b02d22912074c84510aa067a05dc7f1021a04fc07480bb1c3104fe3f8810901d208843f8807d00fe058c8ad8543170614fc29e853b053a0fa405d844709320f6c09f82eb1ffe17ec63042eba2c62fa4175444780461a940cf820702e205bc54b82b3088e2fa42ec88531035058e14e87f107d201f407480bb0442058c24f842b033e08340b88be905c21a9416487a91845111e35285c508f611bc95583350d06200a0b1c7f102c606341c4807d0442042442d80be85d71a942e282eb1c1a389c71784471c3517163528e230b8a0cd242dcb7d0156007c42a4163853a1fc41f480e9017608840cf84a905c205bc0f581710d4a216c23d816290b71a94429c99305d64aaa40dca190d1a295a3f8c0e9001909be1378cd881d31fc408687f100fe03a403e822102a213423f8c0e909130544110889103390f062af855d1c8909be1e08ca5077e38320f7c81b156103a605d80e9093e065c00f8b290dca05540a3886702ae063c110829d04de214c06b81ef06420cb45d5829706d22b142448abd0d1e13fc9b3939683df088414e832117560a5c1b481ef157a14a4385c1d1140509be0748197003e2ca483880bb093e1b940aa814710ce055c24c818f04420a7422480d710aa0e24137832d17560da4560847b0b0e24c40ed87a90e16230c5eb426f8dca295c294800f04de1ea43f8485381d2065c00f8b290176127c37281550932063c110829d114e28ac51d844901ae21541c4832d17560da442d85871262076c5aa87df0e16214a42dc2eb16d1213e10785ac84df44d4808826f0d7a13c241acad308be2b3a331d38114491226877910081d3007c11080e90912011445b80c52286198a40dccab157d198e05d80e909120c9c331472b97362b12331c221003e011445b80a1018a06740b6908f1ff21d0c89d829d071e14ec29f8b25075611e439f83410cc627e45278a5914a229349ab872b0b2611941998e668cc731b450983510775167e13c8d108aab09cc3eb8b4e89eb281c50289fe891303a45b843c187820f541de8c9881d30c9c07441ef817e049c5cf40e9853a0fa40748491032202ec190832d03de456c29f84890e2e198c0b186df0e7e1bfc7ff847a8913007c084886b0a3907be1968321003e03a424881910176) (ReplayFast.packedGroup 6 0x166484c8f94889b06540c7896a881f2554207443b80c22682212cc8518f233a48da8ce687771be42ab42178db61b642098216835f08240d7888487730a74434407180e224b21d6c56b09b90e864998a4f00e627e2158c03f033d0a9640788028287012c00b851e810300fc0a180808537140c5414143831a050a126cae108f1079e29f853b236505ae0f4866313a9056e8908855211d05260868576824b1c745a9409b802e007c0a4886700c60894025809b003606c462b861f096a127c250851706460bbc092917d1a7a202c0568272824b1f0c0f3409b9416026c1b48017053a04940ad87c3049a295c0b590ad094a0a6c19185ad02950a6e025829d065e192c34986990b72388c21d846482d7052400f816b094205cc3dd8a2a849b052424f84a3215a11340f3415b803e005c0a4806306d20a5c112815b093e128c347824d05360c8c34f866505490a6e0259120849b05d43a4415b80c60a5c112804b049a1284347815a849b007c00b814910ce026c0318369052e089402584a502d60a6c0adc27314f50496031829725fe0494139804b14f50496380829725fe4444382801f002e052443382250f860494675815b0946079a0adc15b03cf28ac52b415b80c60a5c00e8017053a1f9c0ad81d10b060c8c126415b82b629a2092c09b00c6079c25184a10249079e14e862921fa0c8c464814b82d238d2092c547053a12947e286410499026e0318369052e007c00b8225024a219c24c84951416315c347809b003609cc835843b0849018e0ae81e7021a007c112814b00c62eda0a5c1e7052e089411c805700b606cc9dc814a83cf005c00f8149044a079c061874883cf005c00f814910ce08944218bdf017d052e0258c27065d007600e8a24824328f43888a3e823f245c5014113853a28f2064c1df01c1018e0258017092a08947bf832f0e36300c3348b4507c2058443380630942032408981750d3d00760f384990946047c00e810d0f86280a00ec1e70946127c00b829d003a052409080cb0186007c37291430b8e242c1dc4121844a007c3a4411f80960a749a684cb0e364efc4df83e0803b005c025829d003a058419485ad269a18f200ec1e70946089400e8139023e0484091814b01d60a5c112810709120d0414883bb21e2472460282b083cf005c025829d03ce05d42d68329074218540b08bcf03750e860f38175003e08940a483a10192074c00592708743079c0a48175003e005c112874883cf005c236815b8096021c02d8280802f005c5128017052e0e84272829d0026010c01f8047142e056c4e58357197a30d40f343a1802e280a14dc20704d24bfc5cc829b05a20bbc23c41ef8e52037a0f3c26d04e5005e01f8043002600440f78017052e079c394827283cf0da41128fd9121d005e0f7803f0086089400b83ad007e0a5c0f790f1009629ec0e84017802e004c008804b074219a433a81e6884b109453944e5802e004c00886c0874300fc14b81ef21e2012c14e83a10b5a447c0e843a1807e010c0f78369002208941d08b4509ca3f648e444e589361a7a1d0c043007e4ce20f7c043007e4ce4021829700260a740f785ad186a06b419483230d364ee413682a584e6012c53d8c6714ad07be01f8043002e004c008804b03de079c87d824d169e010c14b8013002246ec139424d80960a740b48d3d1c6907be01f8043052e00440258323277209140e8855514f5079e360832e82eb012c14e810d021204440ba925d16ca0e8497185ad035a30d40438569007e079c1948323052e11e4292889083cf05d45b2829d0b5a4b8c2b4860482eb012c12688c30f321b540ba90fb06462fec6ea4175849a1b5402584e517f6079c0f782b9049a007c08887990212012c14e93b902ea19b4103894d0ad21904575927b05f60a94470494d8f3218140f3c1ef05721e640888109021a012c34d894d07c24ee433682070e7e1aa424a81e6929b012c272824d0daa2fea272c1ef05721e64461804b022204246ea869b182228ac09c86a90cda305497882a683df1e640f7832912a107be81186d5049a0424086829d052e139452885d9191211440f74905948a2f8c4fc48c3853a22dc2d648bba6e229ca45bc30512a11b56086804b1892316a126c04b1892043421b86d5049a012c14e88b68dab142c0258c490da922e621b853926f122de93d8c3507fd1ee69bc8d3d1ba90936920810908aa4434088810d053a16b40d692ed0ad21ee401f824d06520c8c868847911231cfc1398a568f73012c043810908aa044411c810d0096312421e829d035a4e3c2d6870124824cec886851703820934194832321a211e41a1424d8212115414e824d0b5911163dc844490d7010c02580cb02c121a6044800c90c3253405889e690b7110c4aa848e90a7005400e808490730c9c044481b85ea091a3c3c2531aa51dd657a80e315251d6e7658a8f040e4ee209dc2f50275038602580e08ea7011c2fd474384da09a42df8f368e5316fc136468f9e7e404c259446588ca29a209ac1350005198e3318cfb1875198e6bb8d2703963ae22fdc56b071d17ce38987f315961cba2ebc04b053a32322e2cc1508f206cc35d8339068d162e21886e48acf028486845538196039610e80e488cb11945394543994a060c6b4446588ca29fa29ac06302f9144e17684788a0319ec259867b054d))) (q (q (ReplayFast.packedGroup 6 0xde43ef82150356038a11ac7f71b4106ae3ba8ac715260d8c7e181650ebd038e57b8a9515920d94071823502ca06aa0fdc29d03f62c120d5c75f20ad06a653480170136007c14b8225053a069c547811307520de43ef81a9035607ec5808add0a1643ba0fdc29d052e026c00b8a69044a2a3c089801f07520de43ef804b18a607ec63685ad0336148c58441fb803e0a74083826d1732153461a8f431d0e07442fc854282270a74644810d018a4d24267872903f6213a00bc11314ce0a745358a6508b638a40898a67053a29ac532845b06be0a5c00b81690889005e14e85cd0226299c5358a6508b60ca452b864b002d0d7e14e85ad06521a6c00b8a568227026c14b829d02260d7c22f830b186a480c267430b821a0da414b82251bca4d2413a82111b5e0c2c3e9865e88bf0a7417d435f853a0bec644428385e62a3a089c29d05f638a2083c04b0026008c93d80a10e91026e08381130136096c14b828283c30784280428386be28cc5018a0d14820a0c2e4870f0eee201c300845f1449059e2e38e28820f0a5c04d825b053a041c2868515196e059a2dbcda904ea377a083c369052e1b8c4178b770137280c519825f021a1f1c083801d06d20a5c112804b053a14a49a68329064601f451281130b6e0f4434d809b1ac6060c4b645b788be16dc71445d79ac600cc64e41619bca356c2eb8aaa81cb1f7c3d48a69144a0d5c9ab4017914e26ac00f8369052e0894025829d0246005c43381610fce039403e477992fa261c4d189ad12c21de44cd416d98e605b465347e7844a1f9a04dc2250e7e026c0a14445913a172c1eb8a6d14ce27fc5238445185124de23c873e9067447c3348a7a81cb030c0e981731065026e15c8175003e0a5c112829d06461a6c072809b0196030c0ef85d3126e229c3728fdd1bde2bf4584835914d1039615c873f01ca24de08385c4861b0c3411a825892673ec417049298082270206cc0d90dc5242e17681bc9173046430891ec913b22742038e268edb046c166917b0ed9227644e8efe916f0f2c0c18540913b101c70d402b8aca00aa010c2090041134e1df84d290bb05d494842f18e0a0bc241ac05d10b90aae0db82aa8fdb05d404446af83b21aba3c8c53b13311d5615c89c884874cdc12146b395e64d5a354c2b914c119c64368936831300f40c445d38086242a2c2c5650ba5156e2be889c8a07007c4ba44c781963e5c3df855b0879105e31c826c87ef307450940b7816e27546128928814f0ff405383f68807106420b84031e111306025829724f90afe47282be83f31c3c0fc43a9853a0bec043810d052e0ea41d18a6887530a7417d810d052e021c19a83a398e210da19ac75514fd0c461d18311010e012c0ba810d066a49ec14e82fb087a05e433486a524fe0ea42a28c18866b0434188808707460a7417d85030cd205d4025927b066a131c73a83a90a8a2e4a19ac43d09261a92188c3a306220e9487d4311853a0cd4043804b18a605d40868297098220d4188893289830bec5348a25063222e2043c3a30082012c04383a30982012c2ad84c489830e8c33a86710b0a49543348705053a0bec1c4804102ea012c07c8225271e49ec9c4808517521ccc14b810d15aa08e499a86a9098212643bf44c18fbe0cd417d82df173e13049ca87908d53010424b877e8b0b1be440d44c18e0a1bfc21585c2810f05e404343f1898613042c283a887470a5c14e804b18a60fc41d1830523aa05d407c88b7066a1acc18c82810e660104382937f20390fc6025829d18a60e8c1828a250632254419a43a3821a0a741d187a902ea012c1f88dd517fe44821f8c29d07461ea414b804b02ea0ca418e9121228a1f0c0b483f11ca10e8e1d1804b12a217b68908dd487470ae408883a3053a4b7417d43a385720894025829d02ea1f7c2eb810d02121aa41d185ed14f60d5c6ad45ed82120a5c38d82b9044a0a744a8832300fa30021d1d1211b0a1f0c0b4439f8fda2caa017c02f019e33da092c4530bda113c1cf83a305ce15f4092829e938f145c296425595820c3c550418784aa1a0c0c38f66929b028c00f803d1766253442281dc9383016404249b3808202124d4c20f0019269614c83212289147e0ba851e932700f45c0494da65645ac02a805703b919be2a3801f0cde44ac17282b4926737346ec83c51ba11e465ab8e3a80cf019c3c844619286118455a492d83d22752488c255275107c60f88a6c91cf317c43286fb0e060a7a461c21b033e0684425804b003e00f44b79258914302941498729041d2216227829308a121565d38dcc857f0b7415f481b844a0daa407cc0114ad200e5178c008223043408881090fcf026c0a147b19bca34240e78e24858b009c4ea424d858a09323c0c10d04e51b6e1648ac08db317e46ed46d58496151c18446c184da0e1a359c311063228720fcc5dd0b9207e234cc9010c71084637f86f90422206a178c6f905e21fba347c71b06461ec2158c203041a0ac2332c20d123e217c01e908e8cc72b5425f463d8f46388a314c1c913a9187e182800c800b073400242cb8596239a2ccc175274515de02c920c82630d9c05f412d80b208b401e91eb021a41040c881990a4a04c409680be81c3038461f4085810a012c043455783060f2c488452591423ed228fd3e30f01140e08486b289cb10b47bd44b58aba) (ReplayFast.packedGroup 6 0xc9c18e836722420b7c37286e70e9a0794240889e813315ac13840838a3e00343688e2b01060f4471c40838da2020c6b68e2b0ad63dec2008b8d1c3e0cac63e85ad09f216ac6d18e110af602646dc897598de0bfa195c32b1c72060c4d3496d890e113a368c51f1951020e5c68157010632a45c6815d093238ac41e8e3f1c72387c7228e3107a213646f886e50da20d5489a8b028107011400c882901050c369e2904f06191e5610f8794909b00e401a8c7284cf1534103820d10860c2413383468c8f007c32386591099258e78c86cd1e35257600f8bf092ab0a6429c484783fe211a174c01f05d215f41ef425184a2368a4a5c6f70689117e111816f24450d962b9845e84a7094c1b241ed8096007c0b88f5d1ffe067c02d88f103d924e64c689770b96264249ac02918c924be2d780888a87007c37f85431255249e2528443170903de02e80f6924b0c74613491b8a5203048be445780aa115a363cfb50fee1b1c81f4913803e4b445fa83eb11fb4b44261820d0fc9235e4ca8ae89177007c57242858a2a0a12211c4bf2241034602180d111f9106621184191c4922e621c853926e1043e493810f12b911862308aaa914339d499546178c32185c17f489d862618dc442c0a122090c7e03c829e85bb055c0d08657053a214c16e83bb169a0c7c358488381f20ed423687c72316013411a48618f8605aa42bc51f001920be91e800c856b146430e821f0e2e0dac41782d3216e0ad242ac1512241214600f884c90930434006414f84fe053c42845c3831e063400644598b86255210cc459043120ae49d8a6908d629fa3fbc057207d102e0b7840a8fcf093439f47d78ad2104c2ac47d3844644ea360c49d08711abe05a89d481a303440c781950891189e02b80550d5d131e0868bb286232b5488c42a7807215948d3421d82a2212a012c305053a012c30f8175021a49ec14b8025062208748ad841b0a7a1b04232421d852e0c44084810d02ea08743e9808500ae016c11c82a70966189c40584c68fa7012c93d8175007e188462d8269098f0e1c5394311809649ec08680591632116c8dd804109ae316c45d4025852e187c0258311163201040124311860a187c14b804b24f64e3c084810d02ea007c10e841b062243441c38517098e14ac38286fb040e0c04353815e804b012c93d810d2112116c2a280248f534e647d34795836607923bec03d03ae0f8a3bac03d163d002e00591c88ebf01844e7407780ee09ca3adc69b0b591d261ab88cc8e6f106c6e846e18dc2340239ac8551bf9106e20d8d968dc739041288da08dc334441288cfc8db325fc53b885712711a76147937e8cbf00fc58c463b8e2a1ad419b4623803e3e9c10988d68c23016c9064601944a24bc2358a3c8b6f012c14f459b94224c3a2a1c6ff133d135e17d829d0a41109e292932e845f109c26b84270b760a2c901822e89af1a74168820f12ce1adc168812305e223fc4b38be109a1109e168812305e20d9c26b8369084d135e17780a90c72414414481ef0c121bba1a4c607069108be168822f11420c8c1b387e7182a2ee414f44279e8623fc30388c88817086c42442cd82de135a03ec04100f903ee16684270d9a03ea0e2c12300860b440e240bd817a3c042058f188a47443429c888489db179488684ec8a1b10b45c04501851e421a163c04717390aee68a8df104f23912089c2bb058e355a058c16907b602c43ca811310c107be14981ee88eb278c8d1896288bf12c422f4473823204da22fd17722a10f160868dcd1ba2340422f83c50ac203e436c847488bf05d46ec445ba1e2313a041c175010511163368b0e880b35ac13a8d54876b16dc6ff439f81de11421b2c04d073e19f41b243b386ce166a1cfc3d511050d9639a836486f3251c039807512350cce13a8333126a25ec03789fc86cb094c3704363830600cc45c435f879a094c5af43359e2a39547328f1311a63ab2185ccc319e21b3467741299dc21b3477140fb81f614dc0944263809614820fdcf990357043429241a9a7460eca0b0d3a3050104ee3118924822716444a5410786ce3f6400b40fb8ac618ec82a882a80ef404429c8b751225001e07d80310e6e1cf403b80071f45039636685630b6a11cc3fe80e39eae1df4308826280fb016c042405f8856162200bc0e300be0a7407280170652041a00bc0e501c6017c00b809b06d20a5c112804b053a044c1918a5702760424088807d19a504ee9a490f10eb629ec66c411381ca038c02f829d020f05a471340e5802e017c14e833481c7017c00b829d066a0d7a02fc0170136007c1b48297044a0a740728113020e30d4071805f099e0f443e34107803e012c14e93491d0e4d5c6368279020e09b42a7872911ba09bc236853d01be10147bd84311752465c635839e822704341d48c8881cb089414b8369003e039487880170136012c14e8273021a1f1c03a8c531c52381418583b5075a37da072c29d020e1f5c394813a81c7007c14e81d10a5230d402fc10704d9005e534801701360a5c14e805f063a0c8c2d680e319120c2c71440e3853a16b400f804b07522aac1bc87df01ca0d5c8788b9680bf29a400b809b003e0da414b8225009606a40fd820700be43c410891450fae131484083790a52448445f837506522c24070835d02c1017e00f804b053a044c02f83a918a6)) (q (ReplayFast.packedGroup 6 0x39c9448d5a818b0a5c191829d0b5a0c840628c6d04af4d3429441a9821a0222062c32106460bcc17a90f1266614a203ac92100ea253a043c13309f6072c4964019818a00640d484a3093a356c04381e900fa37a46f28bd11bd6274c4f14087821a06a424e84970946021c06280190082007c0fd807d0a4a1dfc9818089138e00a4458887f034e095c3b38de51e461f746f78de11bd237ac35686c9076e2bd457c8adb06c20e9a12bc07d04ae37920d4c087018a005c03e80c50032379478291c51bc237c46f483b7160e19f46f64087818a00640d48de5010e2f1c78241a98352127c25186e5018a006447284990082007c4d9801b00b601643bf8bd3146a290c51c8a2907263aa475386cb1d4506a603e8041018a006410e856d092e12740d4808500b22f4c9cb8de88353007c3bf801b003e44741f884bf0cc6080437f90b51812099c16c418988a2243422a40c58082007c0d482bf057a1c1437d8701018a0e240c48085003601544148c65021a25341674189803e06a415f82bd018a0e242b586fb0e0a010424c821d010a04342928427105224d404440c580821394413886d10520314254848b090603bc5f440c589ca20a47bd8705008212644fb80c5024616040c442bd83520afc020801f057a456c29e807d003e113c3df8bc31f822ecc01487e2857b0104218842d10520af42278ae5095212140929162857f06a42b684e510524832062cfff17ea031445041a9857e14f41c483f51bca112c0d4846487eb01041f5c29d06550afe020838f057e0f9c215801f0a3e01f4042873900ae1794818886d121a4a2c6f583eb25b621546f443eba5a613fc2f742bf808220a404242bd90520b9c7b088cf207d08e62ec82728463007c81c80a103a60764118802d11c60a2409c421d85c2239435286da83772f2c2a441a9821a1304139416184e61e4a0a9cd5b1b960af46de414d9bda03a62cf8e408163016c22b407b84460dac37d86f90b5e2a6400f80b101d201ec0d4814c80f701ec00f82230162054c0a680e9003608e40e98822829b01ec90680b081d3004c3ba40b1844616bc54c80b1029a03a41118a9902c227d40b090b902a5058605880e90b5e2a6402585ad043a06ec0b0421d8162088c54c8b2f108e067c33d878b258a054a0ddc0e904460dac37c8a9902a212640a98fff0f2503a605882230b5e2a64074814d802205340a9821d007e011c7e381ba843b068459788470b5a01043c593970502420c39b83c30e6905360a6884a81d3012c2d782bf04460dac37d86f91532007c07481a90f8502c610e80b0857f112c64441a98096006c43785ad00b207b49cb93ad1e0a1cda074c2230b5e012c00f81a901d20fd47828c888353088c1b586fb0b5e012c00f8c8904e63c148288f6107d62e0a0a9ca990b5e00346ea80b104460dac37c804b03da23c488285ad03524e8c841803f24ee18040a941a98b5a491a0a9caed11d23c42058c1a902a616bc54c804b0b5a003475d88f10162441469341a982a6088c1b586f9153207b49cb86e108f600340a9822306d61be40d4869d007e0afc35786d08d3b1a7416446e1953216bc2d68223028a055c0d0845f17a620c44599145050e206c15b41538f324dd4534804b11e22a642d785ad0f32088c317829f06aa44140a9881b049e1f9c3c5889d0f864e5c37082790dc5206e111836b0dee0d1c3f3c157108d1e663178798857f2a642d785ad0c5e0afc3cccaab16121cce1ad89e2857f239458341ed82e207b426241a98b5e2a642d682bf007e2c1c47284a303510afe111836b0df2410c2d78a990b5a18bc02581a1108e23c44a5873313b20fdc5e9902f141e0afa399c1a1003e212c01e88228e3f356c5bc8c010792377a368c04b1e824c4c42981a08d9f233c597425387aa094a12bc04b04ae16da0d4c04b010a01642d68bd303522892357cfb91382423234ec22308be2cbc5174195831e065420b40b381661aba309d15b001914c634e83f288bb117449188628a1b052400644878baa15fc59283798fda0032038c94706f201c44b843379fde0cda1d6c29d137d001600286cf0a610b3e2788ef1059d0cae2f293ac855b0ae43f382c8823f26ac7158d631c5237943098e2081370ae44544099808a1432029c05301072e34022856b090e25b47b0855b09f2007c19540538132020c02986d1053a1d8a029cde50032020c0228053075a16b44d486f7023e026c40d411f853e4f041564053907a020c022829d0c12014c08f808b036623ea08fc6e5112a047a029c299053a20f4372856b1ef62e348a9871f0b5627c419b8fef0372014c17082df063a232a029c49902ba014c86e471f8ad60ca438f914f05c11b464df8f0501f21cca240c6cb1d5d0cae5e780ee8107147c041800c855b484c045870281070cac240851f010615ac7bd883d008a1b9436880c702ba1e6413884cf17ee0ab4427854b0b551e667148de50d9a29bc49e807319391b462408045011638a46f284cf0d9a2a0a240c51f053a0eb42d6832926a10cae28f832b053a16b4194800c865715ac7bd832b02ba126428f883d008a1b9486e808b00a609c49f287a30a521f1c5a586e686570cac1948856855b02845fb808b055a083a195c56b0b5a16ac2bd89750ad616ac2bd8b8d09f225b42d688570f32147c41e87a305fe14a43e383d10952) (q (ReplayFast.packedGroup 6 0x42dc43c814303a605440a480a4835b4c341974177803e030c04e85d302ba050c0a88177114e19b40c4822f099e34f4711418990120e7a0bbc01f008607640ef90b7018621e404e85d302ba08340a181d302a205240bb88090e364ee434a839f1c460624052c56b003e219c07780f704e202940d64189a4de2aaa0bbc32f158243ec8ec8e228187050c0ec81d302a205240ae801f03be010c05f80c3065e05ec0b982f305ee05dc1778303018e028c05081890416229c42083348417028c021845d04162104110420b945613348be87e508a226fc63b41898312082c5aa93831455082e42089bd03a21f941054189a692229c50b40c383b2074c05f814302a205240ef90b7003e202438d80c318621a7c9df87eb0ebe14d40c4801d17460d849a484cb1c45030e06184990e3620240a181d903a605440ef90b702ba010c186439f845e2bfa186c56b0876052400f80831ef60074138800b018e1fbc3bf81ad06720a6478288a7171e2aaa0d6c703171e2aac51584cb14f604f609e823481871c6c40481d903a602fc0a181510292077c85b815d003e010c25281eb035a030c06380a3014224049df84b90b1a10ec938839f018a110c45380231282262c54d8aa7142e2a24107c06f061906b638d880903b2074c05f814302a205240ef90b702ba007c0218c410ba6210c0309271003a11f434a81ad0a9e24ac4c48926835b007425281eb0e36083c30381ad091e110c99d910d08960e9a221c6071e0a229c2678a4e841f12940f5801f124e083c22a84430e061af4439846488fb07640e98151029249c40ae81df094a07ac85b801f00864acc618869f0312249c1a2908520222e8c38184659e0a0e9e4538102828707640e981510292077c85b815d003e010c251849b074e02fc23e88090e36192c320864f0d263d0400e84831882174c030869b003e0624236846502863c140b14483803e006c05180a1120213cc5c38101097e1d2c7f7890e88fb007c197817b02e60bcc17b81770606031c05180a1123634f422e8e22874f126c25181d903a605440a481df216e057400f8043041a027443c80ef10ce174c07b877f24e211f41978855144a07442d693d313e241d430383a720c511f60ec81d302a20524251801f013a174c938804303be42dc433887901de03dc38d846502860a7a232c6930d36007c1cb85b9086603140b14361967e31ac44641458436051402588c311cd0a4e10482930fde0d82161c36f0abe4352072c2c301c9115e13c8628886b110429b87248807305c25e4257803e095a043c0af010d07be2f288ba814b02940f740bd880602f2213c10d084d0d7e01a835e8507081c14142178096085a0d7c207035d02ae2dc80aa881304347dd40238026008a1fbc01d10710086021802087eb00749474063853a018a1f8d111036618941a043b78a8e1e421d3c53b0cdd0e4e316875487031a946114377877216b21b0c489017d0c26633864285eb2bbc5134217840619920d8c569042d06be0d881ae8103007c04042519bba0944721424b803a0222087c10f113e11ac969422d845a151c125854d0c3a2cca173c027091a27aa0fac30905bd06e600f8f0507ce2eb40dc853b071210d40fa870120fe13c493c88c083eb0f9c7a293b1041207d20dcc3e7037214445c3838b08650af68b1800c84af1fcc3228bf8820f03543e140f3905e0fcc0798607020e2f2408380f30c0e179c2f190890e6d041e0798607057a28c460f84a30c8e041c4708a1481e7135c2f2825708aa03cc14e83770019095e14e8256857f2efc34442bd90ae1a942b6861284af4f8c006423181424c0a011c02301421c0a112c03d110a189c1184221a4b214a20fcc5bb0b7e083a0c6cccb07ed059e30387d6829705d43ec41438cce168463441398c1e12c423e412b909a325c0188d04824b06343fb402d81de00b440a8f6082231efc1d441078ada187442840cba0ea1a6c00640c58896314429040638bce179495b401d853a00742d68124803b012c06281a9002e03ac14b801d044a0a74191832904ce295c03181111406012c14e810708ca032c4ea81d126ae20cc1ad8797150504460d6869b126d041e9a4869b1355018e00b80eb0652012c062801d044a0a7409c814310d6018c2328a7b1c450316083812b06520c8c062804b0fda4e3c00b80eb003e0da400e822514ae04443aa814b0d2629ec2dc8b4710f5052e19483230222300451787548257012c08387ed024b0074025911f053a052a062c04b020e1fb400b8369003a0a741738ef7024a17a403e9163018a05a420480c9886e29ca062c01f10f50076025801d052e005c29c80eb0ace003c93d8106803b1e0400b80eb044a0a7400e81ad018a16b419484790d36041c0418297087e0da407c80c927ca0b9c42787c70a520ed4267803507021b9c217863281930a7407c87010dbe0d0c3e38529076a133c01a928507021b9c064873f15122abc55681f91545007614b801701d603141338c6d020e0a5c00b80eb018a099c00e822105ce04ac83882bc82570a742a982bd227e4e6c095816684430074083804b0442154c12b846d144908861108107052e005c07580c504ce012c15e8257086240c448b4221852e005c07580c504ce4d5c3e382211449095e89f92b304ad0af6324888284cf43c42c18454818b1e0406240e79426) (ReplayFast.packedGroup 6 0xc9c00a871d0642088c182804b0e1a1a2c2648a37148219540b8913b25d6214c9d187ef01774f5483a87f080ff0c9c50b832715560cb41938029002a0a6419083050096250c560862b00e601fc05d82590ed6207c343866100961a143438a9f0cba1f4c9d190f880ff01fc05dc0bb151901fe375807304b21da43bb881d1519018e01483270e3a0c84196822300fe283c83a80c7037a28bc031860a818f088c0148327065a01fc14c8321002a295c0638a0f20ea012c52b8c09003e067460088f127461e4c402877f0dfe125c13440c7841a05c45178793180101fe1968321064e295c0148223018e1e4c03f820d100501fe19680c70f260c841938a5700520a6438e8223038e01fc60040c7809600a400a82232276007c47893a30dd21dfc24990b480bb091402e8266805300a4193871d06420cb4111813f018e088c1968321064e04fc01482990e3a012c0c888f110a606343e1413f850a295c39f8c1103d61e4c630807d2275031e3e1908f227611ec9cb82ad0c0e1552014c327002a0a64190832d0446012c01488f901aa085c92c913b0b8a1cfc0e88a5680530c9c00a82990e3a0c841968223009600a4181921324f2237c045913b03de1cac39f847b08c2388a014c04b003e25bc7ce83e327461df410481b30b8a12cc39f8a57018e007c294847b0dd212b437f870501320e2422c401585320c9c190832d0446012c0088013002a09140148197032200f402081df027e0a163548a56827f00a4020804b007a065c14c871d064e0c84196828527a6181c58b8569218e0ba409f428584ae088c1968321064e1c74014804b00260a640088245032e064401e8041002a077c0de81e10c161c046078269a49a0a040f8425784ae1a220f0c5e10c15077e14c871d0f8606340de82730a9e078429c872904da037c9e98c090dea432c134880b03be27ac1ab871e84d309cc29c87ad19fa202c548418d84e60aec2a7826d05264f4c1568ac10cfa05320b0cac113f2293c48283a10b2a32ba065d20325b24f4c305402982c200a406680450446055489d8299064200441228015064e0cb47fc908f06721cac45a80cb272e0a446f440cb831a032c35481d188f614a2065cc6d13e2032c831863b050906363c9880e80530584022822302aa44ec14c83210022091400a80130e3a0c9c196804b01aa00a40e881bd0e8604041738c75141e032c0c68ccb18da07c20e8c04b02c20354022822302aa44ec14c83210022091400a8327065a1aa460d8a1708f627c40e841618446055489d829906421c74193832d009601241c5838d04d20c1c09fc015002600449e989f106e2181c8a6826d05661ad4139816107fa03142278cd3027d09a60aa8049071a00540098299064e0c84196826927a627c4136865b05662242134c15500920e2c111913b05320c84193832d053642e4008824500261474463826904e60584385429b85320c84008824502aa01241c5832703d20a6a183c2570c150a6e14d855513962ff44f0429b93aa29cc359829b17fa37aa0e3c4b3038e105a173c5191f3a054462a42d585321c741908223134a0a0c7ce8374811f0fdc047414585a604ba07bc10d007a43e461b40d3821a2212040c0f7007a48f40ba80d5043e07ec069919d11b6217c14f8d331f6a02040b781711532408c464814520c6306a07bd23d18b605d422583f905ce15a4042805700b2015416a80f70d36225a07bc01f0dde4b5c07b86a3063a0da41b3824c85ab0fe416a81751f6a0b9c2b48599003e0c1c377873122fa388a183c2d502ea1f8c173869b0ca6190455882b31e710b562d682e707f21a6c3298ab105aa0c1c51642d58c82192c32986910d2e1a6c2b4801f247a0c940b78301188e15fc02c908b051a310c1cb840b0d7e1ae428e82d4860f2b341838dd088871b3c57542e788860b9c0ab87ec85cf110c1fc923d02ea113418e8329119211743f183b305be0adc0d98ba1084e1384173445d88860c9c226c2e10887110c1fc923d02ea11743f183b3089a1d8463d81b3094a3e344538ab088bb110c0cb844d93562ac2221cc2115610fe601e8c8914e50e9e50184cb0f850e7e050826925fe2ee49f9434f899e334c52b432b8656149a1a5c34b14120d3c4fe4361812640e20d4ca9903510cd624683f910150cae157806318290c3687884ec860706ac88242f781264372178c91d08d626da110c7c3245214a2058c53925fe02c2107c60106561d8a105c795012642b20efc515156107667148d091b5e389471582611ea220ea0e9c21f036a23d404981e48287192c389851b028506b6025844c82ef192c7d3877b0f51050e61886dc81ef1bbc3db40c39386295a052c71912ae4712049c1d903be42dc0ae801f03a6054402181490286030c04e887901de219c2e980f7012602949a48a17114e388c33684ca814b1d8c2308f0503a22d5438e81ad05e21a7a049c01f0186010c0ec81df216e219c077815d02ee11840bb801f018602742e9804303b2077c85b886701de21e40ae8143014a28ac1788651012612647828ad70e3a181c26885290f45024e515866d01261292052c58d003e030c04e85d3008607640ef90b710ce03bc43c815d03a605440a481ad101202949388a25134e2a4c4a48af5041e2b1a052c71b02ba062434a80c3041a007c04e85d32772202402181d903be))))) (q (q (q (ReplayFast.packedGroup 6 0x9c428f801f007e064c0428bc307c601540a593d30b5616b4083857b0c1218ec0ca8b9311ed06c603b800c832b20dc228826282b3088c03b9025020f15a40ab905b0c2e196a03bc69b0b5a005403b40a78a52480c3e1407f863a229203bc69b0ad216ac2bd857d0372124c25f91210d3615a42d58077032a15f43f6807f24e21d6c14e80a7020e2992053c1b90d3615a42d593d3003e15e40d8850b00ee056405382d3053a182419b8403086e18f42948299019506e603b819502b2029c16b869b0ad216ac2be857b27a6007c03f84a70b5a0bfc14e81b910c2035421980a309d20ffa0dcd121257a0c4421991db087901de34d87ed02b201dc2d6829d122a447c2b74077832a029c169869b0ad216ac2be87ed0b5a0a740dc816d00ee1b0403841b98ad21a6c03f85ad053a16ac2be857b0462125c2118528832b029c16b869b0ad216ac2be857b0802065424b913f093a12fc8908860832b056434d85690b5615ec03f85ad08020a7406a82ff10160e74246418d8872127421b41598eb60a7405382d30d3615a42d5857d0af6151c3f693d3003e2bac2918209041a0d0499982211a1d029e34d85ad0d3615a42d58a0f0af215f42bd93d300c60b94197930d044229a203fc0a702b21a6c28c801f141e302403f905a814f056434d8569031a169c00f869b00fe029c604418d843e056434d857f065e082c85b91f72256090c0498c5482b31a6c2b482d3003e4f4c2d5857b0afa15e43ad81590362124c28784bf043e0c742a582991fde051c080415982b21a6c2b485ab05ae07a462a852d22862c4410f81d317dd05663f6869b0ad216ac16b851702b206bc61e4177880a356a095cc4b13da2cfc03384628137176c04d40a7a16a084a04dc7110c05018e04d857f00c6007c0c690750bc2029a031c09b0afe0a740bb883500c61754592886880c7018c14e812b11320352095c09b18fa15ac863829d025602fc111836710d104ae5ee8715013631f42b5860727a62c9c095830d09da114c50d90830cea02aa095c065066a071a031c09b0afe1b1403193d318fa41d441a856b1126209424381950256086c05f81b916763cf444781c7876229ca0dcc4011e7a202a095c56b053a17d4044812b110e24540dc84671f7906e664b86d7194d06560ee86e48137181c0ca800d002a06e40ca809b02ee1b9441e927107761b9400682e513e20a7414c8367038e073c0e8832f19d6309c33b41d1863a07d20e7c89923c1071e2be89f10412027454b82f7124a0cbc46882de837306540bb93d3003e33fc03f419581361c540bb93d3053a007c478851f007a4eb40ca856900fe06c41b8863b04ba10cc7cc4195a41a015414e88f10112007c01e88450dca077444c932e82ef05dc053895c82ef168c138409b832a181c04d80a70b5e0dda053c01f0ef607f204dc89912ba4f4c5ee87150aa2065414e801f0c0e05dc053800d11e2214c044809b07fa0b744058ab0814f4f4c38a8551003e03cc3a9851f0ad624cc27c82c90342029c41086f0832b007c3038bed032a147c27c8b8e832b0a74942818f802a02220c6c63f20e905de2a3854d0a7e08144f8402d980a00b20b8cb0906f626ea0b3c22b1b81058604981ad01c1051e34c8728827f09343f8413d84220a0c9998321064e2af4453847a818f07a416240bb8372043a03fc60902cd019e1ad88cc80c7007c28c8176805b330475883d517b1005601481510446012c0c7896b032e0c9c38e8321065a018c1398015094600b40338607162e41d486384a10afa12349388a6480cf3d04251827313aa0a640b08067190e11b44ff834d14c5019e25189d50942019c4758cbd039e4d9c5fe406793fe31ac537402d85320c9c190832d048e0b5450740158052054419382230096063c4b5806304e627540cb8321065a00b405d80151d960b5403392c11581019e1378a6d14de0d6c5a14015864e005401481510446012c0c7896b00c609cc01680bb065a0c8438e8299032e01fc00f8161018e3d0c87e812311fe07ac35d90e10e56179499f8066818f28ac5aa8a3f13fe19f41ea8a85199100b6014818f032e0c9c00a829906420cb4111804b003e27c480d86071e86295c18488a70f261e8c0a38931005902ee193802902a2088c025818f12d6018c139819705321c74190832d018e058405d8ba10dca43f424f8a2b194a2d544fd83cb13fd031e190871d17d6182a05dc16101762d5455b88ff03d64f5c2f28d24817728fc5fe92a7141101fe2a2853d0a9a091c2818f4302c23da44e2406380520a6438e832d032a4f4c0f0402985321c741938321044600a403f858d018e018c30593990bc24934979406380fe018c14c8223027a067405d8528827b088c19083270052031c03f858d00c6005438e832d00960f8c3058ba3273214a413984cf0bc60d0c18181d7079e188c49f40bb8b1a0cb4111817103220a0c636939680ff00a41938321065a088c03f80bb018e1fc483a857d19a62dfc28f83ae817702ec03f806300520c9c14c871d06420cb411180c70fe24f4c80d8607162e4b94135813c818f012c0de8a2f10a6423a05dca25064228741968a3f0cc2031c40c878300fe00a400a832104460c1402580bb027e0a840de90f310a644ec51b413f980201fa05dc04b23ba05c489d8853274606f405d40c7865a28fc03f80290c56) (ReplayFast.packedGroup 6 0x2141d9836700aa0174336824d0bd6004a02ecde51c520c7419482d30e9a38ac36f867d0d9a2d02002ce2300fa00a428f8e051ac60014713807d1c0a388c1de866d002619e419181eb072a3882009ce27040207d4560856d0c3a38842c8814f0cb612c43448ab8800b379428f8e27077a0b4c715867d0f8a00140098e208053147c4948737057201044d58cd30ada18740a78369010a0d9c02a824c804706ac92540019bee084c0088df70052008c7108001193a38a40838e2b1bca1b344d585630ad60a6403a89bf0b4e4b5c711857b042e009c222402980463884000810700a6322424880c6804700040838e2908ee38ac64e80291bc9000664e85d704fe4d241438daf000201ac0118e2100ba0ae4714806d03ce3dec2008431085a38942838e1280db4abc2b6849d1c4a13942758e1280d736bc1148e291ac634249b8826101221dbc39d80231c420dcc08d872700d6013c05c8e0507de3f3c24e92ae80470ae40978497255d00069a482871b5e08a464e8e291ac6175c13f805d027a342413080910ede1d3c0008e2100da008c08a81191b82242c24881d880471d3c011872680db4d2464e836f1c0a3f3c2488e231b820fbc0c18472804701b4011813680031d3c64e837302361c9c0368000827b36bc7148e270aba04f4218842d1c4a384c4098f570ffa1f847b6413d9c4e388c89f80ad9bca32746b181831c5238ac014867d000a004a02ec287099d009e1b483670f9e0a2418e80a8804712441f7401389223892008cdf7040a008c009934916b6004c9a480ad004e00448dd40278426004c9a48211015a037c1cc801f071e4b6c09e8497093a388c37480270872461489a91f900ba0c8445f40df8bee1ca41b480de827b084c0568013269208441cc801f1c461ba41b383690d3e04f2056c21300264d2400d824505e60d9c31c4013820e15ac7148de50372004c05080ad071e10e424881e1005238aa0dcc1b9042607e4136421390ae2f22011c2050046084c0838bc884274d448788e291bca327471586cd0ac60b844d58029088a085c71140299ac638843b68e22804708146fb8029020e38a46f2821300461b3471540238052041c4d584cf0046014c1b38369063a2a0c6f28e290dbe1ac488d8d6308ae3422011c4cf1c46296c11089bf0cda16dc01188408443018c52742139bca38a408389ab1c56388c36685630426085e6b183631b81084e65888d3196500a69a4802902070bb41b38369157900a6014934921e2133c711810327320da45f28bc082074d247118cd321e2084400e836705064ccc1948323157e30bc081859319c908166fb8205049600a60258029053d081628f89290e6d080671589ab22a907de24b82de83eb2b0424b867d1c5507be38e854f0c15077e4e88a99081106260c48421083e3a4a0c4cd21083a34720acc4930985035e54c837900eb0c8c03a810700461aa41948a990fda00746178159153200741948c2f0fda1a541918075020e1c6c2d185a10c0e0bfc0f7854301ad05665de8c9c80eb041c03a832905b64f0454c8189077205620c4c71b06d607fc091895120721a3c3a38b15068e11fa0acc10700ea0ca44a8818910560564139832912a2041c16d8023153210dc1d1901105160cec04489a88313041c03a83291912254454c89150112327203ac075153227440c49067001901d60c4807503122a640b087ed185e05b452b41af80de32720c4c01d12a101d603a8a990e3606244e8836b0c2a08040d790fd12ce140444b41af8e360dac0ff8a9913a23034347812324ce1fbc312854f068d0626091802315320c8c0c48f430be643f40f58615181a4b7c2a684a513421a540918349045e0a7c1ee91d31832147203acf2f0a0a0074453802313f628ac1e182eb0d2a2a6400f816118b61fb442683830f3a1f0403a829f20362ee417f8b7704e6097c48a8a4711e6297203aca99053220ac7828601134e05b421f85f106a201bc23889a90d6e0c5c03a414786b237ba011c8570652008c24c80470d2a0c8c34d8a990e36007c3a981af0b420a645dc891306ce0bfc0b08147065609cc52b8a7b145506be42b80230ad600741948499153226fc26e829f07c2058488683a71e0a077a011c857003a1a6c19483230e36007c011829906ce07d45dc839f01060cac39f8461069d008e42b801d03ee147c2b584dd25da16a41b381f5053e008c02280cf035e07920fec28b0f9d07de2b5882703eb215c00e851f0d2a0ca4191869b0ad62a6438d836704e207bc48a8c2f04e60ab40fc905083df05b452b8c110e7e29ec0f587bb098507862128ce083bf041c28f856b15324d4464483290d2a388c0f08fb103bd07866448a7b039e077e4d58a56839f007c023849917ea130c5c48c0c838f170446241b9a7a609b20d8c4cf240632220d4c01b00260212083c10700ee0de20acc0810019041e025801f00ee041c0ac81a1007a0214478882324f105660838159035206c2083c0770ad2041c2be85ab029606843488697003e0e5c320849b0b724f7433881f6820f01dc006814b00ee15a413881c7009623c428f8107003e4f4c2d683df0371071e02593ad056211520dcc5690b5615ec17f93d309c60fec405819591ae388a083c04b00ee15a40d8851f04e223c40838b2f08aa052c2d585ad0af60bfc27184d6820f012c47888530ad2)) (q (ReplayFast.packedGroup 6 0xa7448a800480570a74015830303ae0522009c013150501460268dd1140600041be829914921c7414e8011269e38a4119830d210e29e40a08c5f07ae103493c80c8809b000c713404785ae0582004c0090d8d00ee00f82be806300e4008c29d125d00260a8812502164412001c0091a1216340158c9d006238a400885f51912379401d8d630392011c3ac80fb079a2d8c1af80031c5616143d28d970a661ebc5e4806f0a821d440568e20808f00240158c9d027a00046fb8de5053238a400885f5008e1fe4400804d0fc21b3424e8e2a809b37940048d090076358c0e48c89005632740188e29002217d429780b90922127408f403b801200ec62d849f017100ee01d8028808f464425b8e0521e2365a01dcde500123224684802b193a38a400885f5079a205c3cf88011f2614bc71584a10fc10026714858d0bea04dc0048d630076374402380511b5e16d4267805c808f163409b80091ac6003401dc04327320a7404981612072237c16b8de5068e26741aa4009826e38a42c685f502660234023805f1bee00ec0048401085e384c2d98585012e3274081804c812f06ac0f784ce80130a742c68133011a011c02f8df7002207ec06a81c30012388a026c58d193a04cc046804700be37dc01d836d026e02bc00885f51b2e4d24113804d10fa08f411d84b712120d7c0b2827f04321fec1f48539022e1c9c04b8dae8013327409988b70012155c7109349135602b60a28cd280bf10c424e81fb135602b47114047811a04cc2c68047024637da023c05f0b1a374409b80110bea00ec023840116c61e743918142808f0df401e81371c520a742fa899324b20fa46d680470b09017e2c68dd11792017c6fb814b08020fa438e88ee80bf0234099829d008a10c4023805e829732742fa81370266175c00881811212365c43a85fd1c09050e298858d0295040e1f9858d1c524e6414e85e30bce4b6408181d51b5e37041a183331bc9023609b808d028637da0a5cd97083612da0a1ce25007600441c287a10fd238a420c8de50fc20734284408d9c4a050c24b858d1c4a38a414e80991c2610442d9837d000204dc00885f51c4202343fa9191096e38142ef8d96811b13647ad916107ca36bc04681ee828704dc7148011053a17d4715814b1bee02640a18e12829738ac099803b135610d20a1c6cb0b66104422085cf00021ffc391859d0cfa388a09bc137193a04f61ea8e22826f18445c84123893a0b841c0405d80ba2f141be8e29053a048a02ec05d1bed048e1f488ab083104661ea81831211017e182858d174647440d0859b0232260a02ec30506fa16345d1805f094601743508c1f150d04663418e2282270034015c02b0a3e044c08c803f0b322dca08cc1190056147c6fb81071a12358c7148e2b01f6379208cc02b02964f4c14e88f1053209b49b841138056147c6fb81070bea34247148e2b18b60a9c3cf88011f263792015c02b00730a740c7402b991200ac0008a02805700ac1be8281181e0fca015cd0900561d64015840100020a746848865016d00ae14c8d09022632245d193990bea046401c936107061e7c4008e271c5237442c2802b0a5e14cc70986c5115e165c80887370cf219fc8a290891c564bec50741198bea37dc0008e271c52157408c87ff0e46464403e8e04823338a47cd85391c25044e14c85f51a12044c01c81188227044c08cc0011b5e389c71484b50ae215d48448d9682274d841c1879f100236bc7ca8e2881cb17c43da40e385e2269a06fc153022635641608dba818f0cb4483849f0a3e068205ccd091c5210a471240919bee38a46f28e2b07d236b4476407586fa06942b28561020e3c72036d0f10e6d000e5ae800280d7163c2c98a3e80bb01746fb405f80be37dc03584a30027004c2408eb480d73acc251801280bf127c6fb40299bee00040144051821a0892027c4cf06c23222023c4cf24b23222014c0290946127c37280471c464d340a8815717f9011e51f8ead17b64e5c9a6856b27a60ba2014c4a3008e013c2fd849f033600a2027c4a318621cbc24f80299bca2904009c7ab12c500462ae8e28800300046fb8013002201dc7148de51c4600a471586cd00a2017402f82c7009d017e03b805d008e024c2fd81711752073a028c013002201dc028805d893e1b92028c013002238a46f286cd005201dc2b5836901ae005419092d711fe013e4538ac28053055c00980d70022004c03b80531912447c71140138022004c0cb824a8027379400893490026048c16882ed2356151c123828f06d21fba009c011269200a425180128053133c644824f02c1004e64e8e271c56229c9a483c11c5237045b586cd002600a46d785b501c61ff440885d10b2218d2014c4011c520a1c2c482111c26105468480178142037a009ce290d9a37040b380e51b5e0a1c1cc826f1c0a013c2b982c30b6216cc3de8e13230a017c4e683311c4a10fc5da80510735004642b8bc90e6e197c2518157070100166738be7198100066fb8001125237dc00880010052147c713807d1c0a1cdc6cb8e23000a37040f18e21002607dc28f87371c4e01f47028e231b2e37040f18e21065a07d2009c0131c4638a403e910d002e147c713829903ee25dc49c81f5099e322445681431109004e0bf824a800b388c03e910d002e00a428f8e271c0a0104002817f06d2) (ReplayFast.packedGroup 6 0x377a063c6190d7e031a040c1070102000c42e40818a3e37dc6e8920f08de000c04084011c56358c7118185059607b434081151f5a135430684af072107b60f683050c560df45b9860516c907b600185ac8313062407941eb887a01c40b68a7283d3302c1f441e7824e273a0f1c2fb069d050e0a18a72804b009493040ad804a02b2071c02501c5078601287dc809f009402740bb804a02ea095c025025503de0128c2e803f007c07b408f804a023a0edc01f08850766012906483ab009417b410f804a043a0e7c025041d031601280c4839b009488541cb803e1b3a0e4c025046102660128098838f009416741bb804a1e220dcc025063d034601280d08363009423041af804a1b6205bc025016d06ae00f82cc834b009441540d9803e03620cdc025046d064e01283b28277009409d402f804a00ba0c7c0252605061e00f840e82ff0094429415b803e056a0bac01f10b505ce012886882e3009448f4167804a2ef20b2c0250895057e00f8bd481df007c0774157803e076a0a9c0251135052e00f8ad4828b00943004143804a119a0a0c025242504f6012896a8273007c4b74137804a236a09ac0250ec504ce00f8cd080e30094038412f804a49e201bc01f006d049600f8822824700943d1411f804a3d7a08ec01f119d046e01292588233007c2954117804a22aa089c0251229044600f8876821b00948ce410b804a4eb2084c02512a504160128f04820700948b740fd804a40e2045c025011503ee00f8172819f009406740d5804a035207cc025053d03ae012894281cb009449d40c9804a2512063c01f0ab102e6012895a816300944ac4089804a2472043c8d52241006600c8088807300e42d6406380c6041c12b406380ae2e8414c899d00c62d345bb827314d101d600a85ae80af015c14e926080db1024006405780ae1b92034c015065d015e083803a809b0b04648404b844619a40f6401d8c3a0074190931310a62b12012c01d004900ce00d8c18804b003400cc01d004a006460981751a190096012810d18b600640ba8bcb02ea006408886a502ea0094140804b1bee01d41bf87a50e7a04346848033003203e432984a1009a358c4be8135149d01360868c88806705d400c86a502ea0094140804b02124e240868019053a193c325864115d60ea421e85cd1c51009602581092712043400c817506fa482403e8907004a193c3208bcb0376456c2ac81110872071c00088b91405009600c81750d4900669b58175009600641d480eb021a06a414b845b21a2009487a803302be0e1c0258c32806701341e240258032012c2f69121075206a4075829721a2116c086817524ee0a8a00cc025009a015c14b801902ea01a4025806d147e4d3499e803280af05d40348281221a00cc22d8736804b009400c8175052e451402b806b1c4d015e0ba80690e6e00ca012c019009a05d4034804b074a0a040198b070b223a2c012831912f20a5c154877880a301f4886404d852e021c1be81750096013400c800100d64d34788404d80960104042805700fa06a4043810d00a205d41d4811101620394026815e810f0144020837d02ea01a402580870352482403e808500ae0ea4088870501ca30ac46c867280a304341be817500d2014400c8e8b00d6021a028c07d00a244341d44087800200ca028c04b0082021402b807d03520ea408880b10e0a0142019cc9d021a32244ff4019853a29fc2678033053a28f4043810d0032005c9a4401981ae0062043c29d191229fa019c29d14fe21246444019853a29fc51e80191912043400e8bc880330a5c14e86ef0361001e6f78de9003232540828007093a37ac00381071bda15742518d5b0ada03ec6f38de9003232546f285f909a6378401985df15f6139414380871a0500ce00c8c95006637b46f48d9126ae0462003cde90032325405c8ded019220f424f800715ce356c27c8183018e0eb448c40c99be237ac37280c8817337946f880fb1bce16344d885f90172127c6f586e50d962c340528b0a817316346f8860f1bd2006464a8d5b0172046c1b28de081f703ec24c8d5a81f703f46f48019192a04cc24b8df1092237ac07d8d03020a040a07dc10b01f602e2085cde900323254082c3d11bc903f624b8de1020a37b46f4855d0032325424c8d5b0066061c6e58183092237ac1df8df116861b948b886cb04a62c346de89ad1b2203f409741059bd2006464a8de1077e041c24c8df11ab603ec6818103000e37aa081c4fb0d96072c37281e913d103ee0838df10ad6450c413858b1bd603263658b08817337c46f68de9003232546ad821d04a645c46c88fcf1b79001e6f28de10ad637a400c8c951a062b9c05c842b092208e424f8de71ab6046c08381831be2001c3e88138817337846f187b3023a17d426e8d90810f09cc04340ad8126228a004c10d0011025e0308104802f0a1c1088016811b10e4248843680bf135c001405d80063e3c26b4051898a1ee2026c68d26de0ef413b402b832607b2002c369064e0c843f740038006389c14c804d000a00ac267801f03620e7c9e9404d99120012015c113000a0a74267800d10ca2212009d1eb00190046008800c800b00140288715002601dc183401386ce005414e86e50056245464e4005940601440268e2906ce0054083829d002600ac002893d035e2612002c02b020e))) (q (q (ReplayFast.packedGroup 6 0x2146ea801f06fa016c02e878e8103375400f8aab0792376400680a5010104860398a1681ef03dc1ad813a823f035c02e406b8b2a01aa077c0ef1401009e0fb90b52062334c01384ce823b145c253403792d2172401b411b961217240844117989a03aa081c591031502e623580b880d701ac0814115994a17e46534003800607ea087c00303c5042e00181848213000c58240e38006038a05dc00301750416001812a8207000c51e40f9800629fa079c003037103be00181ae8197000c27a40c580060692061c003024102de00185c68163000c1ed40a7800605a2052c00302cd02560018164811b000c62940878006054a041c003028901fe00187de80eb000c08f406980060422031c0030209017e0018fdc80bb000c2d64057800603e2024c003136d010600180b08073000c55f40378006259201ac003167900ce0c183d512c100c65d087170642149a00dc03d084e075c0c940158006448460080f7143233b2001c03100060032008c05d1d0d000e008805f00c6005414c801b00920a64001803504e614e41fb80150066004402f8041269a44842aa838927a613e40a5808d097d00ce00a80630022017c0208035053210dc29c827300371f345014011863a000e00d8011007200d4001813500ea006474388dd26ae09e409140118022015a00dc0390ec9004601c8765007201a41f980030362017c01c82571812283c0088041006a179c5d28c5d0066006c29f8c19093a128c21c803718023fe404340698072000c008805f006a0bb417c80570c3a01a40e681b1026a0c5418981228067010401a8a0f0cb63024124856d006501a65d1805f008200d42f28689141e196c41a856d08aa10f40ac82bc80af000c01c80570eca06c202bc039133a000c3b2807e8073015c2fe805700be0044034801900721d5a034c00d00ae15f4020805f09f200d483a843723821824303801100ea0a641b383a3049a2bc406140578082041c44c8003020e015c03f81b080af004402f8075261a01a4384857b05fe178c2b589f1008200d4099845500ae148c79d8273076e0b1c0b5407f80be00d40e681e1024618c415d406980d201d400c927080d3017c4f88011020e010401a843727a6181c03f8069003206a40bf8c1921f6042c0aa84de80ff010401a90c680d3017c0088107008200d403a8299261a0e8c58481130615004602f80690021017e001801101ae1c647c783f5064600d409a8555024501763668ab680af010427c842b18a10106020871d00b9012601a87c28083000c303801100ae0104024805f0b421a54062855b092a23f202fc057006a0104024849f10160044001801505324f4c95e80a700fd012602087530082015c01a880b0062017c3f2811d006a07aa020c0410006015c06280d709f1010601880030c0e004403b8057006a0124062805f0ab62eec02040578006015c03fc14314d1015e01a895504e500d6018803480a72d240e8403b83ce0a5201ac299006a000c006803b00ee421c80d830d00360bb40ea807f0e7e06c201ac00300a64a1414c803b01ae4f4c901800d002a01dc02b8b09006a0c2c3e3911e806b00340018053007601dc303803527ca075406b8057002a2c2421f829927a6480c1758113014e0ed40bb84ab095a455c04a879b03d21f947ad8071138e29c41ae813a806b0a6401d80d727a6480c006836700ee000c02982eb002a015c0f08103024602943e380a7076a08d48908035070612bc3cd87a71f56020c2be91c92602002c00d8179025e066c0eb84ac810737846d582751c1d014e01d80d7001a005403b808300a613e40d8806902c24c3460840a59112029436680b7078e0f0c18540b782520f4466a40a5992a0f441e38e9a8077029400680030076032c07782ed002e1c7414c8f8f010e02da077c0030e3a3e3c077813481974e64001871d05323e3c0658bc1026a31b409140ef8006048c07780a118d903be001812303de31b205bc5290245010607787e480770054006401f9b9a00346ed8dd1016e00ec079801f008210b404288290209007e01d80f3086210b403e86791baa147c9cc8ba310ca015c00c801f1bae13fc27b81c70932211a079c03b0a3e043c08a80f302c9045620e84071cfe1274445410f8082131c0518125003100ee28f810f007603cc0c48421093a045201dc679022e0064087842b00fa147c5d190f910ca375402089290352073c63485a500760e241f584ff03c20fb4365803704a2128c423410f822e006403e851f020a072c886845526fe0594215838907ce22f40a281db0b4a4244087411796c2045c08d849d0872059208dc18d01e5045e6ea851f054902de0068041016e0fac28f8ba323a2073205bc10500fa06ea025c045023500ae015845f02e500ae08b802b009605ca015c173022e05ec0b8867502a200ac0af81650b5a34245e480b682bf045c10790f4822f045c02f85e502e6068c0af4117822e19ac38d86a7020e1a3a08bc07b0b5a0594014837d22423c447898a230de63c3c08b93228347088c0b788710345083e38e829900be0c3402e420581aa3422100c64b0e5e035c61841fb820a334a0ecc03f03b1071604981c483f30544461412582a20492025c32d009507de00180f8835b05440d640d1812603420fac53f045907b609c81dc830b286c08241158c36265c5684007800e) (ReplayFast.packedGroup 6 0xbc02c924b007a47ac02b821b0272044414680be805f015c146828f00360014010802f0dfa187c267863706d20d9c01b841302160bcc0938241017e16f427780390d8500de1568053003d00be37e800b04e5008602b828d051e1bf413980a316ce035409b800b001a087c3768369007602ac31981e480371bf41394015807e26ba005c00b02c2005401080e1043e143200ac1510446170c09e400b82ba035400582d711320ca418e81ad0086033c01180a30116015c4f78015009e03e40728a0313022a0406e8a78802b04d403f808d024607841ae87c71bde01bc2e48040801700240064005800a06cc04f924b001a07fc103813d037e002c19f938b002a0ca400f854f12061cfa00ac005037e06cc005938b013e492c00681ff040e04f47fc8209002a0ae4600832f06d2153c5ac9120802b00140df81b300164e2c19f809f249600340ff8207027a3fe409781b70412007c16f805706d2153c132865902ea055c0c3912108aa018c711400b810200140d9809f249600340ff8207027a063c104800b00ae0054380833d052a006c01784551d960aa400f82ad00ee334c2368083160e04249d580c4805f001410481b303fe081c09e809f2496003404080150e020cf402b829500361bfc7fc806300ca4ccc711401b86460ca4765801f08aa000a00ac005037e027c0ff800b00ae08240d9812f2496003401d85f11e560d0c103813d1ff203540c7843300ae0a3c06a842f08a60bf40a7811f253e0414033400b800a06cc04f924b06d20032002c005001a002c10f8c5f02921bdc0fc834680170014006806d01a6088c42c8346800b006c002809d031e008c101820d027a067401b8081002a015c14680f5001601dc1698a0f020a00bc9a480e6805f4c04665400b800a01341a386ff013a474c854805701ea0ffc00a801b0406083409e8023005e063c0ce80d5179a0114262800b08d90116022852902ee133c3e38183011901160918090802b22d41448340800b006c00280fd038a0d02002c0050036008c01b804500ee0d9c05f804905520bbc0bd8014809301dc011812f02820cbc0de817d068a0d040e480970cb2031c41f804a808b00dc0028045003e0c7400d808100ae01241a386ff0e020a54765845500c6133c4c0880500b5012600d8141025e00dc0028045003e0c741b380bf02fa0da402b82df039212ec0fe404585721cfc19782ef0261001600d802302820c9c1118321035a007c022873f0e5617dc0024045864e0c8411180370102283c5178327003e06b400d80230fa604bc1a080030756148a00dc037010202bc10f820b012613ec00d825b008a007c024832106d2025c2fb804d055a0bd40f6887f0c5601dc1a286ab00aa030c05b8a0314821b4c1ac827a80ab017c7434049808a007c00d80a10126082c10f803702920cbc02681dd01520bcc0bd80fb0e7e3004066807722fa4e0c024803e809b0a2402b40458036015c144820b0a2e0112025c07700c60132022c01b043e025c10581dd064e0524049804b008a0b7c03b8095009b11b40b14045821a0c9c18e813702fa012c1b4805703fa0b4c25d401b8416087c01b8101222242a4380805700360c9c18e82ab029201342948045052a3b2c21d806100aa12446658a68808b14a407a83d91e8e033402280ef02261f2a026c01b064e082c01b804c80ab077414a85870f91013628b8095099e447a00dc0370416444437b8057043e1c04080824d01ea0134040805701ea03b4078801f0126006c4d58087024607841ac8df08037026c28b84930642006c7bf815a809b14a40918e22806f1c6c05283230652058401b821f0416013408083f1016611e44e3810c809b015c0b0801f0bee0a2417a8517012a334a01bc0a50652058400f832d06461c6c0a080230166015c1b385f701ae01d4144820105ea2dd46008055006e1d244e580498fe24d5c3c3804d190100de0248085006e3a1c4af405593aa01544c040b38652007c191871b01ae0d040de8392814b1c6c62f8a9900d900de042803681374c4c28b810c81130b24170801e810b02244dd875d1369020635b80251fd9019e9a484cf1405016e4ea821501f2039402a801f063a2a0c3878a031502297c037810280ab019c541403f809202242348055007e26042e58089016a11a44b985ff101a1d1407f8073134d00fe4dc898100b6172c04480b52782007c1ac827d0ee620b427e803f1369016e4dc939d1375015620080b3040900fe10f81b50a1e074c0068149271e06a408c40398a2a226432a80d8803f295c00f830500720294075803f15860204546805b142e2a644e8898f13b6045c7f4835d00a9020601f8ac314ae007c1828039014a03ac2ee80db198a07cc3ea8807154a276c3bb8c5f03663fac37b90c880b72b0452b8039007e2b0c2e4801f060a02940758a1704aa22042ff898f100e088c0b7878d06d61be48469043051a0a1c15080bf034e016c55284db23a6276c3ae8aba80b70d4c89640558b921dc43a0403f942e007c182862f040222044c7401f803e00fc5558039142e164c08f8ca514ae047c5558039142e164c6f680eb014a0fd4125819101d22b04057920d0c22008c2bb80ff00aa136c3a280f3101a026c55a403f95560484075401f801a007c0408a9913a2076200fcac11baa1e14410801f04461c1a00fcaab007e)) (q (ReplayFast.packedGroup 5 0x4501400980320014001805d0002001e062811319c90016540800180ae000400380030016001433c805d08da003400380010cf20174001814d1bda026400480a1001e01a4713400d800e000433c805d000637b40268008800b000433c805d07ee092c0cb817f029a117c00f80050041002e0008007000619e402e800d1c6a002c03480511999002e0008007000619e402e8e268013000400380030cf2017400583dd00d23c7413a8e56800f001c04180010cf201740658e26800f000433c805d0212164471380010cf2017408485911bda002c03183dd08a6404400280e8800719e403540018006001c000800907ea022408380070002002400183f5005e2f2c38d8a99000a1f6c9c7847e8003001c0018201002e0054236802d001a0df404c80050652015c00f8453069601a4000401581ae000a003c003002e3224003816d07a6035c0a640079912005c3e183cf07860534003851f1a0a09e46ff4003802e009c08f8003002a0fdc01187c3003e05341e480b106ae001a00ac003023e005c0058a3f002a4d5c636827911ba07242364021855e1fc2001ca3f002e0084001811f00164d22001c027023e005c005824b07ee05fc02b832102a2007c00d82af1802000c3f88079079201f46164027802e002c02e8a3f0e6e008605c8034803700143104017960e080400b8a990031005e512811b002b002c08f8e86802713ec05d400b80ea09cc005801b004e0c743268329057200840838013002e015c146836706d20a3c2098015025a11b43e3804702ee0ed40028649006e100440b87a50cae0424584811b1bde0d741a98751143e2b7c06480dd15b100de26b84ce804f002c02b828d00420d9c1b4828f08260054023801b003e009c3268002804f0084005836700ae0a341b4828f082600540098017025a1f1c00d823f06420bcc0938449017e009c06a81dd018201c2013c027019a0442013c005028207042738432802b0b4c289400b800a485c010800b005e187401381070026192400283b50c6e05dc00a84010f8e11b40c088170f4a1cb401b82b90ea2070c0a082b705c6244418d4037800a002c7c691f7023a0502017c2d901be007a013c0050016008402c91eb03be015c3178223051a067c22f86d5164a0b645074015800a002c010801b021a035409b801523d6015c0fa81ab056e193416c810e802b002c0bb86370f8e06040d080148027009c009807b004f00bc010856d093a006c1b48057051e104c01b832115320c9c326865b003e018c0134037802e14a4017817723d61f1c0c180e3099d00be251802180ae002c002828f051a02241b48367006d006e010801b0146) (q (ReplayFast.packedGroup 4 0x185425080091862273a00ec0111612042400f82b90052008c07b8115193900165848011003e0ae400e80050fc100766f580f71945006e5848011003e006c71b8def06b611d200dcb09021217240034011865a004400e801b092a127c0128515088e3ffc62d80950329006e00f82b90dca128c00d81610879006e00d809501a200843d889ea803b0cb400ac02b003d00461968367003e423c015801500220ae4669801d1355005600f832d005600041b48367057240c40538014805700045848733014e37b2014cca71c8238dc6f78d6b06b600ca013c001000d008e6418dec803f007c1948003000229a2003c0a7000d0086200848d015a02f200dc0950051006600e80a70fe1005e5ff801e802b04fc00f401380062892008c515012900360a8801a801331ac250801126ad00160098094800700340048019000a000c02e8ce50012003e0008112801b000406240098002280c004800500060174006807b1bda088c193808f003e1fc400e8a74801b000407c8001000a000c02e80e500e611ac67240098002280c0028009001a0004062800300ba0054672815100360004062800302fe003c00f8dd90642008200ac001001205440028305062a0c3c00f8a5f273e1c840b7802b0df20c042bb92da801f0c9c745400d8002002c03980e48017) (ReplayFast.packedGroup 3 0x8007000a000c54c81728007000c009805d014e29b418a8dd8800f001c002c11f0009001e000800706f22a6402e4007802e000c5344005800a001c1fa8002800f0014000824b003e0ae4003801b0019001e002824b032e0664000801f05720fd400380190011001e00283f500290016002800100060cb4005800f01f2164c6524005803e001400882010002001c00dc0010402054400480a7056a1fc2008c005003e0ae45848011001a044c0628c9c801b0c84196800d03e1004608d814680130ae43f980310e7d001600282010022009a002c01106d2007c15c8b09000a006c191800b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30765 : (runProg 6 (evenMask 217) (s30765,get4 s30765 0) p30765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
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
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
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
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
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
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h18 h48 h82 h84 h86 h88 h94 h96 h100 h104 h106 h108 h112 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R Z5199 u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1924,(R Z6500 u94 94),Z1924,Z1924⟩,⟨(R Z2883 u24 24),(R (R Z7256 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4216 u84 84) u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1151 u24 24),(R (R (R Z5413 u48 48) u86 86) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2110 106),(R (R Z6731 u18 18) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3087,Z7664,Z3087,Z3087⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4694 u48 48) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1392 u95 95),(R Z5780 u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2358,(R (R Z6905 u18 18) u82 82),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R (R Z7801 u104 104) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,(R (R (R Z4948 u48 48) u86 86) u112 112),Z579,Z579⟩,⟨(R Z1734 u42 42),(R (R Z6103 u18 18) u82 82),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2632 113),(R Z7155 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z789 79),(R Z5257 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1940,Z6572,Z1940,Z1940⟩,⟨(R u113 Z2953 113),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4302 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,(R (R Z5517 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u106 Z2181 106),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3119,(R (R Z7700 u94 94) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z437 65),Z4750,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1426 96),Z5814,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6980 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R (R Z7832 u104 104) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z615 u108 108),(R Z5012 u100 100),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1809,(R (R Z6175 u18 18) u82 82),Z1809,Z1809⟩,⟨Z2678,(R (R (R Z7186 u18 18) u82 82) u118 118),Z2678,Z2678⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3986 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,(R (R (R Z5309 u48 48) u84 84) u112 112),Z961,Z961⟩,⟨Z1978,(R Z6624 u118 118),Z1978,Z1978⟩,⟨(R u106 Z2994 106),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z273,Z4418,Z273,Z273⟩,⟨Z1294,(R (R Z5582 u48 48) u112 112),Z1294,Z1294⟩,⟨(R Z2237 u108 108),(R (R Z6832 u94 94) u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z7730 u94 94) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4816 u100 100),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5871 u48 48) u112 112),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2528 113),(R Z7018 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3393⟩,⟨⟨Z669,(R (R Z5057 u84 84) u86 86),Z669,Z669⟩,⟨Z1828,(R (R (R Z6216 u18 18) u82 82) u108 108),Z1828,Z1828⟩,⟨(R u113 Z2745 113),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4106 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1046,(R Z5350 u86 86),Z1046,Z1046⟩,⟨Z2037,(R Z6679 u108 108),Z2037,Z2037⟩,⟨(R u63 Z3025 63),(R (R Z7586 u94 94) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4572 u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5671 u100 100),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2328,(R Z6863 u104 104),Z2328,Z2328⟩,⟨(R Z3226 u94 94),(R (R Z7761 u108 108) u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z506,(R Z4911 u100 100),Z506,Z506⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6012 u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z7045 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3464⟩,⟨⟨(R Z718 u94 94),(R Z5148 u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1893,Z6292,Z1893,Z1893⟩,⟨(R u127 Z2834 127),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R Z5207 u84 84) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1928,Z6535,Z1928,Z1928⟩,⟨(R u88 Z2903 88),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4242 u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 Z1158 88),(R Z5421 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2116 106),(R Z6746 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3094,(R Z7669 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4712 u48 48) u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1397,(R (R (R Z5785 u48 48) u100 100) u112 112),Z1397,Z1397⟩,⟨(R (R Z2374 u42 42) u48 48),(R (R (R Z6910 u18 18) u82 82) u104 104),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u127 Z3260 127),(R Z7813 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z588,Z4966,Z588,Z588⟩,⟨(R u106 Z1755 106),Z6131,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2636 113),Z7171,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5275 u84 84) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,(R Z6583 u108 108),Z1944,Z1944⟩,⟨Z2961,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z237 65),(R Z4310 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1262,(R Z5545 u100 100),Z1262,Z1262⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6763 u18 18) u82 82),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z3123 u108 108),(R Z7704 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4768 u84 84) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1433 96),(R (R Z5833 u48 48) u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6993,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3326⟩,⟨⟨(R u15 Z621 15),(R Z5018 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1814 u100 100),(R (R (R Z6191 u18 18) u82 82) u94 94),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7192 u18 18) u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3644⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4034 u48 48) u112 112),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z966 u84 84),(R (R (R Z5323 u48 48) u86 86) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,(R (R Z6648 u104 104) u118 118),Z2015,Z2015⟩,⟨Z3002,(R Z7321 u94 94),Z3002,Z3002⟩⟩,⟨⟨Z284,Z4462,Z284,Z284⟩,⟨Z1301,(R Z5614 u100 100),Z1301,Z1301⟩,⟨Z2250,(R Z6838 u94 94),Z2250,Z2250⟩,⟨Z3191,Z7738,Z3191,Z3191⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z4864 u48 48) u100 100) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1499 u95 95),Z5960,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2532 113),(R Z7028 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3412⟩,⟨⟨Z688,(R Z5064 u84 84),Z688,Z688⟩,⟨Z1832,(R (R Z6224 u18 18) u82 82),Z1832,Z1832⟩,⟨Z2768,(R (R Z7226 u18 18) u82 82),Z2768,Z2768⟩,Z3699⟩⟩,⟨⟨⟨Z141,(R Z4126 u86 86),Z141,Z141⟩,⟨(R Z1070 u86 86),(R (R (R (R Z5378 u48 48) u86 86) u100 100) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2046,(R Z6688 u108 108),Z2046,Z2046⟩,⟨(R u127 Z3050 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4605 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R (R (R Z5757 u48 48) u100 100) u112 112),Z1364,Z1364⟩,⟨Z2338,(R Z6868 u104 104),Z2338,Z2338⟩,⟨(R u63 Z3233 63),(R Z7774 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4920,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z6036 u18 18) u82 82),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2569 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3508⟩,⟨⟨(R Z722 u94 94),(R Z5156 u100 100),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1900,Z6348,Z1900,Z1900⟩,⟨(R u127 Z2846 127),(R (R (R (R Z7243 u18 18) u82 82) u94 94) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R Z5223 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1932,Z6548,Z1932,Z1932⟩,⟨(R u49 Z2921 49),(R (R Z7264 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4266 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,(R Z5464 u100 100),Z1168,Z1168⟩,⟨(R u106 Z2167 106),(R (R Z6751 u18 18) u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3099,(R Z7679 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u88 Z396 88),Z4726,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1404,Z5793,Z1404,Z1404⟩,⟨Z2383,(R (R Z6914 u18 18) u82 82),Z2383,Z2383⟩,⟨(R u63 Z3269 63),(R (R Z7824 u104 104) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z599,Z4976,Z599,Z599⟩,⟨Z1765,(R Z6144 u104 104),Z1765,Z1765⟩,⟨Z2665,(R (R (R Z7177 u18 18) u82 82) u94 94),Z2665,Z2665⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5283 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1968,(R Z6596 u118 118),Z1968,Z1968⟩,⟨Z2978,(R (R Z7282 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z261,Z4370,Z261,Z261⟩,⟨Z1283,(R (R Z5555 u48 48) u112 112),Z1283,Z1283⟩,⟨Z2191,(R Z6786 u104 104),Z2191,Z2191⟩,⟨(R u127 Z3151 127),(R (R Z7715 u94 94) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,(R Z4782 u84 84),Z455,Z455⟩,⟨Z1447,(R (R Z5857 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6998,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3352⟩,⟨⟨(R u79 Z646 79),(R (R Z5032 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1820,(R (R Z6200 u18 18) u82 82),Z1820,Z1820⟩,⟨Z2700,(R (R (R Z7197 u18 18) u82 82) u108 108),Z2700,Z2700⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4060 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z979,(R Z5331 u86 86),Z979,Z979⟩,⟨(R Z2025 u104 104),Z6659,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3006,(R Z7389 u108 108),Z3006,Z3006⟩⟩,⟨⟨Z295,Z4484,Z295,Z295⟩,⟨Z1317,(R (R Z5643 u48 48) u112 112),Z1317,Z1317⟩,⟨(R (R Z2263 u42 42) u48 48),Z6845,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3197,(R Z7746 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4872 u48 48) u112 112),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1508,Z5984,Z1508,Z1508⟩,⟨(R u113 Z2536 113),Z7035,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3420⟩,⟨⟨Z695,(R Z5074 u86 86),Z695,Z695⟩,⟨Z1836,(R (R Z6232 u18 18) u82 82),Z1836,Z1836⟩,⟨Z2775,(R (R (R Z7231 u18 18) u82 82) u104 104),Z2775,Z2775⟩,Z3706⟩⟩,⟨⟨⟨Z159,Z4156,Z159,Z159⟩,⟨Z1075,(R Z5382 u86 86),Z1075,Z1075⟩,⟨Z2053,Z6713,Z2053,Z2053⟩,⟨(R u127 Z3061 127),(R Z7645 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4612,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R Z5762 u100 100),Z1371,Z1371⟩,⟨Z2342,(R Z6877 u108 108),Z2342,Z2342⟩,⟨(R u63 Z3242 63),(R Z7782 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4928 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6076 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z7096 u94 94),Z2594,Z2594⟩,Z3528⟩,⟨⟨(R u15 Z731 15),(R (R Z5183 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,Z6428,Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R Z5232 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1936,Z6556,Z1936,Z1936⟩,⟨(R u113 Z2943 113),(R (R Z7268 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4290 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5495 u48 48) u112 112),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 Z2171 106),(R (R Z6755 u18 18) u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3110,(R (R Z7690 u94 94) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),(R Z4741 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1414,Z5809,Z1414,Z1414⟩,⟨(R u106 Z2393 106),Z6974,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3295 127),(R (R Z7828 u104 104) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z608,Z4989,Z608,Z608⟩,⟨Z1787,(R Z6163 u118 118),Z1787,Z1787⟩,⟨Z2670,(R (R Z7182 u18 18) u82 82),Z2670,Z2670⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R Z5301 u84 84),Z926,Z926⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6611 u108 108),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2989 u42 42),(R (R (R Z7286 u18 18) u82 82) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z268,Z4402,Z268,Z268⟩,⟨Z1288,Z5574,Z1288,Z1288⟩,⟨Z2230,(R Z6824 u108 108),Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R (R Z7723 u94 94) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4790 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1490,(R (R Z5864 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z7012,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3370⟩,⟨⟨(R u79 Z657 79),(R (R Z5052 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1824,(R (R (R Z6208 u18 18) u82 82) u104 104),Z1824,Z1824⟩,⟨(R u113 Z2738 113),(R (R Z7201 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4084 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z995 u24 24),(R Z5337 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2031,(R Z6668 u118 118),Z2031,Z2031⟩,⟨(R u106 Z3011 106),(R Z7474 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z299 u86 86),Z4506,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5664 u100 100),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2300,(R Z6851 u108 108),Z2300,Z2300⟩,⟨Z3209,(R (R Z7752 u104 104) u118 118),Z3209,Z3209⟩⟩,⟨⟨Z502,(R (R Z4898 u48 48) u112 112),Z502,Z502⟩,⟨Z1518,Z5996,Z1518,Z1518⟩,⟨(R u113 Z2540 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3455⟩,⟨⟨Z708,(R Z5105 u100 100),Z708,Z708⟩,⟨Z1873,Z6272,Z1873,Z1873⟩,⟨Z2779,(R (R Z7235 u18 18) u82 82),Z2779,Z2779⟩,Z3726⟩⟩,⟨⟨⟨Z164,Z4182,Z164,Z164⟩,⟨Z1096,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1096,Z1096⟩,⟨Z2102,(R Z6724 u104 104),Z2102,Z2102⟩,⟨Z3071,(R Z7653 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z353,Z4640,Z353,Z353⟩,⟨Z1381,(R (R (R Z5775 u48 48) u100 100) u112 112),Z1381,Z1381⟩,⟨Z2347,(R Z6894 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R (R Z7789 u108 108) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4939 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6087,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R Z7127 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3540⟩,⟨⟨(R u15 Z738 15),(R (R Z5194 u84 84) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1919,Z6464,Z1919,Z1919⟩,⟨Z2871,(R (R (R Z7252 u18 18) u82 82) u108 108),Z2871,Z2871⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3814,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1925,(R (R Z6515 u94 94) u108 108),Z1925,Z1925⟩,⟨(R Z2884 u24 24),(R (R Z7257 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4234 u84 84),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1153 u24 24),(R (R (R Z5414 u48 48) u86 86) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2112 106),(R Z6737 u94 94),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3091,(R Z7665 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4696 u48 48) u112 112),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1393 u95 95),(R Z5782 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2368,(R (R (R Z6906 u18 18) u82 82) u94 94),Z2368,Z2368⟩,⟨(R u127 Z3255 127),(R Z7806 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z580,(R Z4950 u86 86),Z580,Z580⟩,⟨Z1735,(R (R Z6104 u18 18) u82 82),Z1735,Z1735⟩,⟨(R u113 Z2633 113),(R Z7163 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z5268 u84 84) u100 100),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1941,(R Z6576 u104 104),Z1941,Z1941⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4304 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1236,(R Z5522 u100 100),Z1236,Z1236⟩,⟨(R u106 Z2182 106),(R (R Z6760 u18 18) u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3120 u108 108),(R Z7701 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4751 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1427 96),(R (R Z5824 u48 48) u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6981,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,(R Z7834 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z616 u108 108),(R Z5013 u100 100),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1810,(R (R Z6176 u18 18) u82 82),Z1810,Z1810⟩,⟨Z2684,(R (R Z7187 u18 18) u82 82),Z2684,Z2684⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3994,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z963,(R Z5312 u84 84),Z963,Z963⟩,⟨Z1983,Z6628,Z1983,Z1983⟩,⟨Z2995,(R (R Z7291 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨Z275,Z4422,Z275,Z275⟩,⟨Z1295,(R (R Z5583 u48 48) u112 112),Z1295,Z1295⟩,⟨(R Z2238 u108 108),(R (R Z6834 u94 94) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,(R Z7731 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z486,(R (R Z4822 u48 48) u112 112),Z486,Z486⟩,⟨(R (R Z1495 u94 94) u95 95),Z5918,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2529 113),(R Z7019 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3395⟩,⟨⟨Z671,(R Z5059 u84 84),Z671,Z671⟩,⟨Z1829,(R (R Z6219 u18 18) u82 82),Z1829,Z1829⟩,⟨(R Z2750 u118 118),(R (R (R Z7222 u18 18) u82 82) u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4107 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1048,(R (R Z5353 u86 86) u100 100),Z1048,Z1048⟩,⟨Z2040,(R Z6680 u108 108),Z2040,Z2040⟩,⟨(R u63 Z3037 63),(R Z7587 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4574 u48 48) u100 100) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R (R Z5676 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2329,(R (R Z6864 u104 104) u108 108),Z2329,Z2329⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7762 u108 108),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z512,(R (R Z4917 u48 48) u112 112),Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6019,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3465⟩,⟨⟨Z719,(R (R (R Z5153 u48 48) u100 100) u112 112),Z719,Z719⟩,⟨Z1894,Z6300,Z1894,Z1894⟩,⟨(R u127 Z2837 127),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R Z5214 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1929,Z6539,Z1929,Z1929⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7261 u18 18) u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4250 u84 84),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 Z1159 88),Z5422,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2119 106),Z6747,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3095,(R Z7670 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z390,(R (R Z4714 u48 48) u112 112),Z390,Z390⟩,⟨Z1398,(R Z5787 u100 100),Z1398,Z1398⟩,⟨(R u106 Z2379 106),(R (R Z6911 u18 18) u82 82),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7817 u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z590,(R Z4969 u100 100),Z590,Z590⟩,⟨(R u106 Z1756 106),Z6132,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2645,(R (R Z7173 u18 18) u82 82),Z2645,Z2645⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5276 u84 84) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1955,(R Z6584 u108 108),Z1955,Z1955⟩,⟨Z2965,(R (R (R Z7277 u18 18) u82 82) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z238 65),(R Z4312 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1267,(R (R (R Z5547 u48 48) u100 100) u112 112),Z1267,Z1267⟩,⟨(R (R u106 Z2186 106) u108 108),Z6764,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3124,(R (R Z7707 u94 94) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4774 u84 84) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1436,(R (R Z5834 u48 48) u112 112),Z1436,Z1436⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6994 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3327⟩,⟨⟨(R u15 Z622 15),(R Z5019 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1815 u100 100),(R (R (R Z6192 u18 18) u82 82) u94 94),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z7193 u18 18) u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3645⟩⟩,⟨⟨⟨Z88,(R (R Z4036 u48 48) u112 112),Z88,Z88⟩,⟨(R Z967 u84 84),(R Z5327 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2016,(R Z6652 u104 104),Z2016,Z2016⟩,⟨(R u106 Z3003 106),(R (R Z7351 u94 94) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z288,Z4466,Z288,Z288⟩,⟨Z1304,(R Z5615 u100 100),Z1304,Z1304⟩,⟨Z2251,Z6839,Z2251,Z2251⟩,⟨Z3194,(R Z7741 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u106 Z495 106),(R Z4865 u100 100),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1505,(R (R Z5963 u18 18) u82 82),Z1505,Z1505⟩,⟨(R u113 Z2533 113),(R (R Z7029 u108 108) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3413⟩,⟨⟨Z689,(R (R (R Z5069 u48 48) u84 84) u112 112),Z689,Z689⟩,⟨Z1833,(R (R (R Z6227 u18 18) u82 82) u118 118),Z1833,Z1833⟩,⟨Z2769,(R (R (R Z7227 u18 18) u82 82) u94 94),Z2769,Z2769⟩,Z3701⟩⟩,⟨⟨⟨Z147,Z4134,Z147,Z147⟩,⟨(R Z1071 u86 86),(R (R Z5379 u86 86) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2049,(R Z6695 u118 118),Z2049,Z2049⟩,⟨(R u127 Z3051 127),(R Z7640 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4606 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R Z5758 u100 100),Z1366,Z1366⟩,⟨Z2339,(R Z6874 u108 108),Z2339,Z2339⟩,⟨(R u63 Z3234 63),(R (R Z7777 u104 104) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4921 u84 84) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z6052,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2570 113),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3512⟩,⟨⟨(R Z723 u94 94),(R (R Z5161 u48 48) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1901,Z6416,Z1901,Z1901⟩,⟨(R u127 Z2847 127),(R (R (R Z7244 u18 18) u82 82) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z5225 u84 84) u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1933,(R Z6551 u108 108),Z1933,Z1933⟩,⟨(R u49 Z2930 49),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4276 u86 86) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,(R (R (R Z5469 u48 48) u100 100) u112 112),Z1171,Z1171⟩,⟨(R u106 Z2168 106),(R (R Z6752 u18 18) u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3101,(R Z7683 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R Z401 u104 104),Z4728,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1408,(R (R Z5803 u48 48) u112 112),Z1408,Z1408⟩,⟨Z2384,(R (R (R Z6915 u18 18) u82 82) u118 118),Z2384,Z2384⟩,⟨(R u127 Z3291 127),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z602,Z4978,Z602,Z602⟩,⟨Z1770,Z6148,Z1770,Z1770⟩,⟨Z2666,(R (R Z7178 u18 18) u82 82),Z2666,Z2666⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R (R Z5288 u48 48) u84 84) u112 112),Z917,Z917⟩,⟨(R (R Z1971 u104 104) u118 118),Z6600,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2986 u42 42),(R (R (R Z7283 u18 18) u82 82) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z262,Z4374,Z262,Z262⟩,⟨Z1285,Z5558,Z1285,Z1285⟩,⟨Z2197,(R Z6811 u104 104),Z2197,Z2197⟩,⟨(R u127 Z3152 127),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,(R Z4785 u86 86),Z459,Z459⟩,⟨Z1452,(R (R Z5858 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z6999 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3355⟩,⟨⟨(R u79 Z647 79),(R (R Z5043 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1821,(R (R Z6203 u18 18) u82 82),Z1821,Z1821⟩,⟨(R u49 Z2706 49),(R (R Z7198 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4066,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,(R Z5332 u86 86),Z980,Z980⟩,⟨(R Z2027 u104 104),Z6660,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3007 106),(R Z7463 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4498 u48 48) u112 112),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1318,(R (R Z5647 u48 48) u112 112),Z1318,Z1318⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6846 u118 118),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3198,(R (R Z7749 u104 104) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z499,(R (R Z4879 u48 48) u112 112),Z499,Z499⟩,⟨Z1509,Z5991,Z1509,Z1509⟩,⟨(R u113 Z2537 113),(R (R Z7037 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3434⟩,⟨⟨Z702,(R (R Z5078 u86 86) u100 100),Z702,Z702⟩,⟨Z1837,Z6236,Z1837,Z1837⟩,⟨Z2776,(R (R Z7232 u18 18) u82 82),Z2776,Z2776⟩,Z3716⟩⟩,⟨⟨⟨Z160,(R (R Z4174 u48 48) u112 112),Z160,Z160⟩,⟨Z1084,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1084,Z1084⟩,⟨(R Z2054 u48 48),(R (R Z6714 u18 18) u82 82),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u127 Z3062 127),Z7648,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4620,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R Z5763 u100 100),Z1375,Z1375⟩,⟨Z2343,(R Z6881 u118 118),Z2343,Z2343⟩,⟨(R u63 Z3244 63),(R Z7785 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4933 u48 48) u84 84) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6080,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R Z7107 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3531⟩,⟨⟨(R u15 Z732 15),(R (R Z5187 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,(R Z6444 u118 118),Z1912,Z1912⟩,⟨Z2855,(R (R Z7248 u18 18) u82 82),Z2855,Z2855⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R (R Z5237 u84 84) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1937,Z6559,Z1937,Z1937⟩,⟨(R u113 Z2946 113),(R (R Z7269 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z218,(R Z4294 u86 86),Z218,Z218⟩,⟨(R u88 Z1218 88),(R Z5511 u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2172 106),(R (R Z6756 u18 18) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3112,(R (R Z7692 u94 94) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z415 1),Z4742,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1415 u32 32),(R (R Z5811 u48 48) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2394,(R Z6977 u108 108),Z2394,Z2394⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7829 u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z612,(R Z4992 u100 100),Z612,Z612⟩,⟨Z1788,(R Z6164 u118 118),Z1788,Z1788⟩,⟨Z2671,(R (R (R Z7183 u18 18) u82 82) u108 108),Z2671,Z2671⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,(R (R (R Z5303 u48 48) u84 84) u112 112),Z940,Z940⟩,⟨(R Z1975 u118 118),(R Z6612 u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2990 u42 42),(R (R Z7287 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z270,(R (R Z4406 u48 48) u112 112),Z270,Z270⟩,⟨Z1289,(R (R Z5577 u48 48) u112 112),Z1289,Z1289⟩,⟨Z2231,Z6826,Z2231,Z2231⟩,⟨(R u127 Z3163 127),(R (R Z7724 u94 94) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z482 u42 42),(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1491,(R (R Z5865 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z7013,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3378⟩,⟨⟨(R u79 Z658 79),(R (R Z5053 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1825,(R (R Z6211 u18 18) u82 82),Z1825,Z1825⟩,⟨(R u113 Z2739 113),(R (R Z7215 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,(R Z5339 u86 86),Z1023,Z1023⟩,⟨Z2033,Z6672,Z2033,Z2033⟩,⟨Z3013,(R Z7479 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z308 15),Z4510,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5668 u48 48) u100 100) u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2318,Z6853,Z2318,Z2318⟩,⟨Z3215,(R Z7753 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4899 u48 48) u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1519,(R Z6004 u104 104),Z1519,Z1519⟩,⟨Z2541,(R (R (R Z7042 u18 18) u82 82) u94 94),Z2541,Z2541⟩,Z3456⟩,⟨⟨Z710,(R (R Z5111 u48 48) u112 112),Z710,Z710⟩,⟨Z1885,(R Z6276 u108 108),Z1885,Z1885⟩,⟨(R u63 Z2814 63),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3727⟩⟩,⟨⟨⟨Z165,Z4186,Z165,Z165⟩,⟨(R Z1100 u24 24),(R (R (R Z5404 u48 48) u86 86) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2104 u42 42),(R Z6726 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3083,(R Z7660 u104 104),Z3083,Z3083⟩⟩,⟨⟨Z366,Z4648,Z366,Z366⟩,⟨(R Z1388 u95 95),(R Z5776 u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2348,(R Z6896 u108 108),Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R Z7794 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4940 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6095 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R Z7150 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3542⟩,⟨⟨(R u15 Z739 15),(R (R Z5195 u84 84) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1920,(R Z6468 u104 104),Z1920,Z1920⟩,⟨Z2873,(R (R Z7253 u18 18) u82 82),Z2873,Z2873⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R (R Z5205 u84 84) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1926,(R Z6519 u94 94),Z1926,Z1926⟩,⟨(R Z2885 u24 24),(R (R (R Z7258 u18 18) u82 82) u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4238 u48 48) u84 84) u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1154 u24 24),(R Z5415 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2113 106),(R Z6741 u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3092,Z7666,Z3092,Z3092⟩⟩,⟨⟨(R Z379 u24 24),Z4700,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1394,(R (R (R Z5783 u48 48) u100 100) u112 112),Z1394,Z1394⟩,⟨(R (R Z2369 u42 42) u48 48),(R (R Z6907 u18 18) u82 82),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u127 Z3257 127),(R Z7809 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z581,(R Z4951 u86 86),Z581,Z581⟩,⟨(R Z1736 u42 42),Z6108,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2634 113),(R Z7164 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R (R (R Z5273 u48 48) u84 84) u100 100) u112 112),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1942,Z6579,Z1942,Z1942⟩,⟨(R u113 Z2956 113),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4306 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1259,(R (R Z5528 u48 48) u112 112),Z1259,Z1259⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6761 u18 18) u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3121 u108 108),(R Z7702 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4758 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1430,(R (R Z5828 u48 48) u112 112),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6985 u94 94) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R Z7843 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R Z617 u108 108),(R Z5015 u100 100),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1812 u100 100),(R (R Z6184 u18 18) u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2694 u100 100),(R (R Z7190 u18 18) u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R Z5313 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2001,(R Z6632 u104 104),Z2001,Z2001⟩,⟨(R u106 Z2997 106),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z277,(R Z4432 u100 100),Z277,Z277⟩,⟨Z1298,(R Z5608 u100 100),Z1298,Z1298⟩,⟨(R Z2240 u108 108),(R Z6835 u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R Z7734 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z488,(R Z4839 u100 100),Z488,Z488⟩,⟨(R (R Z1496 u94 94) u95 95),Z5955,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2530 113),(R (R Z7020 u104 104) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3397⟩,⟨⟨Z676,(R Z5061 u84 84),Z676,Z676⟩,⟨Z1830,(R (R Z6220 u18 18) u82 82),Z1830,Z1830⟩,⟨Z2755,(R (R Z7223 u18 18) u82 82),Z2755,Z2755⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4108 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,(R (R Z5373 u86 86) u100 100),Z1064,Z1064⟩,⟨Z2042,(R (R Z6683 u108 108) u118 118),Z2042,Z2042⟩,⟨(R u127 Z3045 127),(R (R Z7613 u104 104) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4576 u48 48) u100 100) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1355,(R (R Z5694 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2330,(R Z6866 u104 104),Z2330,Z2330⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7764 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z518 15),Z4918,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6031,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3467⟩,⟨⟨(R Z720 u94 94),(R Z5154 u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1896,Z6328,Z1896,Z1896⟩,⟨(R u127 Z2840 127),(R (R (R (R Z7241 u18 18) u82 82) u94 94) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z751 79),(R (R (R Z5218 u48 48) u84 84) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1930,Z6540,Z1930,Z1930⟩,⟨Z2912,(R (R Z7262 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z194,(R Z4258 u86 86),Z194,Z194⟩,⟨(R u88 Z1161 88),(R (R Z5427 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2121,(R (R Z6748 u18 18) u82 82),Z2121,Z2121⟩,⟨Z3096,(R (R Z7671 u104 104) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4716 u48 48) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1402,(R Z5788 u100 100),Z1402,Z1402⟩,⟨(R u106 Z2380 106),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3265 63),(R (R Z7821 u104 104) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z593,Z4970,Z593,Z593⟩,⟨(R u106 Z1758 106),Z6136,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2647,(R (R Z7175 u18 18) u82 82),Z2647,Z2647⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5281 u48 48) u84 84) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1957,Z6587,Z1957,Z1957⟩,⟨Z2966,(R (R (R Z7278 u18 18) u82 82) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z239 65),(R Z4332 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1268,(R Z5548 u100 100),Z1268,Z1268⟩,⟨(R (R u106 Z2188 106) u108 108),Z6766,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3127 63),(R (R (R Z7713 u94 94) u104 104) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4775 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1439 96),(R (R Z5853 u48 48) u112 112),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2509 49),(R Z6996 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3328⟩,⟨⟨(R u15 Z634 15),(R Z5020 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,(R (R Z6195 u18 18) u82 82),Z1817,Z1817⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z7194 u18 18) u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4050,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,(R Z5328 u86 86),Z969,Z969⟩,⟨Z2019,(R Z6655 u108 108),Z2019,Z2019⟩,⟨Z3004,(R Z7375 u118 118),Z3004,Z3004⟩⟩,⟨⟨Z291,(R Z4476 u100 100),Z291,Z291⟩,⟨Z1307,(R (R Z5621 u48 48) u112 112),Z1307,Z1307⟩,⟨Z2252,(R Z6841 u104 104),Z2252,Z2252⟩,⟨Z3195,Z7744,Z3195,Z3195⟩⟩,⟨⟨Z496,(R Z4866 u100 100),Z496,Z496⟩,⟨Z1506,(R (R Z5964 u18 18) u82 82),Z1506,Z1506⟩,⟨(R u113 Z2534 113),(R Z7030 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3417⟩,⟨⟨Z690,(R Z5070 u84 84),Z690,Z690⟩,⟨Z1834,(R (R (R Z6228 u18 18) u82 82) u118 118),Z1834,Z1834⟩,⟨Z2773,(R (R Z7228 u18 18) u82 82),Z2773,Z2773⟩,Z3703⟩⟩,⟨⟨⟨Z149,Z4138,Z149,Z149⟩,⟨(R Z1072 u86 86),(R (R Z5380 u86 86) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2051 u48 48),(R Z6696 u118 118),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u127 Z3056 127),(R Z7642 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4607 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R Z5759 u100 100),Z1369,Z1369⟩,⟨Z2340,(R Z6875 u108 108),Z2340,Z2340⟩,⟨(R u63 Z3235 63),(R Z7779 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4923 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6063,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3517⟩,⟨⟨(R u15 Z728 15),(R (R Z5168 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1905,Z6420,Z1905,Z1905⟩,⟨(R u127 Z2849 127),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z5226 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1934,(R Z6552 u108 108),Z1934,Z1934⟩,⟨(R u49 Z2932 49),(R (R Z7266 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4280 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1181 u95 95),(R Z5470 u100 100),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2169 106),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3106,(R Z7685 u118 118),Z3106,Z3106⟩⟩,⟨⟨Z406,(R Z4735 u86 86),Z406,Z406⟩,⟨Z1409,Z5805,Z1409,Z1409⟩,⟨(R u106 Z2391 106),(R (R Z6916 u18 18) u82 82),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3292 127),(R (R Z7826 u104 104) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z603,(R Z4981 u100 100),Z603,Z603⟩,⟨Z1783,(R Z6151 u108 108),Z1783,Z1783⟩,⟨Z2667,(R (R Z7180 u18 18) u82 82),Z2667,Z2667⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R Z5290 u84 84),Z922,Z922⟩,⟨(R Z1972 u104 104),(R Z6604 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2987,(R (R (R Z7284 u18 18) u82 82) u108 108),Z2987,Z2987⟩⟩,⟨⟨Z263,(R Z4384 u100 100),Z263,Z263⟩,⟨Z1286,(R (R Z5562 u48 48) u112 112),Z1286,Z1286⟩,⟨Z2214,Z6819,Z2214,Z2214⟩,⟨(R u127 Z3153 127),(R (R Z7717 u94 94) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z471,(R Z4787 u86 86),Z471,Z471⟩,⟨Z1470,(R (R Z5859 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u49 Z2515 49),(R Z7009 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3357⟩,⟨⟨(R u79 Z648 79),(R (R Z5047 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1822,(R (R Z6204 u18 18) u82 82),Z1822,Z1822⟩,⟨(R u49 Z2707 49),(R (R Z7199 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4070,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,(R Z5334 u86 86),Z990,Z990⟩,⟨(R Z2028 u104 104),Z6663,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3008 106),(R (R Z7469 u104 104) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z297 u86 86),Z4502,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1324,(R (R Z5648 u48 48) u112 112),Z1324,Z1324⟩,⟨(R Z2266 u42 42),Z6847,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3200,(R Z7750 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4890 u48 48) u112 112),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1510,Z5992,Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3437⟩,⟨⟨Z704,(R (R (R Z5084 u48 48) u86 86) u112 112),Z704,Z704⟩,⟨Z1838,Z6244,Z1838,Z1838⟩,⟨Z2777,(R (R (R Z7233 u18 18) u82 82) u108 108),Z2777,Z2777⟩,Z3719⟩⟩,⟨⟨⟨Z161,(R (R Z4176 u48 48) u112 112),Z161,Z161⟩,⟨Z1085,(R Z5387 u86 86),Z1085,Z1085⟩,⟨(R Z2056 u48 48),(R Z6720 u94 94),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u127 Z3063 127),Z7649,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4634 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R (R (R Z5764 u48 48) u100 100) u112 112),Z1376,Z1376⟩,⟨Z2344,(R Z6883 u118 118),Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R Z7787 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4935 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6083 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z7121 u94 94) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3534⟩,⟨⟨(R u15 Z734 15),(R (R Z5188 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1913,Z6448,Z1913,Z1913⟩,⟨Z2859,(R (R Z7249 u18 18) u82 82),Z2859,Z2859⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1938,(R Z6563 u118 118),Z1938,Z1938⟩,⟨(R u113 Z2947 113),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5512,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u106 Z2179 106),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3115,(R Z7694 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4747 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1421 96),(R (R Z5812 u48 48) u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2398 u112 112),Z6978,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7830 u104 104) u118 118),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4998 u48 48) u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1789,Z6168,Z1789,Z1789⟩,⟨Z2672,(R (R Z7184 u18 18) u82 82),Z2672,Z2672⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R (R (R Z5307 u48 48) u84 84) u112 112),Z941,Z941⟩,⟨(R (R Z1976 u104 104) u118 118),Z6615,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2991 u42 42),(R (R (R Z7288 u18 18) u82 82) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z271,(R (R Z4408 u48 48) u112 112),Z271,Z271⟩,⟨Z1291,Z5580,Z1291,Z1291⟩,⟨Z2235,(R Z6829 u94 94),Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R (R (R Z7725 u94 94) u108 108) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4798 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1492,(R (R Z5869 u48 48) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2526 113),(R Z7014 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3380⟩,⟨⟨(R u79 Z659 79),Z5054,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1826,(R (R Z6212 u18 18) u82 82),Z1826,Z1826⟩,⟨(R u113 Z2743 113),(R (R (R Z7216 u18 18) u82 82) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,(R (R Z5342 u86 86) u100 100),Z1025,Z1025⟩,⟨Z2034,(R Z6675 u108 108),Z2034,Z2034⟩,⟨Z3018,(R Z7567 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),Z4512,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1337 u94 94),(R Z5669 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2321,(R Z6854 u118 118),Z2321,Z2321⟩,⟨(R Z3224 u118 118),(R Z7759 u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4900 u48 48) u112 112),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1520,Z6008,Z1520,Z1520⟩,⟨(R u49 Z2542 49),(R (R Z7043 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3458⟩,⟨⟨Z712,(R (R Z5123 u48 48) u112 112),Z712,Z712⟩,⟨Z1886,Z6283,Z1886,Z1886⟩,⟨(R u63 Z2815 63),(R (R Z7237 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3729⟩⟩,⟨⟨⟨Z172,(R (R Z4190 u84 84) u86 86),Z172,Z172⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z5408 u48 48) u86 86) u112 112),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2107 u42 42),Z6727,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3085,(R Z7662 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4678 u48 48) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1389 u95 95),(R Z5777 u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2356,(R (R Z6901 u18 18) u82 82),Z2356,Z2356⟩,⟨(R u127 Z3251 127),(R (R Z7798 u104 104) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z562,(R (R Z4942 u86 86) u100 100),Z562,Z562⟩,⟨Z1712,(R Z6096 u118 118),Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R (R Z7153 u104 104) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3553⟩,⟨⟨(R u15 Z741 15),(R (R Z5196 u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1922,Z6472,Z1922,Z1922⟩,⟨(R Z2881 u24 24),(R (R Z7254 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R (R Z5206 u84 84) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1927,(R (R Z6527 u94 94) u118 118),Z1927,Z1927⟩,⟨(R u88 Z2892 88),(R (R Z7259 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z4240 u48 48) u84 84) u112 112),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 Z1156 88),(R Z5417 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2115 106),Z6744,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3093,(R (R Z7668 u104 104) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4710 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1396,(R (R (R Z5784 u48 48) u100 100) u112 112),Z1396,Z1396⟩,⟨(R Z2372 u48 48),(R (R Z6908 u18 18) u82 82),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3258 127),(R (R Z7810 u108 108) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z585,(R Z4956 u100 100),Z585,Z585⟩,⟨(R Z1737 u42 42),Z6124,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2635 113),(R (R Z7165 u108 108) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5274 u84 84) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1943,Z6580,Z1943,Z1943⟩,⟨(R u113 Z2958 113),(R (R (R Z7275 u18 18) u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4308 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1260,(R Z5543 u100 100),Z1260,Z1260⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R (R Z6762 u18 18) u82 82) u118 118),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z7703 u94 94) u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4764 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1432 96),(R (R Z5832 u48 48) u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6987 u94 94) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3325⟩,⟨⟨Z618,(R (R (R Z5017 u48 48) u100 100) u112 112),Z618,Z618⟩,⟨(R Z1813 u100 100),(R (R Z6188 u18 18) u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2695 u84 84),(R (R (R Z7191 u18 18) u82 82) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4012 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z965 u84 84),(R (R Z5317 u86 86) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2002,(R (R Z6636 u104 104) u108 108),Z2002,Z2002⟩,⟨(R u106 Z3001 106),(R Z7296 u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z282,Z4458,Z282,Z282⟩,⟨Z1300,(R (R (R Z5613 u48 48) u100 100) u112 112),Z1300,Z1300⟩,⟨Z2241,(R Z6836 u94 94),Z2241,Z2241⟩,⟨Z3188,(R Z7736 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u106 Z489 106),(R Z4859 u100 100),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5959,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2531 113),(R Z7027 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3399⟩,⟨⟨Z682,(R (R Z5063 u84 84) u100 100),Z682,Z682⟩,⟨Z1831,(R (R Z6223 u18 18) u82 82),Z1831,Z1831⟩,⟨Z2767,(R (R Z7224 u18 18) u82 82),Z2767,Z2767⟩,Z3697⟩⟩,⟨⟨⟨Z139,(R Z4122 u84 84),Z139,Z139⟩,⟨Z1069,(R (R Z5374 u86 86) u100 100),Z1069,Z1069⟩,⟨Z2043,(R (R Z6684 u108 108) u118 118),Z2043,Z2043⟩,⟨(R u127 Z3049 127),(R Z7615 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4592,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1356,(R (R Z5703 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2331,(R (R Z6867 u104 104) u118 118),Z2331,Z2331⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7771 u108 108),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z519 15),Z4919,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z6035 u18 18) u82 82),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2549 49),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3498⟩,⟨⟨(R Z721 u94 94),(R Z5155 u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1899,(R Z6332 u108 108),Z1899,Z1899⟩,⟨(R u127 Z2841 127),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R Z5222 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1931,Z6547,Z1931,Z1931⟩,⟨(R u49 Z2920 49),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4262 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1162 88),(R Z5433 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,(R (R Z6749 u18 18) u82 82),Z2135,Z2135⟩,⟨Z3097,(R Z7672 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4718 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1403,(R (R Z5792 u48 48) u112 112),Z1403,Z1403⟩,⟨(R u106 Z2381 106),(R (R Z6913 u18 18) u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3266 63),(R (R Z7823 u104 104) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z594,(R (R Z4975 u48 48) u112 112),Z594,Z594⟩,⟨(R Z1761 u100 100),Z6140,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2664,(R (R Z7176 u18 18) u82 82),Z2664,Z2664⟩,Z3594⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5282 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1959,Z6591,Z1959,Z1959⟩,⟨Z2976,(R (R Z7280 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨Z247,(R (R Z4354 u48 48) u112 112),Z247,Z247⟩,⟨Z1282,(R Z5550 u100 100),Z1282,Z1282⟩,⟨Z2189,Z6776,Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R (R Z7714 u94 94) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1444 u84 84),Z5856,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2510 49),Z6997,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3351⟩,⟨⟨(R u79 Z645 79),(R (R Z5025 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1819,(R (R Z6196 u18 18) u82 82),Z1819,Z1819⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R (R Z7195 u18 18) u82 82) u104 104),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4058 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z978,(R (R Z5330 u86 86) u100 100),Z978,Z978⟩,⟨(R Z2024 u104 104),(R Z6656 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3005 106),(R Z7380 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z294 u86 86),Z4478,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1310 u18 18),(R (R Z5628 u48 48) u112 112),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2262,(R Z6843 u108 108),Z2262,Z2262⟩,⟨Z3196,Z7745,Z3196,Z3196⟩⟩,⟨⟨Z497,(R Z4867 u100 100),Z497,Z497⟩,⟨Z1507,Z5968,Z1507,Z1507⟩,⟨(R u113 Z2535 113),(R Z7032 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3418⟩,⟨⟨Z691,(R Z5071 u84 84),Z691,Z691⟩,⟨Z1835,(R (R Z6231 u18 18) u82 82),Z1835,Z1835⟩,⟨Z2774,(R (R Z7229 u18 18) u82 82),Z2774,Z2774⟩,Z3704⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,⟨(R Z1074 u86 86),(R (R Z5381 u86 86) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2052 u48 48),(R Z6712 u118 118),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 Z3057 127),Z7643,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4608 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R Z5760 u100 100),Z1370,Z1370⟩,⟨Z2341,(R (R Z6876 u108 108) u118 118),Z2341,Z2341⟩,⟨(R u63 Z3239 63),(R (R Z7780 u104 104) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4927 u84 84) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6068,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7057 u94 94),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3524⟩,⟨⟨(R u15 Z730 15),(R (R Z5179 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1906,(R Z6424 u104 104),Z1906,Z1906⟩,⟨(R u127 Z2850 127),(R (R (R (R Z7246 u18 18) u82 82) u94 94) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1935,Z6555,Z1935,Z1935⟩,⟨(R u113 Z2940 113),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4284 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5484 u48 48) u112 112),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2170 106),(R (R Z6754 u18 18) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3108,(R Z7688 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z411 1),Z4737,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1410,(R (R Z5807 u48 48) u112 112),Z1410,Z1410⟩,⟨(R u106 Z2392 106),(R Z6939 u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7827 u104 104),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z605,(R (R Z4987 u48 48) u112 112),Z605,Z605⟩,⟨Z1786,(R Z6152 u108 108),Z1786,Z1786⟩,⟨Z2668,(R (R (R Z7181 u18 18) u82 82) u104 104),Z2668,Z2668⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z925,(R (R (R Z5299 u48 48) u84 84) u112 112),Z925,Z925⟩,⟨(R (R Z1973 u104 104) u118 118),Z6608,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z2988 u42 42),(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z267,Z4398,Z267,Z267⟩,⟨Z1287,(R (R Z5573 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2229,(R Z6822 u104 104),Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R (R Z7718 u94 94) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z480,(R (R Z4789 u86 86) u100 100),Z480,Z480⟩,⟨Z1471,(R (R Z5863 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R Z7011 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3359⟩,⟨⟨(R u79 Z656 79),(R (R Z5051 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1823,(R (R (R Z6207 u18 18) u82 82) u104 104),Z1823,Z1823⟩,⟨(R u49 Z2719 49),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4081 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R (R Z5336 u48 48) u86 86) u112 112),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2029,(R Z6667 u118 118),Z2029,Z2029⟩,⟨(R u106 Z3010 106),(R Z7471 u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z298 u86 86),Z4504,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1330,(R (R Z5649 u48 48) u112 112),Z1330,Z1330⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6849 u104 104),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3201,(R Z7751 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4894 u48 48) u112 112),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1517,Z5995,Z1517,Z1517⟩,⟨(R u113 Z2539 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3452⟩,⟨⟨Z706,(R (R Z5098 u48 48) u112 112),Z706,Z706⟩,⟨Z1871,Z6264,Z1871,Z1871⟩,⟨Z2778,(R (R Z7234 u18 18) u82 82),Z2778,Z2778⟩,Z3725⟩⟩,⟨⟨⟨Z163,Z4178,Z163,Z163⟩,⟨Z1086,(R Z5388 u86 86),Z1086,Z1086⟩,⟨Z2083,Z6721,Z2083,Z2083⟩,⟨Z3068,(R Z7650 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z349,(R (R Z4636 u48 48) u112 112),Z349,Z349⟩,⟨Z1377,(R Z5765 u100 100),Z1377,Z1377⟩,⟨Z2345,(R (R Z6884 u18 18) u82 82),Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R Z7788 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4938 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6084 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z7123 u94 94) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3536⟩,⟨⟨(R u15 Z737 15),Z5190,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1918,Z6460,Z1918,Z1918⟩,⟨Z2862,(R (R (R Z7250 u18 18) u82 82) u104 104),Z2862,Z2862⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z5248 u84 84) u100 100),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1939,(R Z6564 u118 118),Z1939,Z1939⟩,⟨(R u113 Z2952 113),(R (R Z7271 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5515,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2180 106),(R (R Z6758 u18 18) u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3118 u108 108),(R (R Z7698 u94 94) u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4749,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1423,(R (R Z5813 u48 48) u112 112),Z1423,Z1423⟩,⟨Z2401,Z6979,Z2401,Z2401⟩,⟨Z3317,(R Z7831 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z614 u108 108),Z5000,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1808,(R (R Z6172 u18 18) u82 82),Z1808,Z1808⟩,⟨Z2673,(R (R Z7185 u18 18) u82 82),Z2673,Z2673⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3982 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,(R (R (R Z5308 u48 48) u84 84) u112 112),Z960,Z960⟩,⟨Z1977,(R Z6623 u118 118),Z1977,Z1977⟩,⟨Z2992,(R (R Z7289 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z272,Z4410,Z272,Z272⟩,⟨Z1292,(R (R Z5581 u48 48) u112 112),Z1292,Z1292⟩,⟨(R Z2236 u108 108),(R Z6830 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7726 u94 94) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4809 u48 48) u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1493,(R (R Z5870 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2527 113),(R (R Z7017 u104 104) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3392⟩,⟨⟨(R u79 Z660 79),Z5056,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1827,(R (R (R Z6215 u18 18) u82 82) u108 108),Z1827,Z1827⟩,⟨(R u113 Z2744 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4105 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1031,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1031,Z1031⟩,⟨Z2036,(R Z6676 u108 108),Z2036,Z2036⟩,⟨(R u63 Z3024 63),(R (R Z7581 u94 94) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4560 u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5670 u100 100),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2326,(R Z6858 u108 108),Z2326,Z2326⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7760 u108 108),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4904 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1525,(R Z6011 u108 108),Z1525,Z1525⟩,⟨(R u49 Z2543 49),(R (R Z7044 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3463⟩,⟨⟨Z715,(R Z5128 u100 100),Z715,Z715⟩,⟨Z1892,(R Z6288 u118 118),Z1892,Z1892⟩,⟨(R u63 Z2826 63),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩⟩,⟨⟨⟨Z178,(R Z4206 u84 84),Z178,Z178⟩,⟨Z1129,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1129,Z1129⟩,⟨(R Z2108 u42 42),Z6728,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,Z7663,Z3086,Z3086⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4680 u48 48) u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1390 u95 95),(R (R (R Z5779 u48 48) u100 100) u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2357,(R (R Z6902 u18 18) u82 82),Z2357,Z2357⟩,⟨(R u127 Z3253 127),(R Z7800 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z565,(R Z4943 u86 86),Z565,Z565⟩,⟨(R Z1733 u42 42),Z6100,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2624 113),(R Z7154 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3560⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5198 u84 84) u86 86) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,(R Z6488 u118 118),Z1923,Z1923⟩,⟨(R Z2882 u24 24),(R (R (R Z7255 u18 18) u82 82) u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30765 ok30765)
