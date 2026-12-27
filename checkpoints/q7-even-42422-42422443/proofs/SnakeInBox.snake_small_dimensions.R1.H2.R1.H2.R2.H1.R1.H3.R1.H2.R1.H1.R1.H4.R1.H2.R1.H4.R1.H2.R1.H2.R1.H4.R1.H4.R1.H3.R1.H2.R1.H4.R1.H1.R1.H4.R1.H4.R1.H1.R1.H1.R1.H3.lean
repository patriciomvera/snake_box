import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s34176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 882782498953134092) (lf 57349)) (node (lf 1269911) (lf 1135017070347386952) (lf 909835983359918150) (lf 1269911)) (node (lf 13624713357) (lf 9298239962830412316700) (lf 13624713357) (lf 13624713357)) (node (lf 13724936103172250681444) (lf 1062926485121916940) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2885804043) (lf 3473791) (lf 81370840530964) (lf 2885804043)) (node (lf 59927477723179) (lf 927820693310373904) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430134423) (lf 9150404811357684154414) (lf 14430134423) (lf 14430134423)) (node (lf 16846250171) (lf 134153237332004) (lf 16846250171) (lf 16846250171))) (node (node (lf 1812111379) (lf 98966986522652) (lf 134148204068900) (lf 1812111379)) (node (lf 1107989974220161174) (lf 702645109048705048) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925349) (lf 8265069186607118663734) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 103361073111100) (lf 8657969217) (lf 8657969217))) (node (node (lf 10268893333) (lf 119858848358490) (lf 846774590507515954) (lf 10268893333)) (node (lf 565315) (lf 8265123213309972791320) (lf 565315) (lf 565315)) (node (lf 68727060930605) (lf 9150593976835685220424) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359023) (lf 134155384815720) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204359) (lf 3162467) (lf 9003074034455920082956) (lf 1204359)) (node (lf 6509830169) (lf 1135024766928781398) (lf 9003074072938827055186) (lf 6509830169)) (node (lf 131405532717199) (lf 837769590141796396) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114357) (lf 1004411578487455764) (lf 16712114357) (lf 16712114357))) (node (node (lf 24740152582149) (lf 98966986424336) (lf 882798990016725028) (lf 24740152582149)) (node (lf 11745452175) (lf 1116991673299042320) (lf 11745452175) (lf 11745452175)) (node (lf 1646745) (lf 1080963978207559734) (lf 1646745) (lf 1646745)) (node (lf 114852675792886373586534460) (lf 12818546726) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 6979780646) (lf 1220629)) (node (lf 103916399648939) (lf 1080947480969183256) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852597349) (lf 8265042167208377647162) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 107759119622212) (lf 3350935) (lf 3350935))) (node (node (lf 12550627475) (lf 1008913531129298998) (lf 945859281344233528) (lf 12550627475)) (node (lf 15369576645) (lf 1008892084880769052) (lf 15369576645) (lf 15369576645)) (node (lf 7584211023) (lf 9298239990318203011150) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 846753699786424332) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155205) (lf 3285391) (lf 6936741465019331723284) (lf 1155205)) (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 1513271053890732104) (lf 113254932676652) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 16577880247) (lf 12818104356) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 1080953530431176720) (lf 115454224302116) (lf 1171471)) (node (lf 102816619602099) (lf 1080943082922835984) (lf 102816619602099) (lf 102816619602099)) (node (lf 1126021967331868826) (lf 1117002670831239240) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1056863) (lf 122606955757610) (lf 1056863) (lf 1056863))) (node (node (lf 99516339658901) (lf 109964249595948) (lf 846770192461004842) (lf 99516339658901)) (node (lf 68723839311931) (lf 1135006072345427992) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927751) (lf 1080973869248479296) (lf 7449927751) (lf 7449927751)) (node (lf 3375385) (lf 1098987168514957382) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736280084) (lf 1135009371618508858) (lf 111057654333496) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 9150404801462079504412) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211053) (lf 122605479125012) (lf 7584211053) (lf 7584211053)) (node (lf 3293509) (lf 1098955282677284876) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 7305757411287486660628) (lf 13355901063)) (node (lf 32438747488267) (lf 702640709660016656) (lf 32438747488267) (lf 32438747488267)) (node (lf 2007251) (lf 1008923970718318636) (lf 2007251) (lf 2007251)) (node (lf 16712130805) (lf 122608834625572) (lf 16712130805) (lf 16712130805))) (node (node (lf 13892706439) (lf 107212584779800) (lf 945864778902454308) (lf 13892706439)) (node (lf 134153036538034) (lf 8043744265628499492880) (lf 134153036538034) (lf 134153036538034)) (node (lf 1827035) (lf 1135043457619820664) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 122608700391480) (lf 2056383) (lf 2056383))) (node (node (lf 12282175639) (lf 900815593925050414) (lf 7453367404769078444074) (lf 12282175639)) (node (lf 138551150149788) (lf 7600959361861928157208) (lf 138551150149788) (lf 138551150149788)) (node (lf 8255283307) (lf 1135043453861691456) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 1062972121699680338) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413179532) (lf 131948912074816) (lf 891816086486958140) (lf 846764701413179532)) (node (lf 1646791) (lf 8265042150715703230492) (lf 1646791) (lf 1646791)) (node (lf 8255332403) (lf 1004400582834143244) (lf 8255332403) (lf 8255332403)) (node (lf 3211601) (lf 9002812825677532119052) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548869) (lf 3178845) (lf 8707754992490189996044) (lf 548869)) (node (lf 1237135) (lf 1008919577168183374) (lf 945866978596896842) (lf 1237135)) (node (lf 13557596300) (lf 95661806960684) (lf 13557596300) (lf 13557596300)) (node (lf 1675407239156768868) (lf 105013292859412) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 9597722763) (lf 89620667195420) (lf 9003074038853966594068) (lf 9597722763)) (node (lf 59926403915789) (lf 1116971880478507024) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116066455) (lf 7600959373956556062766) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084829) (lf 122606955348006) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3422773267) (lf 837759151358033948) (lf 846770192460890150) (lf 3422773267)) (node (lf 66524279136281) (lf 8264843990133075312664) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 8265123229802647207990) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 891820491177246788) (lf 17249050849) (lf 17249050849))) (node (node (lf 1253525) (lf 131953476264048) (lf 8707746006181656166450) (lf 1253525)) (node (lf 1614019) (lf 8855446045267516456984) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314407980) (lf 9298276015816687157320) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162419) (lf 666609714423037964) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335435) (lf 3342691) (lf 882786895388770324) (lf 1335435)) (node (lf 10805813401) (lf 1117012565295038554) (lf 1099008059235991656) (lf 10805813401)) (node (lf 1071978770998018190) (lf 963870381587218476) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443547829) (lf 945837291984273428) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887652990688889487364) (lf 89619861864464) (lf 93464662720548) (lf 9887652990688889487364)) (node (lf 1071961176664260750) (lf 8264961079325340647440) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711753881) (lf 1135009372759359546) (lf 16711753881) (lf 16711753881)) (node (lf 141304224719085) (lf 134153237332006) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182728842672787832836) (lf 1134996726765027356) (lf 891820483057057830) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 783709902341521432) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693637) (lf 8855364999165921312826) (lf 7315693637) (lf 7315693637)) (node (lf 3260685) (lf 1062972120760156228) (lf 3260685) (lf 3260685))) (node (node (lf 14698373275) (lf 1135007172595253302) (lf 1098981670956531768) (lf 14698373275)) (node (lf 47834058006599) (lf 6715398554930970476572) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449731119) (lf 8855446079352376918102) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 945832893064970252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 9002776801278559600660) (lf 13221601413)) (node (lf 1315106069256880132) (lf 1135043458626453624) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63228026216531) (lf 138546787123244) (lf 63228026216531) (lf 63228026216531)) (node (lf 9150697582724241866934) (lf 122606955348004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154239499) (lf 1134996725959720976) (lf 134148203675684) (lf 3154239499)) (node (lf 133603213615283) (lf 7896107262643771342864) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332555816989) (lf 1117005969366122574) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 1062972119015325738) (lf 974959) (lf 974959))) (node (node (lf 12147957909) (lf 119859854393388) (lf 945849385739550762) (lf 12147957909)) (node (lf 35738221912093) (lf 8264961083723387158552) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781959) (lf 1008919572671742016) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 122609103241290) (lf 3391773) (lf 3391773))) (node (node (lf 86322065875085) (lf 109955995164736) (lf 1062964968028782648) (lf 86322065875085)) (node (lf 7896134315035445444742) (lf 8264979100320919928860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13577380161132323242088) (lf 14966030399) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227975) (lf 7231889365801174908940) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646727) (lf 3539321) (lf 846758100785922068) (lf 1646727)) (node (lf 102816082649227) (lf 7379400270195359711248) (lf 102816082649227) (lf 102816082649227)) (node (lf 2007237) (lf 1080983764853276716) (lf 2007237) (lf 2007237)) (node (lf 8389615707) (lf 115461539381284) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140973581) (lf 981874339165716504) (lf 1098987168514752548) (lf 1140973581)) (node (lf 134153036538004) (lf 8855419019271705673744) (lf 134153036538004) (lf 134153036538004)) (node (lf 8657838173) (lf 927841584031465526) (lf 8657838173) (lf 8657838173)) (node (lf 1958111) (lf 115455096930360) (lf 1958111) (lf 1958111))) (node (node (lf 14429642887) (lf 1008901984982138926) (lf 7453376411968333201450) (lf 14429642887)) (node (lf 516151) (lf 8855337958876459368472) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 8855365006862502707272) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 6980100188) (lf 3162407) (lf 3162407))) (node (node (lf 516129) (lf 138549404860480) (lf 8707773033276978577468) (lf 516129)) (node (lf 12175328519692063694914) (lf 7896134290838605381660) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662547) (lf 882810539720867852) (lf 16443662547) (lf 16443662547)) (node (lf 3342673) (lf 945832893065134092) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 9002920912068589207564) (lf 286739)) (node (lf 8191210140627507527822) (lf 1117005970372755534) (lf 1098989367538188362) (lf 8191210140627507527822)) (node (lf 15839297676) (lf 12080119852) (lf 15839297676) (lf 15839297676)) (node (lf 16980549875) (lf 1004396185324437524) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476787339) (lf 123156241842243) (lf 107756703236132) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 9150368766067990708240) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 2040023) (lf 9150512897748741242926) (lf 2040023) (lf 2040023)) (node (lf 68727329366077) (lf 105015977410598) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013707411) (lf 900809546141335580) (lf 1062947375842476070) (lf 12013707411)) (node (lf 1531963) (lf 98966247407640) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 9150666024534118629430) (lf 1990891) (lf 1990891)) (node (lf 1157563659344281824) (lf 909834883244310596) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 6107144219) (lf 138550546030716) (lf 9002920932959310135346) (lf 6107144219)) (node (lf 1613893) (lf 9298275989428408090648) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 9150548944137946316878) (lf 16175177963) (lf 16175177963)) (node (lf 3309875) (lf 7748299120674179547148) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 81370034765844) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 1080987066810892384) (lf 15100813457) (lf 15100813457)) (node (lf 5302198289) (lf 1135007169977434156) (lf 5302198289) (lf 5302198289)) (node (lf 8121147447) (lf 105013293416468) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321394720907) (lf 927831143100301328) (lf 97860293378084) (lf 86321394720907)) (node (lf 1974417) (lf 8043618164838932889616) (lf 1974417) (lf 1974417)) (node (lf 67626206978131) (lf 131953475846208) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153060609606975724) (lf 105014769418282) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1243008891927830532) (lf 12080144428) (lf 111057654333478) (lf 1243008891927830532)) (node (lf 7010609527555859234970) (lf 819754098428919832) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6778560549) (lf 9150593969139103825978) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 909835982755938374) (lf 3408145) (lf 3408145))) (node (node (lf 18143888187405) (lf 900822190994817082) (lf 107759119401016) (lf 18143888187405)) (node (lf 98531217821735768226848834) (lf 981883685282988060) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175194287) (lf 9298167939321234718810) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 1098955282677268492) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764852231) (lf 3195253) (lf 891794094777892884) (lf 4764852231)) (node (lf 10847144912193109418018) (lf 6715299469142098378768) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12470512453668770955282) (lf 1008916274136809516) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528440295481) (lf 14965735460) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5301985295) (lf 89620398571544) (lf 1062952873400696868) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 9150485859658302554128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1567305453124927516) (lf 1008926175378800730) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105595) (lf 122607492628530) (lf 2105595) (lf 2105595))) (node (node (lf 12147925125) (lf 136350381572140) (lf 1098971775351849002) (lf 12147925125)) (node (lf 103916399665309) (lf 8264979098121896673304) (lf 103916399665309) (lf 103916399665309)) (node (lf 62129454227529) (lf 1008923970718318656) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359007) (lf 1062960569982378058) (lf 3359007) (lf 3359007))) (node (node (lf 103914654638229) (lf 117658683621440) (lf 129749620686904) (lf 103914654638229)) (node (lf 1646665) (lf 900805692213428252) (lf 1646665) (lf 1646665)) (node (lf 1990771) (lf 860268902083624972) (lf 1990771) (lf 1990771)) (node (lf 3424585) (lf 765688908641288204) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1253521) (lf 3391869) (lf 9002893894868871446548) (lf 1253521)) (node (lf 1053944579064422562) (lf 8855139796094808195088) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 134154513055892) (lf 1135030259721961516) (lf 134154513055892) (lf 134154513055892)) (node (lf 8255135803) (lf 6376095780) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956877) (lf 1116982327987077144) (lf 1098989367538040868) (lf 9731956877)) (node (lf 31339772698647) (lf 9150593946049359642640) (lf 31339772698647) (lf 31339772698647)) (node (lf 843877) (lf 1135007169977516086) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 14966128696) (lf 8658067577) (lf 8658067577))) (node (node (lf 31337759301653) (lf 1135002774548742190) (lf 909820590197129258) (lf 31337759301653)) (node (lf 1564847) (lf 8265069170114444247064) (lf 1564847) (lf 1564847)) (node (lf 15906726059) (lf 8265105225299742343240) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 134153237332060) (lf 3162411) (lf 3162411))) (node (node (lf 778263) (lf 981894680869027912) (lf 9003074060844199149628) (lf 778263)) (node (lf 99740291233317385788735498) (lf 8043744272225569259548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 945860934504169484) (lf 16846315731) (lf 16846315731)) (node (lf 3277139) (lf 1098955282677432332) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 76972794019852) (lf 1204357)) (node (lf 4362346525) (lf 981902379597906006) (lf 115455700992082) (lf 4362346525)) (node (lf 7449731143) (lf 123157382692908) (lf 7449731143) (lf 7449731143)) (node (lf 16980582645) (lf 1004406080929234964) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624500363) (lf 878287698908119056) (lf 129749620146212) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 927840488949137424) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1843401) (lf 837769598329110582) (lf 1843401) (lf 1843401)) (node (lf 114852675792889672658419772) (lf 122608834625574) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013756563) (lf 981870486713819164) (lf 108856349229094) (lf 12013756563)) (node (lf 94902964506261946789871642) (lf 900803493190008856) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990819) (lf 1008908577555349562) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 107764958068804) (lf 3285391) (lf 3285391))) (node (node (lf 10537361555) (lf 107214598045750) (lf 1062947375842918450) (lf 10537361555)) (node (lf 11953940559313576148996) (lf 900805692213264412) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980517101) (lf 8855446074954330406990) (lf 16980517101) (lf 16980517101)) (node (lf 3506487) (lf 9002677717688710758412) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 81367618863124) (lf 4630618117)) (node (lf 319523) (lf 1117015860944044099) (lf 319523) (lf 319523)) (node (lf 7584096329) (lf 1080966172666970156) (lf 7584096329) (lf 7584096329)) (node (lf 16712130791) (lf 1062972117538930708) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940485) (lf 981874338628845584) (lf 103358120001572) (lf 9731940485)) (node (lf 11289668611578869858322) (lf 900799095143661584) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104576584825608357357895706) (lf 963880283500363848) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204256956) (lf 882810541734133802) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 99516339626131) (lf 102265520603180) (lf 801734195918815274) (lf 99516339626131)) (node (lf 9224227823600260169882) (lf 981883685014552600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134156258156740) (lf 927851479636181056) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227925) (lf 108858631249990) (lf 3227925) (lf 3227925))) (node (node (lf 51131384569877) (lf 1008908582051905594) (lf 1062958370958917688) (lf 51131384569877)) (node (lf 118211393167559) (lf 819740898383806492) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911023) (lf 9150666047623862812768) (lf 16040911023) (lf 16040911023)) (node (lf 3178821) (lf 882782497342275596) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1171591) (lf 3342709) (lf 81370840236052) (lf 1171591)) (node (lf 1400875) (lf 8264825971336519286800) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 1008919572671741996) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259515496) (lf 107758515421220) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892722831) (lf 819744752580083736) (lf 107759119400996) (lf 13892722831)) (node (lf 134702859460787) (lf 8265069165716397735952) (lf 134702859460787) (lf 134702859460787)) (node (lf 778331) (lf 1117015864970772576) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 1062972119552196658) (lf 2105535) (lf 2105535))) (node (node (lf 5838675991) (lf 98967724777518) (lf 846770195413827626) (lf 5838675991)) (node (lf 103916332548252) (lf 981868287690801176) (lf 103916332548252) (lf 103916332548252)) (node (lf 13282160193960349040712) (lf 1117015860944044096) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490079) (lf 122609640112210) (lf 3490079) (lf 3490079))) (node (node (lf 720662262378037388) (lf 123156241842240) (lf 882808887232200764) (lf 720662262378037388)) (node (lf 7047028805) (lf 1116978477548437532) (lf 7047028805) (lf 7047028805)) (node (lf 7852679219) (lf 122604942049292) (lf 7852679219) (lf 7852679219)) (node (lf 3260747) (lf 6936777489418304241676) (lf 3260747) (lf 3260747)))) (node (node (node (lf 900803498022584452) (lf 3359103) (lf 909808495569223700) (lf 900803498022584452)) (node (lf 33538124898341) (lf 98965710536720) (lf 33538124898341) (lf 33538124898341)) (node (lf 12617996332616565440534) (lf 1116991675312308270) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980598971) (lf 14966128676) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805715085) (lf 89620667007004) (lf 1098993765584617508) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 9298275985030361579536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 8855337975369133785142) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 945860937725395004) (lf 8658034801) (lf 8658034801))) (node (node (lf 1261038683667218452) (lf 13087703104) (lf 93465468436522) (lf 1261038683667218452)) (node (lf 96718788228421268288241696) (lf 8043744270026546003992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250155) (lf 8855419050058031251528) (lf 16846250155) (lf 16846250155)) (node (lf 3375405) (lf 129749620686943) (lf 3375405) (lf 3375405))) (node (node (lf 1319063) (lf 1080973874818842696) (lf 1062957271447568452) (lf 1319063)) (node (lf 15772377291) (lf 8855446047466539712540) (lf 15772377291) (lf 15772377291)) (node (lf 2007157) (lf 105012756545548) (lf 2007157) (lf 2007157)) (node (lf 3408215) (lf 8707709956493916209164) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 882782499758440460) (lf 90117)) (node (lf 1269903) (lf 963883580894396494) (lf 945864780378947654) (lf 1269903)) (node (lf 15906463885) (lf 9298275991627431346204) (lf 15906463885) (lf 15906463885)) (node (lf 1675407239156768882) (lf 1098983321835044876) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 5033385995) (lf 3506559) (lf 1098959680724238356) (lf 5033385995)) (node (lf 59926403964941) (lf 981863889644126224) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650887) (lf 900815587818078254) (lf 16577650887) (lf 16577650887)) (node (lf 16846119099) (lf 134148203995172) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 107214464581660) (lf 1099008059235991588) (lf 3422724115)) (node (lf 135252682399894) (lf 7379400274593406222360) (lf 135252682399894) (lf 135252682399894)) (node (lf 1990885) (lf 8855364996966898057270) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 122608163815484) (lf 8657838145) (lf 8657838145))) (node (node (lf 1253527) (lf 119859855130714) (lf 1098976173398360114) (lf 1253527)) (node (lf 581699) (lf 8855419023669752184856) (lf 581699) (lf 581699)) (node (lf 68726792429613) (lf 9298167929425630068808) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408175) (lf 1099008059235991647) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335431) (lf 3228003) (lf 765693303332306964) (lf 1335431)) (node (lf 4362346513) (lf 1008926174237950042) (lf 129749620686940) (lf 4362346513)) (node (lf 1071978770998051014) (lf 100059853537324) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549861) (lf 909808494965243924) (lf 16980549861) (lf 16980549861))) (node (node (lf 24740957921293) (lf 107214464483344) (lf 891806189405683748) (lf 24740957921293)) (node (lf 16040452267) (lf 1135006071808557072) (lf 16040452267) (lf 16040452267)) (node (lf 2039961) (lf 1116992775226589238) (lf 2039961) (lf 2039961)) (node (lf 139105067245805) (lf 14966030374) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15944596496403) (lf 1080953531236483100) (lf 882808885621522470) (lf 15944596496403)) (node (lf 103916399648923) (lf 1116976278525018136) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 9150485882748046737466) (lf 7047258181) (lf 7047258181)) (node (lf 3457291) (lf 122608700686404) (lf 3457291) (lf 3457291))) (node (node (lf 14698111123) (lf 1080963977066709046) (lf 103360267518008) (lf 14698111123)) (node (lf 1876165) (lf 1080949679992438812) (lf 1876165) (lf 1876165)) (node (lf 7584210991) (lf 8265123247394833252438) (lf 7584210991) (lf 7584210991)) (node (lf 3473723) (lf 882782497342259212) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1220741) (lf 3375473) (lf 7453250299084138692628) (lf 1220741)) (node (lf 1315075282931302404) (lf 1135039058432458864) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1513262256589701136) (lf 123151745286188) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16577781975) (lf 14965588004) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973575) (lf 1080971122617221136) (lf 6174474276) (lf 1140973575)) (node (lf 100617462112403) (lf 1116971880478670864) (lf 100617462112403) (lf 100617462112403)) (node (lf 1126021967331803290) (lf 1135017069340753992) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007735) (lf 105014769811498) (lf 1007735) (lf 1007735))) (node (node (lf 10537345173) (lf 113260637044780) (lf 882798990016839722) (lf 10537345173)) (node (lf 33539064438813) (lf 7379517368183718068248) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986798631) (lf 1117002666804314176) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 1099000917913403462) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280076) (lf 1135014320964337722) (lf 1098989367538040888) (lf 85837127663781805736280076)) (node (lf 127007486173319) (lf 837755296893321244) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211049) (lf 12818571300) (lf 7584211049) (lf 7584211049)) (node (lf 3342661) (lf 6567806579146423091212) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187975) (lf 3449251) (lf 7453331363877431509012) (lf 1187975)) (node (lf 58827831894059) (lf 810733704497561616) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728661) (lf 1080981565829988396) (lf 1728661) (lf 1728661)) (node (lf 17249018101) (lf 111063492804644) (lf 17249018101) (lf 17249018101))) (node (node (lf 13892968591) (lf 900809545872900120) (lf 108857825738788) (lf 13892968591)) (node (lf 1098981675319574676) (lf 8265105194513416765456) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827031) (lf 837769590544482358) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 122608834625592) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 927837191689322542) (lf 882798991627550762) (lf 12282159251)) (node (lf 1564735) (lf 7896107267041817853976) (lf 1564735) (lf 1564735)) (node (lf 7315742795) (lf 7896134315027861192776) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 1098993770618060882) (lf 3260709) (lf 3260709))) (node (node (lf 270363) (lf 131954482479168) (lf 891816087292264508) (lf 270363)) (node (lf 1646789) (lf 8855337961075482624028) (lf 1646789) (lf 1646789)) (node (lf 7718199347) (lf 105012756152332) (lf 7718199347) (lf 7718199347)) (node (lf 3244369) (lf 846753699786588172) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 90119) (lf 3244381) (lf 7748542315054057996300) (lf 90119)) (node (lf 1564823) (lf 1008919579315667022) (lf 945866979402203210) (lf 1564823)) (node (lf 129755929673868) (lf 900815587817930796) (lf 129755929673868) (lf 129755929673868)) (node (lf 139104933028083) (lf 122605478903828) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403029131) (lf 113260637044803) (lf 93461307244580) (lf 10403029131)) (node (lf 59927477723149) (lf 1134986279256424464) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798001593970114710) (lf 8265042160611307880494) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889558109) (lf 105015306240038) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5570453523) (lf 878304192388087836) (lf 882798990016725030) (lf 5570453523)) (node (lf 66524816023577) (lf 8855139800492854706200) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 8855419040162426601526) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 891820484734795844) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319065) (lf 131954483036272) (lf 9002893911361545863218) (lf 1319065)) (node (lf 1630403) (lf 9150593950447406153752) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590572) (lf 8043744299713359953998) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195187) (lf 6936642381429482881036) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597579) (lf 3178857) (lf 891794094777729044) (lf 1597579)) (node (lf 10805813393) (lf 1117012567442522202) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 1008906378532012076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513076) (lf 1004418175557320724) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9887652997286160605194) (lf 107212047908880) (lf 93465468026916) (lf 9887652997286160605194)) (node (lf 1433745) (lf 9150404794865009737744) (lf 1433745) (lf 1433745)) (node (lf 1117015867253129368) (lf 109963242963008) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224719037) (lf 134148203995174) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1243008891927830546) (lf 1135014318951071772) (lf 1062957271447273510) (lf 1243008891927830546)) (node (lf 102816351084699) (lf 7379481339386699038744) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693605) (lf 8265105217603160948794) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 1098986074036666436) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 1135014320695902262) (lf 891820483057057848) (lf 1286173)) (node (lf 56630687948871) (lf 98966516006940) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194347) (lf 9150593984532266614870) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 76971988254732) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3506545) (lf 9002812830075578630164) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 5756068777307456864272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12470512453668972421186) (lf 927851479636181036) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2039929) (lf 105015306240036) (lf 2039929) (lf 2039929))) (node (node (lf 5301723147) (lf 1135014318145765392) (lf 882808885621522468) (lf 5301723147)) (node (lf 133602810945683) (lf 8043681215233716191248) (lf 133602810945683) (lf 133602810945683)) (node (lf 68725718605853) (lf 1135020367875637326) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 882810542271004722) (lf 974943) (lf 974943))) (node (node (lf 99516339626117) (lf 123156241842220) (lf 93464662835242) (lf 99516339626117)) (node (lf 68723839311917) (lf 8855256894083166552088) (lf 68723839311917) (lf 68723839311917)) (node (lf 135255904018630) (lf 1080977167783411776) (lf 135255904018630) (lf 135255904018630)) (node (lf 3473693) (lf 111063493050442) (lf 3473693) (lf 3473693))) (node (node (lf 103914386186389) (lf 109964249595968) (lf 6980075576) (lf 103914386186389)) (node (lf 8486430125394151096454) (lf 8855274910680699322396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194349) (lf 12818571356) (lf 16175194349) (lf 16175194349)) (node (lf 3260743) (lf 7305676342096147333132) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187973) (lf 3187075) (lf 8707709960891962720276) (lf 1187973)) (node (lf 129205167055019) (lf 7600761199080276983824) (lf 129205167055019) (lf 129205167055019)) (node (lf 1613973) (lf 1135026961187029036) (lf 1613973) (lf 1613973)) (node (lf 8389615675) (lf 115455096930340) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214731789) (lf 981891931351760920) (lf 945866977925742628) (lf 2214731789)) (node (lf 1499191) (lf 9150566924451595370512) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 981884780365217846) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 12818546744) (lf 1958079) (lf 1958079))) (node (node (lf 14429905047) (lf 1008913530592428078) (lf 891806191687614506) (lf 14429905047)) (node (lf 516143) (lf 9150485864056349065240) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 9150512912042392404040) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 14966128732) (lf 3211559) (lf 3211559))) (node (node (lf 778273) (lf 138551552344128) (lf 103361073086524) (lf 778273)) (node (lf 12175256455500754599946) (lf 8043708243428550230044) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662515) (lf 882782499154460684) (lf 16443662515) (lf 16443662515)) (node (lf 3162451) (lf 76971988418572) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 945832893736435724) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 1135020366734786638) (lf 1062960569982451786) (lf 1318945)) (node (lf 1695823) (lf 109963242962988) (lf 1695823) (lf 1695823)) (node (lf 139104664576181) (lf 1004400583371014164) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624270987) (lf 734170311808974864) (lf 108856349081636) (lf 13624270987)) (node (lf 1433647) (lf 819754097892048912) (lf 1433647) (lf 1433647)) (node (lf 1761433) (lf 8265105211006091182126) (lf 1761433) (lf 1761433)) (node (lf 68727329235005) (lf 122608163455014) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161191059) (lf 927831143905607708) (lf 1098976173398310950) (lf 14161191059)) (node (lf 33539064487979) (lf 819738698689380376) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 900822184887844922) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 945863686705791044) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 138551552802940) (lf 945853785262669874) (lf 3959644179)) (node (lf 1459221259681833026) (lf 98966515843100) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16980484331) (lf 8265123242996786741326) (lf 16980484331) (lf 16980484331)) (node (lf 3326259) (lf 666609716838957068) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1089541) (lf 3309929) (lf 81370840072212) (lf 1089541)) (node (lf 1008894837687255184) (lf 1080987068958376032) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7584096335) (lf 102258876825644) (lf 7584096335) (lf 7584096335)) (node (lf 7986798647) (lf 81370840555540) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940491) (lf 927848735286345744) (lf 846774590507466788) (lf 9731940491)) (node (lf 16107552912) (lf 8264979093723850162192) (lf 16107552912) (lf 16107552912)) (node (lf 51133398278171) (lf 136351522422848) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609606975676) (lf 93464864161834) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86321931657363) (lf 13087703084) (lf 1062964968028782630) (lf 86321931657363)) (node (lf 9224227824150620029098) (lf 98966247571480) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443613413) (lf 9298167921729048674362) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 945864779774967878) (lf 3457297) (lf 3457297))) (node (node (lf 51129505521685) (lf 927843788759089210) (lf 1062957271447273528) (lf 51129505521685)) (node (lf 98530627489893313900199942) (lf 1080962877085319196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943823) (lf 9150666044325327929434) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 765688905285812236) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617434119) (lf 3228021) (lf 909808493555810324) (lf 2617434119)) (node (lf 10847144907794593103878) (lf 684626312492679184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698602707) (lf 1080973869248479276) (lf 14698602707) (lf 14698602707)) (node (lf 70926621122665) (lf 105015977410596) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731956875) (lf 107212584615960) (lf 1098981670956531748) (lf 9731956875)) (node (lf 8929061900174174208146) (lf 9298059812248247402512) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1567320846489067548) (lf 1117012566435889242) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2105591) (lf 105015306682418) (lf 2105591) (lf 2105591))) (node (node (lf 6641530511650192507012) (lf 136352529055788) (lf 7231970447087142141994) (lf 6641530511650192507012)) (node (lf 139100906021045) (lf 900803493190172696) (lf 139100906021045) (lf 139100906021045)) (node (lf 66528037642313) (lf 1008926169741606976) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 1098989367538212938) (lf 3408159) (lf 3408159))) (node (node (lf 103914654638221) (lf 117660831105088) (lf 134148204068920) (lf 103914654638221)) (node (lf 4899528773) (lf 927827290380304412) (lf 4899528773) (lf 4899528773)) (node (lf 7986913395) (lf 1004384090159480844) (lf 7986913395) (lf 7986913395)) (node (lf 3162443) (lf 765688909446594572) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13490135185) (lf 3416479) (lf 7453376399873705295892) (lf 13490135185)) (node (lf 1053937981793255562) (lf 9150287701274697891856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 1117024657037197356) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 14966030372) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187983) (lf 1116999920173121560) (lf 115454895603748) (lf 1187983)) (node (lf 30239992635415) (lf 9298167898639304491024) (lf 30239992635415) (lf 30239992635415)) (node (lf 876645) (lf 7600959378354602573878) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 129755190755384) (lf 8658067569) (lf 8658067569))) (node (node (lf 31338296188949) (lf 1135014320159031342) (lf 9002920928561263624234) (lf 31338296188949)) (node (lf 70922862534689) (lf 8855364980474223640600) (lf 70922862534689) (lf 70922862534689)) (node (lf 16040943819) (lf 8855401035659521736776) (lf 16040943819) (lf 16040943819)) (node (lf 3195179) (lf 134148203995228) (lf 3195179) (lf 3195179))) (node (node (lf 778255) (lf 1008916278633300040) (lf 7453376426261984362564) (lf 778255)) (node (lf 14698537163) (lf 8265123215508996046876) (lf 14698537163) (lf 14698537163)) (node (lf 16846315699) (lf 945832893937762316) (lf 16846315699) (lf 16846315699)) (node (lf 3293523) (lf 7231970430594467725324) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1098955282677727244) (lf 1335429)) (node (lf 6509830173) (lf 1008923975214694486) (lf 1098993765584699474) (lf 6509830173)) (node (lf 5302181903) (lf 131953475846188) (lf 5302181903) (lf 5302181903)) (node (lf 139104933028021) (lf 882810540257738772) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7453250302387237781643) (lf 89619861700624) (lf 801734195516096548) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 963869285968166928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2040033) (lf 100067638247478) (lf 2040033) (lf 2040033)) (node (lf 114852675792889672658288700) (lf 122609103093798) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161240211) (lf 981874339434151964) (lf 111055640920102) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 927825091356885016) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8929278100447367282850) (lf 1080966172667019322) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 107758515617860) (lf 3293443) (lf 3293443))) (node (node (lf 10537361547) (lf 900819991971561526) (lf 1098976173398753330) (lf 10537361547)) (node (lf 1459221259480481796) (lf 927827290380140572) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484325) (lf 9150593980134220103758) (lf 16980484325) (lf 16980484325)) (node (lf 3277113) (lf 76968364376076) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483200005) (lf 3260781) (lf 846758097832951828) (lf 2483200005)) (node (lf 352291) (lf 1117015865977405536) (lf 352291) (lf 352291)) (node (lf 6510157841) (lf 1116994970222805036) (lf 6510157841) (lf 6510157841)) (node (lf 16712130775) (lf 1098983322371915796) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537279629) (lf 981891930814890000) (lf 107756703383588) (lf 10537279629)) (node (lf 11289920815357227327522) (lf 927820693310537744) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003407855819) (lf 981894682009878600) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 882798991828877354) (lf 1056891) (lf 1056891))) (node (node (lf 10537312403) (lf 10939269164) (lf 6936777505910978658346) (lf 10537312403)) (node (lf 1548349) (lf 1008905282778824728) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 963880277192015936) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 122608834904134) (lf 3277077) (lf 3277077))) (node (node (lf 51131384569869) (lf 1008913531397734458) (lf 1098987168514752568) (lf 51131384569869)) (node (lf 127007486189767) (lf 7379517370382741323804) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040714415) (lf 9298240000213807661152) (lf 16040714415) (lf 16040714415)) (node (lf 3195205) (lf 945832893064986636) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3252619) (lf 1062930883168108564) (lf 1237127)) (node (lf 32438747504683) (lf 8855121781696298680336) (lf 32438747504683) (lf 32438747504683)) (node (lf 16309182611) (lf 1080977167783411756) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955258445950943288) (lf 122608700391460) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745222795) (lf 878301993096364056) (lf 1062957271447273508) (lf 11745222795)) (node (lf 134702322573461) (lf 8855364976076177129488) (lf 134702322573461) (lf 134702322573461)) (node (lf 778327) (lf 1135030263480287328) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 1098983324385181746) (lf 2056439) (lf 2056439))) (node (node (lf 5838921751) (lf 837765199141748782) (lf 8707709972986590625834) (lf 5838921751)) (node (lf 138551150198964) (lf 1008889885857677336) (lf 138551150198964) (lf 138551150198964)) (node (lf 13282196222757368004680) (lf 1135030259721961536) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522847) (lf 115455701016658) (lf 3522847) (lf 3522847))) (node (node (lf 846764701413228692) (lf 123158389325888) (lf 882808888037507132) (lf 846764701413228692)) (node (lf 1477237857281687620) (lf 1134992876326354972) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7986896979) (lf 860280996711710732) (lf 7986896979) (lf 7986896979)) (node (lf 3293515) (lf 7231925394598193938444) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 3383707) (lf 9002920916466635718676) (lf 1138699)) (node (lf 24741897609229) (lf 819734300642869264) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672278) (lf 819750793988456494) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 129755190755364) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319057) (lf 107212853051420) (lf 6980075556) (lf 1319057)) (node (lf 93696104730989123407757334) (lf 702645107706527768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 9150485880549023481910) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 1004418178241675324) (lf 8658034785) (lf 8658034785))) (node (node (lf 1261038684137005078) (lf 113261778591822) (lf 1098971775352143914) (lf 1261038684137005078)) (node (lf 11806492703664705601568) (lf 8265105198911463276568) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15772246187) (lf 9150566955237920948296) (lf 15772246187) (lf 15772246187)) (node (lf 3391789) (lf 129757338239080) (lf 3391789) (lf 3391789))) (node (node (lf 1319055) (lf 1117002669690388552) (lf 1098986069003403332) (lf 1319055)) (node (lf 14698504331) (lf 9150593952646429409308) (lf 14698504331) (lf 14698504331)) (node (lf 68727597867123) (lf 76972794044428) (lf 68727597867123) (lf 68727597867123)) (node (lf 3424599) (lf 9002857861673805905932) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 8707745985290935238668) (lf 155653)) (node (lf 1564827) (lf 963883583041880142) (lf 108858631225414) (lf 1564827)) (node (lf 15906414733) (lf 98967723819052) (lf 15906414733) (lf 15906414733)) (node (lf 1675405039932162148) (lf 1098955282677751820) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5033517067) (lf 3539327) (lf 1062930883168501780) (lf 5033517067)) (node (lf 33538124849165) (lf 1008885487811002384) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430036119) (lf 1080959575597252654) (lf 14430036119) (lf 14430036119)) (node (lf 9298289549712696230074) (lf 134155384815652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 819744752848519196) (lf 801734195516096550) (lf 5570207763)) (node (lf 35737953558553) (lf 7600761203478323494936) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 9150512902146787754038) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 1062954528037240892) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805780629) (lf 123157383241824) (lf 846774592655032370) (lf 10805780629)) (node (lf 614467) (lf 9150566928849641881624) (lf 614467) (lf 614467)) (node (lf 13429788193594314408036) (lf 9150666034429723279432) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457327) (lf 666609713080860684) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597575) (lf 3260771) (lf 81367618846740) (lf 1597575)) (node (lf 6509830161) (lf 1008926176385433690) (lf 134148204068956) (lf 6509830161)) (node (lf 999912930287337614) (lf 900819985864507436) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104664461493) (lf 1004413777510744084) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 24740957888517) (lf 819744752043212816) (lf 909820588183601188) (lf 24740957888517)) (node (lf 16040452239) (lf 819734301314039824) (lf 16040452239) (lf 16040452239)) (node (lf 16711950537) (lf 102266661503034) (lf 16711950537) (lf 16711950537)) (node (lf 139105067245757) (lf 14966128678) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15944596496389) (lf 1116982328255512604) (lf 103360267517990) (lf 15944596496389)) (node (lf 138001394393267) (lf 1134990677302935576) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258149) (lf 9298059835337991585850) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 1062957277017636932) (lf 3178765) (lf 3178765))) (node (node (lf 12550627467) (lf 1116992774085738550) (lf 103361072824376) (lf 12550627467)) (node (lf 1613957) (lf 1116978477548273692) (lf 1613957) (lf 1613957)) (node (lf 7449960495) (lf 8855419057754612645974) (lf 7449960495) (lf 7449960495)) (node (lf 3506491) (lf 891789696731217932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1613957) (lf 3441009) (lf 765693307493105684) (lf 1613957)) (node (lf 1315106069726666786) (lf 1135039060579942512) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1513271053890732048) (lf 131948912050220) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16577781943) (lf 105014769303588) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 1116982327450206224) (lf 6979780644) (lf 3154255887)) (node (lf 133602945179827) (lf 1134986279256588304) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956382669815962) (lf 1008919578309034062) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 93465468461098) (lf 1007727) (lf 1007727))) (node (node (lf 99516071190661) (lf 117658683621420) (lf 891806189405798442) (lf 99516071190661)) (node (lf 68723570860077) (lf 7600878297068635340824) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 1135017065582231616) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 945866978798223434) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663780156267462668) (lf 109955995140131) (lf 115454895603768) (lf 85837127663780156267462668)) (node (lf 127008023044231) (lf 7379535384781250838556) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584194665) (lf 14965792806) (lf 7584194665) (lf 7584194665)) (node (lf 3162439) (lf 765688906225369100) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13490069639) (lf 3473785) (lf 7748479269057321205780) (lf 13490069639)) (node (lf 90068884478223274941366282) (lf 6862891436130552741904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443400389) (lf 1117010363385823276) (lf 16443400389) (lf 16443400389)) (node (lf 140754200477940) (lf 111057050353700) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7600842263877932630150) (lf 900827138058944536) (lf 108858631045156) (lf 7600842263877932630150)) (node (lf 134152566751380) (lf 8855401004873196158992) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827023) (lf 9150422830154240180278) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 115454224359480) (lf 2023647) (lf 2023647))) (node (node (lf 14429642899) (lf 963865988708352046) (lf 882798992432857130) (lf 14429642899)) (node (lf 532543) (lf 8043681219631762702360) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 8043708267617806041160) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 1098993765584724050) (lf 3309861) (lf 3309861))) (node (node (lf 270359) (lf 136350381572160) (lf 8707755018878469062716) (lf 270359)) (node (lf 1663051) (lf 9150485866255372320796) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 122604942196748) (lf 16577896691) (lf 16577896691)) (node (lf 3260753) (lf 882782497342423052) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155655) (lf 3277149) (lf 909804096717406220) (lf 155655)) (node (lf 1826967) (lf 1080977171206242382) (lf 9002956974950468698186) (lf 1826967)) (node (lf 15839346828) (lf 100067638165548) (lf 15839346828) (lf 15839346828)) (node (lf 16712114419) (lf 105013292875796) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476770955) (lf 119857706909763) (lf 3758407716) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 7379481334988652527632) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1843415) (lf 9150485876150976970798) (lf 1843415) (lf 1843415)) (node (lf 70926889492573) (lf 122607492284454) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10134659219) (lf 89620667170844) (lf 909820588183601190) (lf 10134659219)) (node (lf 1405158271937331224) (lf 9150287705672744402968) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1892547) (lf 8855446061760190873654) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 1004411581708681284) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 136351522775160) (lf 9002902918560800620594) (lf 1269787)) (node (lf 1663171) (lf 9298167903037351002136) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314358828) (lf 8265105228598277226574) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227955) (lf 7231790286609372577804) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1335443) (lf 3211625) (lf 909808493555646484) (lf 1335443)) (node (lf 15100813469) (lf 1135026963804553306) (lf 15100813469) (lf 15100813469)) (node (lf 6510207049) (lf 1080963973643681836) (lf 6510207049) (lf 6510207049)) (node (lf 2023543) (lf 81370236551188) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997285959254020) (lf 900809545336029200) (lf 1062942977795899428) (lf 9887652997285959254020)) (node (lf 1974447) (lf 837748699823554576) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 113261777895488) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 134155384815654) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1243006692703223812) (lf 95668450738220) (lf 108858631045158) (lf 1243006692703223812)) (node (lf 138001260109995) (lf 8264925054926368129048) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 8265123232001670463546) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 1098986069003329604) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 102265520652346) (lf 909834881834975288) (lf 15944730714125)) (node (lf 47834057990151) (lf 900818891990171676) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194343) (lf 8855446081551400173658) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 76972793561100) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3539313) (lf 846758097833099284) (lf 1105927)) (node (lf 30239724199943) (lf 684626311150501904) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470404365078690807826) (lf 963880277192015916) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440393833) (lf 122607492284452) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3154239495) (lf 734172511369134104) (lf 103360267517988) (lf 3154239495)) (node (lf 6863008549520194945170) (lf 8265042144118633463824) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057693) (lf 1008923976355545174) (lf 68725987057693) (lf 68725987057693)) (node (lf 909407) (lf 1004410480989077554) (lf 909407) (lf 909407))) (node (node (lf 10537312389) (lf 123158389325868) (lf 93465468141610) (lf 10537312389)) (node (lf 68723839311901) (lf 9297978751853001097240) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129454243913) (lf 1117005965339246656) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490077) (lf 111057654505546) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186381) (lf 113260637044800) (lf 129749620588600) (lf 103914386186381)) (node (lf 8486466154191170060422) (lf 9150422815860589019164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248952557) (lf 14966128703) (lf 17248952557) (lf 17248952557)) (node (lf 3293511) (lf 7453250294686092181516) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1253509) (lf 3219847) (lf 7305793440084505690132) (lf 1253509)) (node (lf 129204361715851) (lf 8043483056850111528976) (lf 129204361715851) (lf 129204361715851)) (node (lf 2007189) (lf 1080987063388209196) (lf 2007189) (lf 2007189)) (node (lf 8255332411) (lf 122609640030244) (lf 8255332411) (lf 8255332411))) (node (node (lf 1224996691971784716) (lf 1008913529116033048) (lf 111056849027108) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 9298140877041540218896) (lf 31339772796967) (lf 31339772796967)) (node (lf 17248821409) (lf 1008906378532094006) (lf 17248821409) (lf 17248821409)) (node (lf 9445859000902036996286) (lf 14966030392) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7896026202252887867526) (lf 1080959579020197934) (lf 8707755008982864412714) (lf 7896026202252887867526)) (node (lf 1564859) (lf 9298059816646293913624) (lf 1564859) (lf 1564859)) (node (lf 16846266603) (lf 9298086864632337252424) (lf 16846266603) (lf 16846266603)) (node (lf 3309863) (lf 129749620613212) (lf 3309863) (lf 3309863))) (node (node (lf 221207) (lf 927851485340483656) (lf 1062952873400959036) (lf 221207)) (node (lf 12175328513094792527882) (lf 8265069172313467502620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880275) (lf 909832137485139980) (lf 16577880275) (lf 16577880275)) (node (lf 3195219) (lf 76972793724940) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 945832894541742092) (lf 1106053)) (node (lf 2214830105) (lf 1135020368882270286) (lf 1098989367538286666) (lf 2214830105)) (node (lf 5302214727) (lf 113261777895468) (lf 5302214727) (lf 5302214727)) (node (lf 16443662517) (lf 105013293023252) (lf 16443662517) (lf 16443662517))) (node (node (lf 11476885643) (lf 878285499884830736) (lf 6174326820) (lf 11476885643)) (node (lf 25841409253391) (lf 98965710700560) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101255833) (lf 9150593962542034059310) (lf 15101255833) (lf 15101255833)) (node (lf 68726792364093) (lf 107764957872166) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013723795) (lf 927848736091652124) (lf 103358120001574) (lf 12013723795)) (node (lf 32439015923739) (lf 837753097467297816) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 927843783054721082) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 945863680263340100) (lf 3187075) (lf 3187075))) (node (node (lf 3959644171) (lf 837769597188259894) (lf 9002956961756329164850) (lf 3959644171)) (node (lf 1459205866317692932) (lf 819740897712635932) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 139104396091621) (lf 8855419053356566134862) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359031) (lf 666609717644263436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1062930883167944724) (lf 1409392645)) (node (lf 1335331) (lf 1117015860944044067) (lf 1335331) (lf 1335331)) (node (lf 6510206993) (lf 900822184887795756) (lf 6510206993) (lf 6510206993)) (node (lf 7986667575) (lf 122605479460884) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537246859) (lf 963859940119330832) (lf 97863514603556) (lf 10537246859)) (node (lf 1466419) (lf 9150422809263519252496) (lf 1466419) (lf 1466419)) (node (lf 67626206978123) (lf 138550545711168) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606910140) (lf 860290894329774122) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 99516071190675) (lf 100066497314860) (lf 1098993765584617510) (lf 99516071190675)) (node (lf 9224227824150620029082) (lf 900818891721736216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676933) (lf 9150666026733141884986) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 108858027245638) (lf 3490065) (lf 3490065))) (node (node (lf 33537050976269) (lf 963872585778118714) (lf 108857825738808) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 1116991674104348700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 9298239996915272777818) (lf 16040943791) (lf 16040943791)) (node (lf 3522881) (lf 76969572352012) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 945837291111645204) (lf 4764917767)) (node (lf 10847144912192639614982) (lf 7379382255796850196496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16309215443) (lf 1117002666804314156) (lf 16309215443) (lf 16309215443)) (node (lf 66528306077753) (lf 122608163455012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956871) (lf 783715955561054232) (lf 891820483057057828) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 7896134284241535614992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 1135026964945403994) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 97863514972210) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 138549404860460) (lf 7453331375972059414570) (lf 1237015)) (node (lf 139100906021021) (lf 927825091357048856) (lf 139100906021021) (lf 139100906021021)) (node (lf 108807751488355205487820872) (lf 1080983764853276736) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440927) (lf 115461539463250) (lf 3440927) (lf 3440927))) (node (node (lf 103914386137229) (lf 119857706909760) (lf 1099008059235991608) (lf 103914386137229)) (node (lf 57729259987013) (lf 1008892084880932892) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255348851) (lf 105012755988492) (lf 8255348851) (lf 8255348851)) (node (lf 3195211) (lf 8707628891700623392780) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1646737) (lf 3506557) (lf 891794097059708948) (lf 1646737)) (node (lf 1053944578863022218) (lf 9297861653864642740240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 65426781003847) (lf 1135039055815114796) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 12818645028) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805715085) (lf 1134996726496591896) (lf 115455700910116) (lf 10805715085)) (node (lf 65424633258023) (lf 9150666003643397701648) (lf 65424633258023) (lf 65424633258023)) (node (lf 942181) (lf 8043681236124437119030) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 134155384815672) (lf 8658067553) (lf 8658067553))) (node (node (lf 1261025489527685140) (lf 102266662314042) (lf 945849387216158762) (lf 1261025489527685140)) (node (lf 11806208975238779568160) (lf 9150512885654113337368) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943787) (lf 9298122893429356281928) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 134155384815708) (lf 3244331) (lf 3244331))) (node (node (lf 86441664369572614215221262) (lf 1008916280780783688) (lf 909834883848290372) (lf 86441664369572614215221262)) (node (lf 15772278987) (lf 8855419025868775440412) (lf 15772278987) (lf 15772278987)) (node (lf 16309182643) (lf 1004418175020449804) (lf 16309182643) (lf 16309182643)) (node (lf 3342675) (lf 846753701934104588) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1062926485121990668) (lf 1597573)) (node (lf 2214797329) (lf 1008923977362178134) (lf 1062964968028962898) (lf 2214797329)) (node (lf 131405532717255) (lf 136351522422828) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114405) (lf 882786897200971796) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155085) (lf 107212047745040) (lf 93462246801444) (lf 1155085)) (node (lf 11142328850567594819598) (lf 1008905282241953808) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843353) (lf 900819993112412214) (lf 1843353) (lf 1843353)) (node (lf 114852675792889672121417788) (lf 115461539381286) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161436819) (lf 981891931620196380) (lf 115454224302118) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 963853888912719896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1116994970222854202) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 122608700588100) (lf 3318163) (lf 3318163))) (node (node (lf 12550643867) (lf 981884785264377910) (lf 9003074055346641010738) (lf 12550643867)) (node (lf 1646789) (lf 963856087935975452) (lf 1646789) (lf 1646789)) (node (lf 1135039063399416036) (lf 9298167932724164952142) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 765688905285795852) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 1098959680723795988) (lf 4630683653)) (node (lf 417827) (lf 1135030262339436640) (lf 417827) (lf 417827)) (node (lf 7583899665) (lf 1135009369000722476) (lf 7583899665) (lf 7583899665)) (node (lf 16712130743) (lf 1098959680724262932) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537246853) (lf 1008895936393117712) (lf 108856349229092) (lf 10537246853)) (node (lf 11289920813158002606098) (lf 981863889644290064) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1126021967331868874) (lf 1008916279774150728) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056887) (lf 1004410480452206634) (lf 1056887) (lf 1056887))) (node (node (lf 12147925139) (lf 13086752812) (lf 8707664936990316838954) (lf 12147925139)) (node (lf 35738222026797) (lf 1080962876816883736) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274567) (lf 981894675969933376) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 1062958370959122502) (lf 3293461) (lf 3293461))) (node (node (lf 85835946946058649289785356) (lf 1080966176089964602) (lf 945866977925742648) (lf 85835946946058649289785356)) (node (lf 113812943986823) (lf 8264961085922410414108) (lf 113812943986823) (lf 113812943986823)) (node (lf 8855513644349823500462) (lf 9298276029010826690656) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227973) (lf 76972793577484) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1630343) (lf 3375481) (lf 1098959680723943444) (lf 1630343)) (node (lf 25841543503883) (lf 9150269686876188377104) (lf 25841543503883) (lf 25841543503883)) (node (lf 8929206034056095482002) (lf 1117005965339246636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 108864469516324) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706443) (lf 837759151089598488) (lf 1098986069003108388) (lf 13892706443)) (node (lf 134702859460757) (lf 9150512881256066826256) (lf 134702859460757) (lf 134702859460757)) (node (lf 778319) (lf 1117024661063794800) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 105015977410616) (lf 2056431) (lf 2056431))) (node (node (lf 10268893331) (lf 95668450885678) (lf 9002857878166480322602) (lf 10268893331)) (node (lf 138551150198940) (lf 1080947480969347096) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925227) (lf 1117024657037197376) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 122609640210514) (lf 3178789) (lf 3178789))) (node (node (lf 846764701413228684) (lf 131948912050211) (lf 8707746011679214305340) (lf 846764701413228684)) (node (lf 13490512069) (lf 7600959364060951412764) (lf 13490512069) (lf 13490512069)) (node (lf 7986896947) (lf 765688908842614796) (lf 7986896947) (lf 7986896947)) (node (lf 3342667) (lf 7748434228663000907788) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2885787659) (lf 3408255) (lf 945837292588253204) (lf 2885787659)) (node (lf 59926403964965) (lf 79169132527632) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248573974) (lf 8043600166933097791534) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 129749620613156) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 783715955829489692) (lf 134148203970596) (lf 1204243)) (node (lf 104465887019158) (lf 810733705034432536) (lf 104465887019158) (lf 104465887019158)) (node (lf 106994141370981130044981282) (lf 9298059833138968330294) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 122608163717180) (lf 8658034753) (lf 8658034753))) (node (node (lf 1261038684137005076) (lf 113262785364046) (lf 1062942977796407338) (lf 1261038684137005076)) (node (lf 11806492703664705568800) (lf 8855401009271242670104) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9224444023324234301610) (lf 9298140907827865796680) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440941) (lf 134153237332072) (lf 3440941) (lf 3440941))) (node (node (lf 1564833) (lf 1117002671837872200) (lf 9003074065242245660740) (lf 1564833)) (node (lf 8634058124478159274122) (lf 9298167905236374257692) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867109) (lf 122604942589964) (lf 68727597867109) (lf 68727597867109)) (node (lf 3490135) (lf 7305793435686459179020) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 891789699013197836) (lf 286725)) (node (lf 1826971) (lf 981897979403911246) (lf 9003074066341757288518) (lf 1826971)) (node (lf 15839346884) (lf 819750793317302316) (lf 15839346884) (lf 15839346884)) (node (lf 1675407238955417700) (lf 1099000914021089292) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 80396297311661228071944203) (lf 89619861889040) (lf 1098959680724336660) (lf 80396297311661228071944203)) (node (lf 59927477723173) (lf 1080943082922672144) (lf 59927477723173) (lf 59927477723173)) (node (lf 16577650839) (lf 1116988373153087534) (lf 16577650839) (lf 16577650839)) (node (lf 2072701) (lf 93464864047142) (lf 2072701) (lf 2072701))) (node (node (lf 3422740499) (lf 878301993364799516) (lf 93462246801446) (lf 3422740499)) (node (lf 66524816023607) (lf 8043483061248158040088) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 8265105215404137693238) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 1098983325056270396) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805780629) (lf 123158390014048) (lf 8707709977384637136946) (lf 10805780629)) (node (lf 680003) (lf 9298140881439586730008) (lf 680003) (lf 680003)) (node (lf 13429734148749317144620) (lf 9298239987019668127816) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3506479) (lf 6272559594774731063308) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1204363) (lf 3309923) (lf 846758097832935444) (lf 1204363)) (node (lf 6510092321) (lf 1080983768276009050) (lf 1099008059235991644) (lf 6510092321)) (node (lf 1071978770998050958) (lf 927841584031383596) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549813) (lf 945860935041040404) (lf 16980549813) (lf 16980549813))) (node (node (lf 9887580933094851559428) (lf 837759150552727568) (lf 945849385739436068) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 7379517363785671557136) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950489) (lf 1116994974249844794) (lf 16711950489) (lf 16711950489)) (node (lf 139105067180221) (lf 129757338239014) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10182728842672787832836) (lf 1116999920441557020) (lf 1062952873400696870) (lf 10182728842672787832836)) (node (lf 103916399583387) (lf 6715398552731947221016) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852630117) (lf 8265069188806141919290) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 1062957271447494724) (lf 3244301) (lf 3244301))) (node (node (lf 14698111115) (lf 1116999922186387510) (lf 1062952873400696888) (lf 14698111115)) (node (lf 1630279) (lf 1134992876326191132) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 9150566962934502342742) (lf 7449927727) (lf 7449927727)) (node (lf 3522875) (lf 909804095509135372) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 8707628896098669903892) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 1135043456478969976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728595) (lf 136347495432236) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 93464864047140) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 1116999919636250640) (lf 129749620293668) (lf 5301739535)) (node (lf 102816485367955) (lf 7600959357463881646096) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725987057755) (lf 1080977172347093070) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 122606955855914) (lf 1007711) (lf 1007711))) (node (node (lf 10268876933) (lf 119857706909740) (lf 909820588183715882) (lf 10268876933)) (node (lf 68723570860061) (lf 8043600154838469885976) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 963883575726948416) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 111057050501194) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736230924) (lf 109962102112320) (lf 115455700910136) (lf 85837127663781805736230924)) (node (lf 8486466157489772093634) (lf 7600896313666168111132) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8657969261) (lf 107764958093380) (lf 8657969261) (lf 8657969261)) (node (lf 3211591) (lf 6936741460621285212172) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253511) (lf 3506553) (lf 846758099980615700) (lf 1253511)) (node (lf 90068884532266470469812234) (lf 702640711002193936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443400341) (lf 1008926169741606956) (lf 16443400341) (lf 16443400341)) (node (lf 2056315) (lf 115454224359460) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 927848735823216664) (lf 1062958370958917668) (lf 1187857)) (node (lf 1098981675319574676) (lf 8265123208911926280208) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843297) (lf 900819985864589366) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 115461539381304) (lf 2023615) (lf 2023615))) (node (node (lf 12282159239) (lf 981880387217866798) (lf 8707746001783609655338) (lf 12282159239)) (node (lf 516155) (lf 8265042148516679974936) (lf 516155) (lf 516155)) (node (lf 7449960523) (lf 8265069196502723313736) (lf 7449960523) (lf 7449960523)) (node (lf 3326245) (lf 12818645084) (lf 3326245) (lf 3326245))) (node (node (lf 270351) (lf 136352529055808) (lf 909830484996472892) (lf 270351)) (node (lf 58829979639883) (lf 9298059818845317169180) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 860290892316508172) (lf 16846332147) (lf 16846332147)) (node (lf 3293521) (lf 891789696731381772) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155659) (lf 3293533) (lf 909804097522712588) (lf 155659)) (node (lf 1564815) (lf 1080977173353726030) (lf 111057654480970) (lf 1564815)) (node (lf 129755929673868) (lf 102266661453868) (lf 129755929673868) (lf 129755929673868)) (node (lf 136905641320629) (lf 122605478920212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624254603) (lf 123158389325859) (lf 103358119854116) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 8043564121643404345360) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1761481) (lf 9298059828740921819182) (lf 1761481) (lf 1761481)) (node (lf 68727329366109) (lf 14965735462) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403094675) (lf 107212853215260) (lf 1062942977795899430) (lf 10403094675)) (node (lf 1405189058262908952) (lf 9297861658262689251352) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1892515) (lf 9150593966940080570422) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 909834889686761540) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959660571) (lf 136352529547384) (lf 909824988243640370) (lf 3959660571)) (node (lf 1728707) (lf 9150666008041444212760) (lf 1728707) (lf 1728707)) (node (lf 139104396091627) (lf 8855401038958056620110) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277107) (lf 7453151215494289850380) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597587) (lf 3228009) (lf 945837291111481364) (lf 1597587)) (node (lf 15100813465) (lf 1135026965952036954) (lf 15100813465) (lf 15100813465)) (node (lf 7583948873) (lf 1116992771199516716) (lf 7583948873) (lf 7583948873)) (node (lf 8121147479) (lf 122605479362580) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652997286160605188) (lf 900827137522073616) (lf 1098971775351734308) (lf 9887652997286160605188)) (node (lf 16174669969) (lf 7379535378184181071888) (lf 16174669969) (lf 16174669969)) (node (lf 51133398278219) (lf 123157382692928) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 801734198536060970) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1243008891726479364) (lf 12080930860) (lf 1062958370958917670) (lf 1243008891726479364)) (node (lf 138001260044443) (lf 9150368770466037219352) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564517) (lf 8855446063959214129210) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 1099000917779185732) (lf 3375377) (lf 3375377))) (node (node (lf 51129237069845) (lf 107214866481210) (lf 107758314094648) (lf 51129237069845)) (node (lf 56630687883271) (lf 963869286773473308) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175194319) (lf 9150593986731289870426) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 1062926485121433612) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617368583) (lf 3178869) (lf 882786895388934164) (lf 2617368583)) (node (lf 56628540203047) (lf 810731505474273296) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512451469747699730) (lf 981894675969933356) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440393785) (lf 12818251812) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5301723143) (lf 878287699444989976) (lf 103361072824356) (lf 5301723143)) (node (lf 8929061901273753084066) (lf 8855337954478412857360) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1567320846489067610) (lf 1080981570393604182) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 115457138689183988937637950) (lf 1004418177570586674) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12147990677) (lf 131952334995500) (lf 1062942977796014122) (lf 12147990677)) (node (lf 68723570745373) (lf 7379535382582227583000) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642341) (lf 981902372551442496) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 122609103339594) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 113262784528448) (lf 134148203970616) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 9297996768450533867548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753663541484) (lf 12818645087) (lf 140753663541484) (lf 140753663541484)) (node (lf 3342663) (lf 7748398199865981878284) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646725) (lf 3375485) (lf 882786897804951572) (lf 1646725)) (node (lf 837765199679471754) (lf 8264843985735028801552) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443285653) (lf 1117015860944044076) (lf 16443285653) (lf 16443285653)) (node (lf 8255266875) (lf 12818546724) (lf 8255266875) (lf 8255266875))) (node (node (lf 9731956877) (lf 1080971123154092056) (lf 111057654333476) (lf 9731956877)) (node (lf 31339772796951) (lf 8855446040869469945872) (lf 31339772796951) (lf 31339772796951)) (node (lf 140752589668512) (lf 1080963973643763766) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105473) (lf 12818645048) (lf 2105473) (lf 2105473))) (node (node (lf 1253401) (lf 1116988376039227438) (lf 7748542331546732412970) (lf 1253401)) (node (lf 1564855) (lf 7896134288639582126104) (lf 1564855) (lf 1564855)) (node (lf 15906726091) (lf 8043744296414825070664) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 129757338239068) (lf 3326247) (lf 3326247))) (node (node (lf 221199) (lf 927851487487967304) (lf 1062952873401057340) (lf 221199)) (node (lf 12175328519691862294538) (lf 8855364982673246896156) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880243) (lf 909804096918732812) (lf 16577880243) (lf 16577880243)) (node (lf 3227987) (lf 1062926485121597452) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 9002956940865608237068) (lf 1138821)) (node (lf 2214830097) (lf 981902377450422358) (lf 9003074068540780544074) (lf 2214830097)) (node (lf 7449731147) (lf 117659824472108) (lf 7449731147) (lf 7449731147)) (node (lf 139104933028069) (lf 860290892853379092) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 734172510832263184) (lf 6979633188) (lf 13624369291)) (node (lf 61026049810471) (lf 900818891184865296) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711868569) (lf 9150666020136072118318) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792889672658419804) (lf 122608700391462) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 107756703383590) (lf 14161207443)) (node (lf 67623924949035) (lf 83567179038744) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 981886979388473402) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 1004418178778546244) (lf 3219847) (lf 3219847))) (node (node (lf 6107389979) (lf 100066497396790) (lf 1098976173398655026) (lf 6107389979)) (node (lf 11953940559313576148996) (lf 85766202294300) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175177957) (lf 9150566958536455831630) (lf 16175177957) (lf 16175177957)) (node (lf 3424567) (lf 8707529812508821061644) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 1098959680723779604) (lf 2483134469)) (node (lf 303139) (lf 1117015863829921888) (lf 303139) (lf 303139)) (node (lf 7583948817) (lf 927843783054671916) (lf 7583948817) (lf 7583948817)) (node (lf 16712130803) (lf 1062930883168428052) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321394720901) (lf 963877532305375248) (lf 1098976173398310948) (lf 86321394720901)) (node (lf 32439284424723) (lf 9297996761853464100880) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357961242) (lf 927851486481334344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703804) (lf 846770194809847850) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268876947) (lf 100060054863916) (lf 1099008059235991590) (lf 10268876947)) (node (lf 9224227824150619963546) (lf 927840489486008344) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 9298239979323086733370) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 122608834805830) (lf 3178773) (lf 3178773))) (node (node (lf 51129237020685) (lf 981886984287633466) (lf 108858631045176) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 1135006072613863452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 9298276025712291807322) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 846753699786440716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 81370034929684) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 7600743184681767469072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16309248211) (lf 1135017065582231596) (lf 16309248211) (lf 16309248211)) (node (lf 70926621024313) (lf 107764957872164) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 11745239183) (lf 107214464548888) (lf 909834881834975268) (lf 11745239183)) (node (lf 103915996995733) (lf 8043708236831480463376) (lf 103915996995733) (lf 103915996995733)) (node (lf 794719) (lf 1080987067951743072) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 122607492726834) (lf 2105567) (lf 2105567))) (node (node (lf 3691192343) (lf 138551552344108) (lf 846770194608521258) (lf 3691192343)) (node (lf 139100905971869) (lf 963853888912883736) (lf 139100905971869) (lf 139100905971869)) (node (lf 13282196226605860044900) (lf 1080987063388209216) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473695) (lf 115455097012306) (lf 3473695) (lf 3473695))) (node (node (lf 6936696433977169445004) (lf 119859854393408) (lf 7305793462074738245692) (lf 6936696433977169445004)) (node (lf 7047028807) (lf 1080949679992602652) (lf 7047028807) (lf 7047028807)) (node (lf 7852679251) (lf 122604942032908) (lf 7852679251) (lf 7852679251)) (node (lf 3244363) (lf 9002776796880513089548) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1646745) (lf 3539325) (lf 9002902902068126203924) (lf 1646745)) (node (lf 8633913991695749628042) (lf 783705503087034384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248672326) (lf 1135043453861691436) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980599003) (lf 6980100132) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187981) (lf 1135014318682636312) (lf 1062964968028782628) (lf 1187981)) (node (lf 65424633159703) (lf 9298239956233342550032) (lf 65424633159703) (lf 65424633159703)) (node (lf 876647) (lf 8265042165009354391606) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 882810542942093372) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330428900450345598996) (lf 12080930880) (lf 9002956957358282653738) (lf 10330428900450345598996)) (node (lf 11806492703664705601592) (lf 9298086838244058185752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250187) (lf 8265123239698251857992) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 129755190755432) (lf 3309867) (lf 3309867))) (node (node (lf 1319067) (lf 1080973872671359048) (lf 107759119597636) (lf 1319067)) (node (lf 13893197963) (lf 9150566931048665137180) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056519836713138) (lf 122604942491660) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3359063) (lf 846753702739410956) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1098955282677825548) (lf 1138823)) (node (lf 4362346521) (lf 1080981571400237142) (lf 1098993765584797778) (lf 4362346521)) (node (lf 113813078204559) (lf 138550545711148) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205941) (lf 1004410478975811604) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 24740152582155) (lf 783715955024183312) (lf 846770192460890148) (lf 24740152582155)) (node (lf 91277957943849737030778894) (lf 1080962876280012816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2040009) (lf 1008906384169500726) (lf 2040009) (lf 2040009)) (node (lf 114852565098911132447113276) (lf 122609640030246) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7748434236364146507923) (lf 1008895937198424092) (lf 6174474278) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 1008889885857513496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 1135009369000771642) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 107764958167108) (lf 3326211) (lf 3326211))) (node (node (lf 14698127515) (lf 1008906383028650038) (lf 882808885621522488) (lf 14698127515)) (node (lf 15369576645) (lf 981870486713892892) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 9150666037728258162766) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 76969572335628) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 765693304271880212) (lf 4630814725)) (node (lf 1400995) (lf 1135030264486920288) (lf 1400995) (lf 1400995)) (node (lf 7584096273) (lf 109955995140140) (lf 7584096273) (lf 7584096273)) (node (lf 16577880279) (lf 1099000914557960212) (lf 16577880279) (lf 16577880279))) (node (node (lf 702640716170477700) (lf 1008913528579162128) (lf 111055640920100) (lf 702640716170477700)) (node (lf 11289920815357025861650) (lf 1008885487811166224) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 999919527894007962) (lf 1080973873812209736) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1056879) (lf 93464864456746) (lf 1056879) (lf 1056879))) (node (node (lf 86321931657349) (lf 109962102112300) (lf 9002812842170206535722) (lf 86321931657349)) (node (lf 35738222026781) (lf 1116991673835913240) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 1008916274136809536) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 1062972120894373958) (lf 3326229) (lf 3326229))) (node (node (lf 85837127537679366701088780) (lf 1116994973108994106) (lf 111056849027128) (lf 85837127537679366701088780)) (node (lf 127008023060679) (lf 8855256896282189807644) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 9298276037806919712880) (lf 1974385) (lf 1974385)) (node (lf 3260741) (lf 1062926485121449996) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 7231970434992514236436) (lf 13355835527)) (node (lf 58827026571307) (lf 9297843639466133225488) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728709) (lf 1135020364117164076) (lf 1728709) (lf 1728709)) (node (lf 13872528070710259417144) (lf 108858027065380) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11745222791) (lf 89620398735384) (lf 909835981346619428) (lf 11745222791)) (node (lf 103366241173652) (lf 9298086833846011674640) (lf 103366241173652) (lf 103366241173652)) (node (lf 1843423) (lf 1135039059573309552) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 107764957872184) (lf 2056415) (lf 2056415))) (node (node (lf 10268893319) (lf 107214061174830) (lf 7305793452179133595690) (lf 10268893319)) (node (lf 1135011022429913244) (lf 1134990677303099416) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7449976939) (lf 1135039055815114816) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 1062964968028889170) (lf 3195173) (lf 3195173))) (node (node (lf 846763051944411276) (lf 131952334995520) (lf 9002893916859104002108) (lf 846763051944411276)) (node (lf 13490512069) (lf 8043681221830785957916) (lf 13490512069) (lf 13490512069)) (node (lf 8255332435) (lf 860285394758287372) (lf 8255332435) (lf 8255332435)) (node (lf 3178833) (lf 801717706465624076) (lf 3178833) (lf 3178833)))) (node (node (node (lf 5033271307) (lf 3441023) (lf 9002956945263654748180) (lf 5033271307)) (node (lf 33538124898317) (lf 900799095143497744) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134471) (lf 8264961095818015064110) (lf 14430134471) (lf 14430134471)) (node (lf 16846250203) (lf 129757338239012) (lf 16846250203) (lf 16846250203))) (node (node (lf 1543675923) (lf 878297595318222876) (lf 129749620686884) (lf 1543675923)) (node (lf 135252682399922) (lf 6715317487938654404632) (lf 135252682399922) (lf 135252682399922)) (node (lf 1892581) (lf 7896134305132256542774) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 105015977771068) (lf 8657969249) (lf 8657969249))) (node (node (lf 10268893333) (lf 117660831875158) (lf 1098971775352242218) (lf 10268893333)) (node (lf 1597507) (lf 9298122867041077215256) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 8855446071655795523656) (lf 1941613) (lf 1941613)) (node (lf 3457325) (lf 134148204068959) (lf 3457325) (lf 3457325))) (node (node (lf 1826977) (lf 1135017068199903304) (lf 7748542346939895201862) (lf 1826977)) (node (lf 15906463941) (lf 9150666010240467468316) (lf 15906463941) (lf 15906463941)) (node (lf 13724936103172250681444) (lf 1062954524816015372) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3539287) (lf 7748515293456293724172) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p34176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fea3e8c8630fa121564398870900321cc400479f90e61e7a3bdc8730ef5208e43d88228e3f21ec38f47f790f61fda3cec87b0f391e5643d87949083210442a480d908220323cdc8410f35202e42d880a8fc7216c3f147d790b61f5a393c85b0e4d1f8643687e08eb721ac3ad471390d61c4a3f5c86b0fd51b3e44086ce90f32214367482990fa1b3a413c8830d9d209643f86ce904721e436744fd904a13f2410c82309f91d6e41084fc8eb320a427e4757904e13f20fac75903e91d563ab81f48ea31d6c0fa47238eaa07d238fc75103e9021e391808680271c7c009471b8e36004a389c71300250c661b38318863b0d9c18e431f86ce0c7a25bc4d9096d11de26d847688f7136c23d447989b611e223ec4db08f90fae1c283ea87df0e141f743e9870a0fa2228c38708a113ae26b84eaa5df08fc97752ed844e4bb2973c36d25cd499e2709266a5bb08fc96e529d86da4a7296dc0bb25b54a8e38192a2a59f15a496752b38bea4aca93ec38124f9092e295824aa5430d9c950529587064a52953c4e1254d0aa61b882a888571394215426f847e09ba139c23f04e509c611f8270897b138425e43fd871a0ff2919c24124651096272842488471394211442989ca10a217fc36f05fd0c0e1b7830286730db419c433386da0cca198c36d066109d611f8274859b090416642d184820b4222ec38f08b90f361c583cc8917138c24542fd86de0bf2180c36f06010b5612082d4859f090416742d384820b4a13bc23f04ed0f3e1c583ce87970e2c1e543c787160f1a1e4c38b07914be62d7923c898b138426244c189c2130225fc4e1097d130e27084c289df137c27752d3847e4b4a0f0c24103c149fe1b7927ea5ef0af495c812e8e87218c3a147538ea607d297ac03d07311ff640e87fc8f2f218c3cb52f38c0a0e64978c7c110ad4bbe150809104e519ce12086790ce60b5206fc0df01b600c21ccc38107314bb626b870309d54bae33b86b2a5d3086419f818f03811d3e3db874ea5bf089c96f52e78cf20cca972c5ad0b56146a971c36f02c20bf2430c86310c14b8636986db0d6134761c0803d025a4b1c1cc4bcd9a3a2f645e6833d17494b7e26b870309d64a9491c52dd871a15ec28d4d1d9a3a311c19f8c3a8b1b011c2c6433586da0cd215ec23d057934761a183491a394a7633c83348e431c1c94e429d818a0a722a1c5430bba0bd427e82550e4220a296dc22b25b30d5496a433786da0cda96bc36d0cf20cda96ac19d03b94b4e2bd809904e9328e291855a993716e42da851a967f08ec03e82668e2b0a0c38a4b33a4aa1c92598cb311666326c1858ca296670c141848cb296632cfc598830716651dde1c285690eee4b3a968c03907354b3e11d808504cd0e6e294839a8e2b14a42b28381047601f401c87148f8320443e052cd820a00ec93c92cba4e204b239ec8110e794b261c081b724fa4a64963c7c30e7f1ea439f52c5845a1b7c36884eea58714242858684a5831b7436f83b90845109e26f80d9084d4afe2d1836b018a0a6a1bdc6f506ca089c1a5837aa57b1bdc1bc52bb8a4e1a442c552b98f121cda95bd2ad0e0a1bb295ac38b09ca138c1e7478990d61e22959c11d08b90be61b482f8a5470d9495152b18f561e0643d8780a55f20543a4c8730e914ab633a86730a354aae33b86b4a553064425c526189ca038c93052a78cf6115c26052a58f66206e40e881aa547089c1be52a18ce2065c18e529f86da1a0494ec5ab0dd94a6e30c86b283c317d408e82d083bf077c0fb81e0a533040c09752978a4a092294ac54500ae0eda949c7070d614a4641c8760a51f1fdc43d8740a51b1a3c2c5439387020e4a945c68f0c0d092e11b80370512092a944c5630b0d4a1e1c0839aa50b15941418586872f0e5c2c592838f7a20e642d8838a4af074c92b5281906a161a38ec7c10e3a1dc63b282468e2b099c3b887150f720e6a93fc64702d60c023e9c7d310d61ee20c2c18502fe084293ec52d007a0e6a93dc105025d49e6297824aa4ef086c0fa84eb0ea221ec4095275870e175c0828450a4e704bc938c7630e77210439d526f815210dc2c3526d8fa621ac392526b82f6197c934c745103a219a933c6770981163604680be8b1316342798588a4cb158c2c552638c0a13e42ad525f89ee1562003c007000a497a92bc0f9017d043e087810d04211da629f925b0ab6495c3b452618b76109a35cc4e50b7610aa35bc6b70da21ae2927c24105b648ca004c0090006493a92fc5d905791dbe27284268e431c843b747cd8eda20443e6525d90d61f4a3e2c7150f89496e00380010a7e094a92cc7c524af21ac415525590d61dc23f8c7c70fa91c6638c87f0a4a7002400092518a7a0ed2416c55b0e2f1c5c416478f8e321e3a3e3c7170f8d493e2b183eca49b1f5c42d87ee8ed71dac436878a8eef0fb43ed8776a4971f4c4358834a49321b43b547db8e3a1f6a3b9c76b10da1dca923c6f90cb9491643587688f1b1e343bac85b0ee9490e29f855a8e6720640b4c8490e6505960b28169006149060b38163006148fe0af815d006148f627083f3084d48ee3ce887b10dd48e61b2837aa46f018c0358030a46b028c0765233822217ac168523183f208040ee45ff8a4219542ff522f83f6080c0ee4247846e091a916c6d90da2067419a439587020e52915c22706f1) (ReplayFast.packedGroup 6 0x1b549e4486b99662ed49d093cd19c22ed4659821918f24c843d987a9262a337438385990d6a10349cf86670cee21aa98acbb5087210cc6608cc9262a13249e753d9899a4b7a9ebc34926f54f563a187af06f94f4e2bd876ea4f349e455093d198f24e0c66e87070b324e1635a86dd0b9d4e0e21f9384a68f4d1c66c533d8cee4cf29b5c707270549e66708aa1279a33645da8cb304324d343d987a927a2337438784ef03f64f4c93c936aa7a7132c66992f926d712649b58cc8a7a34f349c253cf99a60fcc1ce8408a79b2ed465993cb84324d343d9881b099a4bb29e4c98f131a13249cf8cd30806068c21283bd00614f1e38484eea6cf09cc137857b26cd4f161de8428a787077c35b93c188de10429bdd239038648ce3a687b2816f4dec1cc40b1833a4b5433c8211066a076c05880b724661aca9dfc199033648da9cdc18f27354ef60cc819b00614e6e1a3939aa777055c0bd53b9833a4b5a919d24124654ede0cc813b03b54ed636986db0d694ece38486790d694ec625f846303b54ebe31f86eca75b19f419a85ef8bde1bb29d5c5a905354ea62ad93a78e2e1d7a9d2c75d0bb21d6a97dcc79098e4bec0ee53a3831e0cfc0e1534d869a4d32319c3470c654e861a48c1ca73f31e426486b50cee334a9cec18f273719ac18f53498e1e13ba99fc57104e131e69a482b126924cfc63c8cd927331c3c98653578dee4e4a63ccaa10676089421a8cc919664c843d5879d26ae31e46705357a67e1a1c1ad819d26ae32cc19d9397898e4b7a9cac39d080d4e4e91c869d10aa1eb209fc13f026600c263cd33f183a0d54653934906764e3c66982ad0ce2065c63c938b84b60c7a9c4d2f907e6038406e84bf08b200c29a4d33f271608b466e898f131a13bc36a86d90e124d2455080bb06b606740ec8427199210bc9c4442789be109c06c83f7021e48da9a4d38b269233729c8c70926194e2e66e938b19b14e3e33b938d833e4cf29c5c43f08722a849c4c07519814e1e05e814d03b14cfe5da938719ba32cc10c836105622a8460e80a3055a31e499f8cd90e120cec2cc84ef03f208bc9c483751662173c3718302a713031465982190f661cd4076538786c24cfc66c938726fe2a829c3d33f270b4d2466c53698322063c6698ca70cee4da241bc717106d4cfe1b0933f19ba0ac43838aa1270710d466493818b324a2a99fd33f06c14dfe384930ea6fb09249bdc7670f854de61bc9377a61605ea9bad24106054dce34184c4a6e3114c262536f8752220e31a815b08f918ce335818f06ce133437a821b09ae204c40a879d0e92215418f831d0382070c34e869b110601f42b285d90206161c41a92550f121d6c13282bd0c66169c411536d82c20c029b5c43119814da61f993678352130a9b2c7490ea54d8e3a78876a6c3065c338831ea6531e043ce932905354d7e30886b0a6bb0e74205535b82c20c0a9acc3bb0a354d5e669868326794d56387930ea6a716c42e75351a64a48e29a7c15902f54d3637b9238a69715fc2085345a68a2a849a4c43d268f12646605345976a32cc99787b30f521264660842f1992109c1f283f319a64d0e0c884cb268319a425c533f976a10cc664933f0992334c33b83f3098606a41ac533f99660cec96f533d87e6130a99dc28904964a442c553398452050c0ec533787ee026a99ac3f324c14c2642187810f3a4c2414d533387e64cc60d4868309854cbe10c932d8e0248e2995c39d08214ca6362831ea64f167c14d53258e6a1eca991c77f0f614c863819238a63f166c31186b0a63b4abc0e1531b8322070a98cc46908214c5e06c92f8a62b4b7c65953138cee130a988c6bb247121363da884ca61f08c4277530d845a13ba985c7450f654c260f7831ea60f12341e653058e321efa435ccd307ca21aa981c4eb0d3a4c0642a8814a5ff215434e52798b5e4be493c876ea5fb208c40952fb833e334a966c09101321dba964c05900b6084295ec13b00614aa60fa8826a5371dec14852998b5e10a294bc84109f94a3605a8030a51716bc2e7527999a60f9493bc66910d5495e37a9251899a13aa91ac159110148ae08e85f505a5221642a86a091071a6c293869c9103135c93b439787020e5a2a1c2390a8521fe293928a90fb149c946487b842e48d2390c6750e411dde0428776853b0dac14e487386ca4af2438c23725990e6e1c0839a90db00f4964486b89b24aa2431c38324a1216e01d9278909308dc94b481d8082495a408c03d25312016382929a857308f415c4243846e090a1bec36506f90a6e1b5829a84cf08ec1334265847609921f8c38507e10ec61c183b0876f0e0c1db42fb86d20bea12ac23904a9094611c825084a708e412942578472095a1f6c38507d90c6e1b3831a853f0dac14f429986d60a62124c2370491091611b8244857f08f415f42bb847a0aea3dbc36524550de61b2837886ef0d941bb437586ca0dd2227c387089d0ece1c183b2876b0e0c1da444b870e112a226c387089912e626c84b88ea31edc3a847b58f6e1ed23d3c7b70f4d07d640e81f48e9b20743a647a9903a201239ac81d0e691d1640e874480271ea400947678f521d9a396c7a90e591e4e3d487928e37204438d480f9022203a3f3c8110fcd1cae408872a8fe720443f940879092021a423c849108d1e1642487848eff21243bf47fb90c6)) (q (ReplayFast.packedGroup 6 0x922a35ce410a6200eca34c7c1250d3a4609786070d0e3a42a33c3d9073151861a38c3298f70dbc1b88b2998f60c245944e9183560db40dc835d1d213a2e2ec94611d153a7608281031d3a3a2ca32c36d06de518e08e85f505a951861b6836f0ba2175c16a811d1d39513e121944f01511e36001800504ce1e3415f545f84961d8441c852b0b0d51766ae830919dd516e1b68371289951666238305185d515e1b68371267d51560ea8358a8a717ac167545180fa02b2a27c7270ec15136046826ea89706dc0975449825a49c44245447807604b4a22d2710491510e36c86e7288311a4332543f87aa14f46515413807e504aa1ecb3b1672131c5a0543b993a2cd41828caaa87311ac74a5437848e50d6302943390821d8aa18c5d90c0935a61b3866b1045359e6b494311ace10dc5665431887e10cc5634d69959e35a421a8d7e95ab00fc38e83928be717cc21d842d15a917ce57184311b1917be2f985eea85f19ac34e42cb8596047c2f482e4a85b00ec121542b8c22188c64d54298c5e056423e5427817608ac0ee528d83521a0c26040d58dea4a32069c0d301aa00c2a12c22f278d4c96992837ca847063ca10c66b063918d61ce847085f718d40ad82faa83f0d3c12d939ca83b13340e1541b82b218bc23d541990921d9c3ac5417856a50562fc82e6a82714c41cc5411a48200c41618300a81f118424553ada75a10e42198d6aa81b10e42168beea81710cc5f154099afa10e46da531d84360644264931d09d5501e18481570c620bea5d3d40518d613245d35405898e13345cf540382d6122aa00c4c7161d4ffe110817aa7fb18bc32e53fb8332075a08bc11b022e0842240c48108e14fe60ee92d5033609d29fbc19d06a2075a9fac36d033a08429e2c0e10b5e4f126cfc19d066d2b7656e8d9f1b0a10dc6b54d9f886210f46cf4add95ea2b742178ad0a7e702f41d2841097232e442638b8488f3080c1d3841f08f2111c25f53d3a70e4bec01853ad9b0a10b46cf4c97a75a325c35b862700c94f0e13985b327a5325e9e19391192e4fc49f993f51b3610bc03a8d80a7eb4fcc9c893c327e210e421980751ad54fce9c893c327e236e46cf842d00ea36129f8d3f11b722bd421a8d9ea7e34fc421f84371b354fc6578843315b94fbe2dd80e308514cde06e9336a7d30cf412d9360a7b702d41fb8408992f4f6c64b85bb01c64984214838d07ee4fa496d53ed887e36029f4c35503be067494e8111048201740a68030a5b7498407185bb1a6b4b4c1544c97a7860acc96d93c3272201c403a938f27d235746dc8c73192e34d49f28db2a7d34fa46ac8c6f192a34c46d78b8b0e02096c19e8671032e087c9f5c31f27c248e29f4c4391a8631546468d2327cf35ec9f2c2272643096c19e8671032e4c849f1c31f27c31e7c3d652dba7864b6c15953dba7ba4f6a9efc08d27a14f762019260a7b74f0c05d82b2884f109c1cc53d18ae209ca9e7c5a3067a096c14787790efe1e043d8829b03ce4cb2958d2b105354ee61aa93b8a79b089c99053818e0e4e029e4c67906aa1ad29e1c7070b32173c36e86b5275b0d5c03253a184b60cf414787790efe1e043d893a0a74716642e753a185361afc91c539fa73e2bc46cd84311b014e7e9cf8add085a2b429cfc43b086a35aa9b3c19d25394d6666981a926ce0cda99ec39d0cee0fcc99e931f097a101c10184570b264d64212538382b618d40fa879905f1051e09b814700614dde38c8450a6d7010405f53698a6618aa9b1c57904e94d1e334869ca68b010c03c530182c60bf297dc1990276076295ec11105994a3627593010d35324606380c5192133861c7838d097d33760ce81da82bf08040af815d26724e1c9464cd387f6069c2614cc187e63302664c15b0c6a4aa2660c6d10daa32ce2618ca784061dba63cd3630385307629183989543011c05f498f86ce1e7438f831d02aa0ad4180498d8406130a435c72d0f85109e2ad80b18e2e1eea032cc79131e263443584271982334c550822b00ca32cc66484e501b230741a5833d19c2329c383836d0161334e9e88ce1198230741a58cb2998321ac2138c791982334c6708cd9817616649e14cd39982019466480d9084e16bc3b783e510d64e6466c8c791966089c99087b30f5208ac05d92f903ba4bec669818d26810196435822b084e4e6466c8c79131e26342168064998321ac213939919b22a84660936b19c133065508cc103f64af46594cc190d6109c9cc8cd9154210d46648c79131e263466080bd016a32cc66e92bd90d6109c9cc8cd9044a4c843d9881b086a332497c8cd3098e4bb266ec20301c24af40ed4cc1884e21ac9cc8cd9086a33242d7843b198231e44c7898d03be48bc0ee84290332066c1de80430061109e66e938315424d14664886b04564d1c66c84ef0daa1b6463c898f131a02ec21381dea68f21ac1158c79131e263421c8065998202ec0ef81dd008601949de5345885e10cc9a35315a6ee0df293cc36d27592ed602192c9006121ae5da8cb310d6336493c823109de1c24670834d0e1e337436a934490d74f346708bb51966086463c886b013a30741a493210f661d3498a8cdd0e0e166435a939f0cf24e8c653531599662ed493c886b183a0d2405980b9013a4f346708703043210e42198cc1199203649b4937b0992334c1f9933d0ede) (q (ReplayFast.packedGroup 6 0x9d2a7fc05704a553f61568272a9f70f5c43154bf80fe52faa7cc28910b553de27d8450a9eb49bc144852b048d1dc63958770a4df01fc2b1926ea9df15c4a7754e9850a53a2a79c12f0e761ca243ec0a707d610d4268483d90fa06dc41e873d24f553c637185cea9df0c8413a54ed8cee12f2a75c525048d53a60da9273048d539e28f8f4b29cb4e9c12354e380fe02a2a70c56329b717142c354d780fe158c1f64b3f8aca0a0c59f54d58b8a1562a01c73f02594b2e965824a8f1f025c04c83368f1b191ca0142678f1a13d4122875d24aa1e24133478d85761e343c7876304851dae3b5824884cf0aec15c84fb001e099aa66d473000d532629894c5807e09229bdc00728e64deaa55c6fd06f252463c9865ca6f7001c4298e0d1d9637a470d937b28d30bb476f537b8076040c97b8f2b08c23c4c78c85e3057a1e443c787f30ec6370c12484af0a56532297bc52f0bb2092415e876b8f121d72128d2f70eba092427a84f1057a1dac12852f7a48a1e24a484f63a69a1c7c3d54e8184324dea734c5312999370e0858dc29cc714c401f82469cbb14c401f8e4b8e3a4a1a6e1c5e308a13396a3b8826861f0bb41874ce3868230423c9c7b510d1001e4298e57000e393a3acc2bf0f261d6263dc21f06f930f637e865d10d21ed41be42618dfa0df212bc34d1879021e097873b0f7e4a1a027c2390102013c00940079c9638341768dd5000e13d4294852d1cf63a04a628e45010e095c1308e0908ce39a40858e62883712bc2284261820600f409692b90579095ea628e451c1a0bb41b6836f02de0c2c63d8ce304b6308a043d4c51c8a0db404383131ca61abc1ad835d05ba06ac7048103007a4bda043c36d06de32643108ce4800f392c0438e09000e042c2318e68800f3824003825708da3a0212bce0d05da17647b1400788da3a0470682ed0bb2001c3c4884f0c0a195473a40879c9638341768dd5020600f4a348e6901ee021c09687370f120af42ec84611d01021e01e81031c1a0bb46ea8dc302e605c40208257293e0f8472e8057010d095e6e1804d00ba3974043ce0d0a8a0e0411c836307a60e643dc87c5248a1e2438983b504ae0ae40ca8415083609840438754a9230944a46c4f9057951a601e81031c1a0bb42f18f63857a51a43c84853a922536c72b94e110a63a0416d82d91c123d8c704948d1ca5527e0b78078a91b00f494387c30e7e527a429d4911cae536c6ea94e110a65274a6a4853a8ca39a42eb8511291a39144298e7b2956398e2018e6f1cc602142b484af08a249341f754aba8ca39a42eb80052956382416b8e53250e1efc42086070d2639ba429c511291a39142b294651cd2175ca6b8e0905ae394c34882810c0e214c41c92baa9af519473485d729ae215c303868f1cdd5386a32836d06de4af416785eb08e1537e3dc94dda48a094aa6dd4911cae148c73a549f825e06e47375491856a527c298852f0a5637a4a488f2b1e4a0b6416d94c51dee386c75c803b1ec609e4a1687650e7a04bc0dc8f18a9b315942c354d78f8249f2a4fd49f28df00fca374f6381fa3d8aa6ac5f928ca11c2a4fd49f1e3d534e12782630eb55346a368858964f0c1c1858b26a91b0db41b8948ca99f1954302549fa93e533601f94cb90921d943e09466a93f519478983871bd2383429f823906da0dbc1b8949f059a4af416780271c361744288803b04ee212475c875d0eb615942b494c99e4a100c787549f9bd2532442482450076386ca2d82d7293d53266f487650ebe1cf438b804128ca3c4c706853f06da0dbca6485590aae0f4407b83d71e123b7c02e865500f23cac0b781890bd6386c16a803b020a049c01381ab26d553262df8371298f03dc15954c586da0dc42b8948ca9870a2412354c18aca21f2a5fc4af07dd52f612292910b0d52ee2e285632973161ca44883e9e9714f42e28f4aa96f02b42659264a4a70dc41594f4b87ae15626f6cde904f63ae23f8c5650ac63b0ca438f4a8013105400487f124a5376e6ed94871bd920de28f853d07ae17142ac88370b0d52d63f883eca967041409654b18d1e0e5aa3ac69528e952be1828a7aa95b339c1848d429ec704141b6836f28ca0b542f58f62a957040c0828e4b28ca39a2a54c4ab0bae192c30254a780fa01fc75c94871e1d52961848ca2a9470c241858c22a943528429285231cad528678f85311ce9527e75c82791ded52761b6836f2937044416a5499820604b2a49c03f29260922a4bc65500c952569d38556a9271d7ca1fc717287d02de01f80b7049152461b6836f1e56514c765548f85b23bdaa46c08d04ed522e03e80a8a9131d9c123548786da0dc4a42c57b013209da43fd43310fd520e9d38558a90315943ad547f8ad20fb2a3ec75d049151ee08285d7089d4ea629293a9109151e62978248a8ef137406881f494a329441838a52a893040ca2454398a5e3df2745c75d0f8a218a720c71b0ec938367458e0d1c8250e2a3ac52b048e4a449324e419c8251ce01f94718a6251be9be9286a8db1d9c124526f8eba1d943b0925d0e5620e493783eca46748cc0e0546b80fe3aa63b2872b01593a8629e83b09d3b11fc74ac05d07993a46042856907dd3a2e7508e4100763a54754852f04923a547548e8b1c8214bc74e803b0eca1d8c39e88411d213a56720803b08d23a54298946b0eca) (ReplayFast.packedGroup 6 0x173c1cd850916f61ee425984b10f8a1fac22784f90bb61ce41d88f3b00ba4ad21d8c4df09c613541db83b100aa014420c8a5f093e2b246d58da90b8e2c1e32c886110492b261108751100d297e26f84e3123335c42198d728e7320f439c486d907a3c8c2f0846d1c6a00f47b584611eba041426f84e309c21394257844d1b46362c38c87bf085a0e5241ec4690bc1201e20c84e910f1200e02b8545076917867c086e90dbe1b5c26f84e10bc23c8c4018f6b08be3d742008405073a3d3c7bd86b10b9e12bc34794091b61200e2f08f231f0204a479d8dfd09c607fc10384e109ca0f8c22f846b1ed63d7471a81d9036e200c7a784af17d62fc41d48bde900711ac71a845f1eba3dac01a951507fe3b1c7bd82830aca20f22f0cac910d9013e2ec873f0a5a0e0440881030c0e181410a81910bc20afc15e84cb096e0d1c0ab8803100e1e5c3d38751280e013c9ce472389be138c26a84e109ca368c6c9815b2836032c3fd872290db3e0429692870f861d9c1248e788be7192c25540738be63d3c039856310da3c8c7b58a5f1eba12bc58389191f02175c228800f000a0fbc3e9839a960f158c3f787190fae1efc1f78003073524665bf886d1e46297c7ae8073007a041448c4a5f80e621b479184e309c20e3c9598ed708c638d401e810312332e341cd486d88d23e0422f8f5d0bae17cc7a7846b10da3dac71a87d9095e04149bb486d88be3d742348f810be63d3c039857f14be1b7c36b84df09c212847b586b1095e1a3c3948d7d085a36c2394c563095e0fa2094c4e309ca21b2039c073025211a4791412980e611b471a803d02524a1c2988e78825301cc2308f5d08da38d401e8105171901ce7b58f8100e637f47bd84051e4614b40948e79007e4a1c3df884114be05240a185f31e9e137c27087291dae2d347ae85d7095e181c5d884cd19a11ca62ec86070d0e1a4c1b08f0282533c8c7c084e309c238d4238803d24fa0e3c95987c31dae1cfca4c40738e5201cc2308f5c80e711a42368f6b0be63d3c2578a5f013a081c99c8f23007201fc1c2807309c613842728e35036e0414250891917d604a45ef873707521c4c79d804d079121b602e83df07911ca67b58729006a00e45838e348e533e04a888e35036e39e42979445026117ce2f98f5d0e52118c71a473b85065302394d5171bfa138c270838d0be63d749598ed709ca1ca47bd856f07fe0ff47918f6b004e21b422e85e91f011ca6a8b8dfd006a5454763807d09c613841c685f31eba4acc76b810305063dac0db80ad0e521cec094551789c613841c685f31eba4acc76b810308063dec2008f230a52545a2f9c5f31bfa100c7bd84011e4614a4a888e35020a545e01e8b8d250d545627084e52a2702642bd83fc8be717cc71a95118312297aa1ec5eb05a5500e13d8e78a7570ffc39cc7391e4517ce08280350be63dec1ff8f231ed606dc094873b0f7e0e5439cc3d107a62d0479d45f3806a041409084471de217cc791846902521ce44058f810afe027437486d703fe081c2728f6b03b21a3c26986352563173ca0045f3806a04141c385f325a13bc60db8f6a972300f493e8b8da8061f0a067c01f017d032e06580cf0e252e1e190835a96ef51140934b4d89c61384a864b4189c6138427283c70792142400f83fc96730c841ac4b0788d63c8a582c6270d65297e7b586df0dae1b942708ef11672199452f86b3160e0d5c5a08b05170a13245864b059ed63bc436b86e51672199452f86df0d622c1c3598357168208342708b0516b20c1c1818b46960b13942648b050b3210cc5854b41841a137c3728b8b16b60c1c1818b48960f2ce436f86d714be1ac426f8b3b09ca2cdc2cc84331679297e7b584df09c250f47b584df09c22c1c36b86e516721994778820d09c62d0452f88ed1716053c255863516b64acc18383011691297e26f84e1160e07fc10384e5098e2ddc0a781d9017610d452f4b419ed6137c2708b070dae1b9459c86651de2083427188eb170a053c255863516b24acc1838301168d2ce67b584df09c22ce45a08627160f2c1c5a68b81099a2e1a5a6c4c909962e325a0cb391de23dac0ff82071682053c0ed4b41841a1b94270835705b20c045a08b4716b20c1c3108b849683137c2708b4116b62d24183862117152d062638b5f169a0c1c3108b9096733dac26f84e303fe081c2708b3b1672131c2648b4115fa1864236846908c212ac71a81db1e463d741e886af020a34747bd852b1cf12dfe2368e3496fb03449d54b1d87c2542a564c03f1cf117ce963812880e701cc2f984a1163917ce26f84e509c617cc5648d71086a358a039c2b100e52b9606885a9256101ce58e84e309ca2dfc5be8d8f085a10d46b9807315c92dfe26f84e309ca36346d4842f094235c25bec4e309ca10cc21c84a11ac52dee26f84e309c213946d18da50866362a5abc70106ed2c7626f84e309ca2dbc5bd8b1d16ae10cc5be4b5789c6137c5bd84e116f21ba436b85cf0afe16645bf84c716ae543e113834b2725378627184e101fa04140818df51bc217d422e550d871e4acaa85c05d079154260ac86fd06164c52a06c68303520cda9c9c6f70cd24e4a2f0c5e10cd60afaa05c35325395006a06940b17b92c1e583940116114ae608185d9025a4ae415f5507872654160588558aa071c3498755018622)))) (q (q (ReplayFast.packedGroup 6 0x12d472183031ca210dc21f853f1a0252945b844b5896a156232cc65908ca382a32cc65908ca020c03995151c9239cc38a846b1cb51c562b2828300fa147c1c080390e723a142318e6d25a21c543dc87c30f7a0c443f5872d10720e5c056858b1c9a132c6e1473b8e9e21e2058c0b119451ce61c0873b25064b4232cc4651cfd194e2eb94ce8bc3175c3024465810601cc23286530cb238e42f0853f1d4d178627285252a2a178439c803709be091c3b2875f0e561f0438b948b073215640738f290b7e0e746b3473987a22d0479f83d508d63ca21f3c3e707aa388232cc08308ca1964329471d9b6a13246dd465980e61594a8a85e10a4a536c01b85250e39194e04184652a2a00dc2f08ec900e63b0432985250dd21b5c2e785c50cb2162438ec83f0ece530a32cc4df09c2132c2668dac8ca700dc29284e109ca194c3b287610e5620e4056807b07fa1574a6d4653806e1494a6145e1851209ec7644465806e020c232827b00e614941ff951529963af2232c03700e614942f087c328ce11922f0c03700e61494a44446589c2020c272856f07fa01ec1ff803700e614943b88465006e149405485e10ca6520c123465389be1394218843b18b1178626f84e5086e10fc62c45df882a200a2edc52328cd00261eb80088b8f00e472d456798ba31bc21a8a888a8315c413a44b58a7e390a20bc2270e060df495292ec87cf138c27283d12a15020e0398083082e38bc712854107ce12c471043e79c7e38bc70f852100724a1c3dc925d00fe02740ff820703b20f9c20a83ea87cf17042908039250e1efc42087b90f8a0e146e084e309aa138425784b51c560e3c9598e13047a1764a18864d0ca61d6c2b383e7104e1ff42e3847708f60f5402a83b48b8f137c27184e51b1a13245f445c18a7e383a2a0c07308be38ac25783e30a8204a4710454189c213941eb84151ac913a63a0817a8963138c2728b1c802312bc1c294bf0fb21f6c38c875700221142232c53f1d2d11264168850882f11ac04e8408876304a479b435f8ae21672041c09d00e607fc103846d1c5e38940ec807f010638e41d884170892119470f852300724a1c3dc87c30e5a02b40dd835f1c311126717809d03fe081c0ec8e2b095e137c2708b9f18ce06eca028e190d5e31aa20bc07f08921fac7058525006e105c3b2872b0f8202b494381bb1c3e386423282d91c560ebc709447588c238aa224c75d1c16105e29283b7806e091a1d8c46d1c5e38940418e3900e60ec43ae8e0b006e21221d8c3b11c320a1470543b18fd602740ff820703b23894717835f05b2384c20484651c560ebe2578dc286bf1abc3f5925d06be118471584af297e370c2b48e1306423842041c07f00e6147c2b183af1c56119470f8039250e1ee43e187bd24ba1cb441c83ef01060a2470543af8ac60e14a5f925d0f724b441cdc4691c3d0e5e2f5811105b60b4a040c38125a20a24040408380fe52da040c0370a4a1c72039c83d010237f40398e7904f63b1ca8a840880e7020c1cb8073010207fc10384e103b22e7a1cbc46d0bc1020e2f08b7f01023bc46fe40739ed620f479180811bfa00e40418073072a1f0c39f85e109c613842578f5d071e4acc2338ed71c6a040ca2540739e9e3dac0408dfd2a2a3b1c03e8083107a3c8c01c83950f861cb41cd8e3500e63dec29482830aca02b4265839680e702046fe95151d8e01f441e8f2300721784039816f09c213942b7940307fa02b400b8027035606ec0a982dd1e050e6e0408dfd107a3c8c01c81b728065142041c83d1e4602046fe80390bc211842368f5d1ed638d425781b71e9e54549d58ec71ef60a0ca28886b0735020641e8f2301020ebc02e8082875f138c04083d1107a3c8c27283c901070f4c79d4081907a3c8c2f0846d1c6a00f47b583950f721fac92e84611eba041404180811e9e0eae257841508a213ec1f44081907a3c8c2f0846d1c6a00f47b5839501061eec3f087b90fd61f0c03983b102b211847ae81050702373426a95151d8e08ec20b83b709f20ebc1d58451002612cc04087510442087422143b7882e20f479184e108063dec29495151d8e159411d86e90dae173c2f084611eba0ec42368e35007a3dac1ca808308ea1efc40687b900e6056408283810bf2373426f84d509ca0edc3ad85df089212c42688d93042a06bc06587508963135427084e509d2208c42e8659096210cc6b2849f1b2d12c66d9849f1af1112627084e5083212c220bc83d1e4613842018f7b0a525454763856504761ba436b85cf0bc211847ae83b108da38d401e8f6b072a020c23a87bb0fc21efc40687b90fd604141c08dcd09aa139420b83b70eb6177c22484e9100e21e4258c5c11b29112626f84d509c2133c6d6868d0b8221e220bc47509f215041d58451096221e427485c70881020e2f08f6b08c23d7479d8083095e11247a740839e763a9411c87bf101a1ee43f5925d00e60ec40ac883d1e4617842368e35007a3dac2308f5d020a0e046e684d508a213ec2ef85db08fa1ffc3fe84491e9e0fa41f780cb082e020c413875109d20854268444987c22d021dbc3b10bc23dac2308f5d107a3c8c1c084af08923d3ca8a84031d8e3dec2b285290eb50ec641e8f230bc211b471a803d1ed611847ae81050bf201cc6e686e90dae1384272886d1e9e100c0478f7b07fa) (ReplayFast.packedGroup 6 0xea4317847ca52f4a5c30354c18a7a4ea2a5ec03f250d52de17282c706b952c6087816ca94b10bc6a443a18742524e3148538a91304641084885910a1eb2a41c63102ae49aaa40c70326f149a60bd92690cb951de0b58302a8cf10e45425451a9ba1d72a25c02100f1512654f94458862331aa18c54529fd508e21e842f15014bce08c92f2a83b0864a04c34d10e5200640087ac9d7b00dc3b8948a815700dc3b880aa98f3064463c9346838f0c8417241c5838a078c0e3473b8076091a0bec4d70e763af20bcc17d03ca05e20e0c1ed038150166638a9f086a335aa01c66509554f5e190835ca757068491b539d8dfa4de610f9378a597022c9655383808a01e29bbc05b09154d660d48338a69b352c21a8d56a5fb018424283cca5e70c8c16952d18c62055c95440cf802a033a965c1cd017d1dce3b982529ed7005c7b5464f8c9e208a95acc55061630fa71cc30716252cce71c8b3329154ace1938274a5631ed41bc52a5875211f2939c11105a149960878152a4c74bb495287b6a4b719c497e40af8c62197a055c0af000602aa7c0c43518b53dee0ce8334908b21844224f6b803e01e27aec11505a13d3e11581d69e9701741e54f3f8a7e0f642ac882b106649143e0925b07313ceea8283989e5304bc00780ac9e4702541394f038332047a2e3c3870b8d3bc629594bc9daf00dc9654ecf89b64e0a764c521299d0eae01b83aa9d8f00eca244ebd84365072756c21d27753a9e341935882bf07e40af4dc38436370a633c4c918cd3a9607b936a905b14cc4164b8d8a462e3274fc23729f13a6e01c92869d33147c7a54e978a524992749c51f29c13a3e1b594769c730a0c71c4e8d82ce0c0a744c349265d39e61a394229cab08649a6485b846e216a3dbc7030f6d39261eb83d921a9390e120823f1c7f0d6c1b0819d067138e603e856504c938d61fb80dd084938ae29194c485f318c417c4e2588a638826b3cadb1acd38860cf84c09c3f387c21d84311b25387e573842d15ad386603083c89c2708040fc81d895b72b6c7098431087a3662709cadb15b210bc57745738ae60ff256dc43b087210b456d4e118a8e0f2a707c05f042137f66a484311a7d376608187389ba714fc12942679c1a3bbc7618ed304f20c4c17682669b9b17bc1694dc5843e05da6e1c4c909d5370610c8223043e292a6dac80b0fdd36ce2d9851a9b570fcc6cbccc109de07dc0fd84c30dba1dba68ec21b0e064f5a651c08d04e931ae36a86dd0d61319e0c88bf18436070a5f5c307060a2e2a5f4c6fb27f9119632a84649763176415e4b9f89be13846bb8bdf099a35f25c6c3d525e9106e082841a96ff10cc6254b7b820a040c7674b4189c613842f4845c90db0414a23483d8bd618aa39cc03b24e609222aac1d50b190eae14494e6847b14cc2b8882c83671fdc42e404f847a3ab4027839b1c8614940d9886c847b013c1ee41b39d1e1954a49846b1d2d013e751823d009e0484238886d047a3a5c1ea81b30a460e643dc87eb24ba013c74f883d0aaa0eac74d4555809e3a7c11e8e97036621b41ea852307321ee492e87eb0f861cb45a087bd10721eec38b83830b82545420187391d123a9c2ae85010a2208ec2e285850bc6155434386951d1a192c74982d90c552d0641e8dd9036e17cc74d95151d12514413d8e428be712bca7b94be847b013c74f84691d46048443681ff040e0f5c11e8e9b080237640ec81b70dd21b5c26f84e5073a0ffc9588be0847b13842728415095e18d46b2404f809e117c74b404f8be60f4443683830a4606cc1cc87bf10821f0c39f87b90f12138c270838f25663a3411e8447107a371426a84611d463ab42ec804e8be721b422f8e970a4606cc1ea845f1d2e138c270838f25663a3441e84df08c23ab42ec8d1d25e605bc2f94723804e006405f41b3807e390a027c81125e6347430382bd035e06cc02784cd0e452c763ad947c95930d54359483d820a040c41e8e9f0bea3a3252fd2710e9d21b62588e9890d7520c1244851807653a241ec4e309c203f4082845d1d3d20b6357859c900f075455047db807609223acc789047a1d6c15f855d2a011d5e30c83608e9f00ec0964659907216122e0c4b10a7e14f474c4475811a09ca1f3c4e309ca542a1eec46d073701cc0418dd3073638e41ee83e708e90f760418dd3073638e40398e0b07ba11d62028e1e87bb149405b439b80e6382c29280831ba611d41cd8e3f07ba3894a8a84011c22387c13e8e2f07b200fca5843dd9c1608dc1cd80730a4a11d42e08e3f0cb20e1441088390b8a16143478e2e873701cc1cd83dc8e731384272808f07f911d62b185651c4a5454708439b87ce0e6a1eec3dd08e91c762928ad487bb15fc70580831ba601cc37486d709c2139438e8e1f1c5e100471284af0b9e17146ca8d79082a0f74710471d8a4a170401f83990f761c5ca6a47158afe101a32cc4e309c2175c2ec8e2b2a1a384a058c0b1072508ee11d851f2901176e38e8c008b8f042c2f18758896b0ac42ce44658a460e4c3df87bb10821c5c931408381065454232865907fe382c2e38e4909c213942b783fd00f60ffc0398e5b0bb61f0c3dd872d0e2e12d4a4580a704fe06ac1ec852309c213942b783fd004e005c72a818902a6394416b82dd1c9a3a142ec865525e512d61ec8523041a137c37284e50312)) (q (ReplayFast.packedGroup 6 0x1b8c2a6c61b0cc90f6e29f93a883830704adc859b05560ac4aa7857f0dba1b54371806301e603ec31386650d66153419d92df134e0f6c2db84c90aa251dca9f93ad079a38d22a8c9a70dba154421c89fb1af617d6aa58db28aa32e3c68894dd2901153669986dd0daa167c37186650d662d4464a8c6f1b7228d451c8bfb1b0217d419d83530f561eb42e88b091a621e743bd854d0aa2063c12d93cf063e0a34052866f28312c2e1f9842496131c042e4884d265928de1a4833f187117d651b8db3134d0f6e5ff843917c9070603a86fd2b7234cc15886e303820df491c830b0bea2c24ab78b0a8383192cadc86e3038251dc25540b9816602e492041c18dfa56e41ed84d70b3e0ac42fa81c10f5e21843cb87430f56192c2cd82ab2a9e0d942b5868701ce1b7436a84ab0c4e11cc359835304e203dc07980fb165a0b94a9b812108c62ef40bc84c9169618c4a97865d104614842ea8607109e1fac2258fe9218245245c1c27b1d792cb636e8241056a52245df92370992334c596843916ca11f467a4b2d9a1611f45c145f586160c1c5a543db856256e43d788610bea1eac3ce87430556553c36e86d50c4e1acc1a9806300d603cc07d83db024204f491b8cd3165a0c2c0bc4bbda80236cc491843912211f469739553253917d6a9a89f283831ecc40d87af10c20ac4adc8d3325da56f45de8349179a0d4c0e08121056215ac41682ab2a9e018c03580f301f60f6a0e0c6fd2b660c2c0e043db8f561e743d788610f2e1f4436e82e504820ad4ad094890062555c2fa8e3519a611c41d38b2d2b760e44185847d07b6154c68655358dfa28c4a9a899e979b1b7436a8b0496a334cc5a895b72ade2f349e6932d1b7156de5e08d0f279a0d24a2c8b2296a30dd41be87012b6d2cb6ade8b51165a4fa45c055bbab7a34846bb93e919152c2e1a4833f16292c265818b0b161156ce40d874d09d62d449748b08961710e45854b4b96862d2421c8b4a88ef18bc23b4bbd8dfa2ef45f0953517f12efe5df95b3087256eaadec6fd18563144a9a8c6cab772c2423e8bbcab731b5498755b797fe0d2463955b58aa61722ad9cb0308fa2eea5dfcb0b08fa2efa699d58d043e08645844bc99a660d041a68bc89a6734cc19f8bfc896f19a40c884cb096d2f065e0830516195686a4482d4a75b01acad04d0f97d6343a4d3d3ad1b72366c2178d8091e7269c47955b194ca2b12ad7ca99085a2a5aad6c4351a71568e02b8254a4a3053c0ef4aad8de24942533c4db0c5e4aa2532ca6514ce0d1c556556baad64e6aa88c6fd2b454d7ea88935f25c929961a0834d14c91c761ec871ca7fb1e4c9fe4d178cd2345aad5d489006156a60328a950616293a555ca9500ca0c1c5494aa58582530c19a4a5d808201e2528ca5d14a20c2c1848aa494bb2b0c52e83051555298e551834d14c5569e0fb84eeab4b10b456f4dfd9bfa2afa9afc6dd0daa4d7a57fcb01060e2bfa46dd55f060e236aad1c6f11ab5269e4f38305134d5586ad1956116cd568e21c842f16e1568692086eb0dd21b8c18095a10421522637586e9022a52229d5c1a5275556861208119246d567e28785150b79567637e8378aa9f0e2caa7559b97aa34641a38d5aab330d045e255978a8e0f3aaa7c38d2a9e565606c8424ab271bec37e8d56ab232d2c1838b5ca8bb5374a2e558f9a8236141858b68ab1b089c10d82211601562e7469410ab13330c65e84c71975561e2a383c69abf357c5eb83471a3556165b3830b1b0125e64bc80650616235aac1cb5b042a2f52ac0c30b166955fe0a98470aafb1bf43808d849767337c1a68bb2aaf71b7437185170bee116c018554f8a1a553aabcc08b01120842abbc049017d55d62ba8272aae7025410852b1a5621ffa0cdc2290282076c03680670332066c018824105bd55c60ad8880aadf0b04a61940aaadb08fc12089d526b226b2ab5d23b285d4a5e2cc8c6aa4b705541804e8f89ae496c6e1429f8c620dac0688e8f0f0e219c413829f015e1974336866f049e148494b4881899206444405569871e4a3451755678aea09c2ab2c7fd0f65558e02d816caac310cc5b0555f91c20c244cc555d928224fc28d555b88765492aacc0230795555e28585110b79070610a83790f5e1ecc3a1874d0381555622387fb28353c8e1998f230669554e0d28272aa9b553418055518b321ac2aa7c5130b7955361008338aa97115c1f984bcaa93011c0a955478ad61672aa2c19d06a20b0419a55438176077aaa0c62718d554fe12082feaa7b1b7436a86b2838307040bb4db38b6e36caa9dcba3069a31d2a9cc1a906b954de36e86e308aa18542fb55358aa654baa99cc3f060a3092a2cd4a328b154c646888d30a35254e4a889530a3525364a5894d0a3554be18380aeaa5b0b149b6552b833e0762a94c0e50421549e10d8a66aa4b2a042168a7eaa47024413948858de20d2c10f888510e554860ac9378aa3f1e7c3a9431b8cd60c6a439c34b061621caa8bd517095554760828738aa37117c2455519869a2e82a8bc4530f1954463118c6aaa030c8413854ff804e008407254f9858249faa7bc43f08662a02a74c05d084953861e990d8a903055ca4054dd86160c14688528fa51e05eaa6dc4cd069a498aa6ac12108e1533e2178c58a99705641d454c58582502aa61c201060111f60ab82f88753) (q (ReplayFast.packedGroup 6 0x136c2eb8eab1b6a112a755c4d909ae3aaab04d47d1f07175c26c84db1f05493604780309f071fac2254f73811655e40c280f514b93d9604680309ea708c403c4f2d85123972755c68f099d113601880f5021d0ece22683b31e593a86044808f0edd3a0e26e84d90ac60fa271ec4dd09b63a82226c44d016e3a0a702c07f07d511361d98eab1e590ece1d98e3d1ee63814b048f8309ba1364200845f1ea63d942b183e9249a11327b9c3b31c7a136426b845f1ee63d940db844d2c1b36d4268560b836e1342226c4d909b60414226560989ba136426b84051c0a0ffc7b98f53036e01fc26883eb24ba202294ac0a3048d044e08980309eff1c3c94543b3876658227a0c4dd09ae582a1d9c3b31d570f647bf43b380863a0c26e84d728261ee43dd87c50fc2110c07381890766136c03c8eab252a0f847a043b389ba136c026805d07663d02b05d4130f7a110aafec4dd09ae57f2b04c46b1e59581e2b183eea59b16bc96693d0ac0b10fc21b8cc4aacf559ca42876eac070dbc31e86ecac0318ec33253638e1e16bc27781fb08510ca61949362abff17bc16754378a5e50da2f6c5f10bda1bb2afed4130f7a110291dd23b063d1ef63f187bcabf7179c2f286eca7fb088c37e93fd06f957e610b834f0146070aaa5c67b2a9557de33c8338abeb088caf9c34b247157c6111833d2471579e0ac830b2bcd57be31c86370a3557b6111830527aa3ab2af5c571194557a6317865ea4db538c93694d6abcf4ffc98592a2a5b74b6c15946bd8d7a0df2af2c7050d61578e18592a2abc308ac0ec55df86a2367aaeec14b017a077aaedc56f07f957662a486ecabaf16842d18c88a8935124aea8a97085e2a62aeac43d086e32daa24d449197d0f2602f83c8aba7088c91c55d1a42a4894257921e96ef00ec5bb5271a4e2049aae7c5172b9d4d46111935101d9573e28c82cb006157361c683890a2614142ce8406ab97338c21155c98aa6197aaacc50f2ab1571e60995c599560d2c6614941927e250401855c38cd6079aae0c4ff0a121672adfc281219d56f61e38ce3879a017c3b74c0f981e338c60f55bb842e0d3c0518c78ab6f1b7436885cea7d7189c35b41e7867a096c38085a32b360a6c0f381ef27d5566e3c187810f3e1eac18f81e3265921b636e86d10b9e0aca027c04f00e504c6298886c825704c4002812a9c8339041214c01868230025e4cbc92b3546de6d68dbb09962fe25a8cb5123620f4c8db51498a624522a88c6fb2a21564e37c959288fb0c2423e552d8c8254b2a3bc64728ed4d9e1aa9366a71333849c4537780ba4ddaad9c62705d156ae16f86af05c956866bf8d7909922f8aac5c2892139560e37d84ea9a2300dc6884affaaf62bfa7e4cfc905120a0c8504fc99f9209f47d1557bab0655ea6aad0ff1aaa4072ac1c28b05020a1c7ce557ba94a3e8413e8fc6a94b0a24a52555f886627da708c05d1c21555e8678ff704f64562aa9d2d30811478e1e983d923c5553e0bd930b06e910762a3841d1e9502de29880b6aa833e6c13f908aa79f4f3c13c82851f9154de0db812f001e029aa8dd51b29b95226a4488449a0f055c0ac8d06aa6b0b04973551ba13a0a0c7cf4b7f98a62dfc6285509850a3f52a6ed0c71fde09ec8a754a585060a2c84f5489909a19baa40d56116d151fe10f9508a89f0214a3f5419946e31129e7d0a104fe3e8a9d6c28504f23eca990c52d22014ad62929228a29314a429190fe9ff31494295853123f13af63e285de9d1f175c30347d38fa60fb271ccb6716322d4c5a78b2b26422d926aec439129d2fae19f8bea968b0c1c5a24d5584f645f26a5d0db22ce09e48ee4d33848256aa057c0af2a81344603e827b289d343e29582489a17450c13e90ba99eb189c3584cef8c4a14e25e2cbc517a230fc1a18d12969334cc5a44ce9a8b22c5a642c79d27d130d66c2830719f12f165e28349067e30d25e2cb99067a2f125f5c18f1d012f361848ce89783516471c8b22977f546c2554bbda3a20a248624b5187b20f5c8d54ad595aa2f025a5c21f061621125a4d58d2b052cb67fb8289219d2bfe7fc915b04f6434251bca3717460cf45e54ad586162bfa51cc25b16f928d6113821f16cd27ee5f58d0f06162d224f0d2b5163123ce10f8219160515462a888f28f4f1e9c3ff48db8a4a2e0a422c70106f917d62988ad48aa3236c185955e838333e42198cf282eb087c0ba40b99a1a0c145c440af80e21b7436a80af06ae2c12057d37f05560ac4aa781c10ad61b8c057956f060654fc13881f9041202e40358075275a27ec1fb829f853e154421c84331a7115466a0842d1a950a7e6ab94a51a7d02be03a85510b364dfc15582b12a9e07042bf86dd0daa167c2fa80af09ae563437d806300d6211414f8433087234e44e38ce71b660da431881570612184c0bd86b30e820d4c3ca88231a2611f433882b51a7a334cabd429fa8ba189c14f953c93bb053c17440af96b633b418480ae8beb35746a184391ab10a7e37d822109ae0d4c34386dd0b3e321467789df13c227746228bd71a360dac3188157031e096c747829f1aaa17d46a540af9aae33b469f86f90aa602ba3fcc7f90ef60a3a422cb5d08722d4a057c0af108a17220e0c1c106ae02ec92848d986160c1c46c49fb8606562c100809a838301c403a81c08cdf1c042e445518daa) (ReplayFast.packedGroup 6 0x11066a3849d08822dba3e5c7e307d23da41f484530f963d6a3fac7072aa11f8e3de848d09b2135c3de87e30fcb123c6bb47e387d23da43de87cb1eb611fc22f87df9e720f4c79047cb87d20ecc6da960f1ef21c641ff84030f7e3c846fd852d1d351f2606c84288f7b0fa426c84db09ae368c6a787bd1b4a1c3c277822f16f2110424d8da68f7b136c26c84d71b46353c1f487bd1b4e12745bc8441861611023dec4d909ae136c6d184a52a0635bc21e8ae0899f1104226c30b1aa5110636581eb03e21b0493543e988820fa41d9844d08be3d5c7168e70889b0ecc29083e90b8a1a3c6da8eab101a203c41d88570b0a13ec2ff845f1dd1110622083b307d211342e285211b8e3c6c6da868f1e2a397c6c58f1088830ecc1f4844d0b8a137426b84cf0f7a3c2c71e8f0108811ef626783e90b8a0ecc26e84d708be3ccc3ef8440899f0ecc1f4844d07ae3c2c79a8db51c8d113629083d90f790fa61d9880b07d2148479383d907261ee43e287eb0f92583c42d43e990160ecc26c84db09ae113420184cf07d20f441eb8f0b0716010402e87cb1e2a11fc741950b0a1e151c3b780d9011201e4018849d08b2368a3e5c3d71cca3c2a1f4c80b089a133c201800307660fa478d8f1109ba136426b884b1d7639ac3ec87d5101a1f846b243e988063c4429084dd09b215742b883e91d761f6438c960f1e2a118c70e87e51cb1133e20183b30a42137426c84d707b20e4c3dc87bf0f761f143f5880d0fc21f24b0784410b7e1f2c7a38f311e8a133c34395c11d051f2e1ec84dd09ae0ecc29083930f761f8422085bf0f7e20343dc925d000613641f48e6b0aba212c2ce8ebf0d0e133a226c80b089a10223e4c3d71c7911361d985210006137426c84d70ade11341ec83930f721efc3dd87c5101a1f8471e84410b7e1f2c3e48f348f970ecc1ec852107261ee43f5960f0f96372c6c58f568f970f6426e84d7076614841c987bb0fc211042df87bf101a15bc00184d90f932044267444d8766202c2b780031bd63c6c3e4844d1e151f2626e84d909ae0f5c71e87cb0f9220343f18d64889b371c6c58f152c1e1fd43b3844d1cb1362e02e83e109b2135426d84d708fe3a0ca85850b07e6107c6d1845d022e127400c8f529acb110426785bf10231a1c2ce480b9aca10141ff83b309b2135c235845f10161fbcb078df31eae3d147148811036e1f6440684d09017137426c84db09ae1f5c4058def07d639ac03d8ddd27a2150493093311b2612346c5480b90161f5c26c84d710223d1cb058e229acb0ecc26c84d71aca38047b6846b08be38dc7af81b72c1a583a6b2c3b31cfa1f6438c8d649cfb3db42008f5109ba13641f484fb08d6117c71b8f5f08361fd43b38e331cf93cce3e287eb1c7a583c7994f3d8ade146a780c7e30f91318612d8c609dab172c3764e9d8fe6215a741c3e11d3939ae26e84d9010a15a41f84e659cb23994b0787f50ece01741e88e331c3a062403c844d01ee37aa226c52108993996b0787f50ece010c70e8e331cb1397e2b18e8324961612723c45f1e6538b6b0787f50ece36d4719846b1c5938ce01d88489c0b16bc6e7c70b0b9d3596b07845f1ebd000e1d180028fdb0f84232c043031201e2226c0370491027e14392ba8007027c790809f0766113478d84651e4e3964280851d09ba136426d84d71aca3c542eb844b0fea1fb43f787670fc21f5c405844309a2000c94a8deb0806212cb088f109acb3c6c6b2844d1b9e38f47198f0a9b9f11342328f27080637ac26c84d70f96203426881b708c638726b2c4091e22113472c85010a3a118c70e884b0fca3aea425c4dd09b2135c23a8ca324c24cc46c984991ac91f9601d84dd09b202141f5946d0fb9000e26e84d9000600dc1f58deb08063c42232c4dd09ae171422087e5101a3aaa04fc3b3089a147404f846507261ee47c18dce8f7b1ef44254dcf8f721eec3e287e11c7a212c42dcf5f1e7a11fc6e7840707e6216a425c4dd09ae17142204465889a147426e84d907261ee43e2925d1c7a11941f283eb00f6021405b884a9b9f136426d84d71c09212e26e851d07261ee43e28e3d0a02136426d8e5f1096391c23f827504e64cc49308d8a88cb113423280b71cbd119628e844d08ca3994719884b007e373c2018df29097212c7354e65816e3992232c51d089a027401c8dcf08ca38cc204446588ca3ba2719c4d909b6135c23f885b07e638166b784991b45216e26e84db09ae358c24c8d8c9097583c38c87bf0725204626e84d91c0907ce2ec82ba813f0ecc226809f0afe14e204fce771e8257f473b94130f721f0c3b3873f24ba027c719851d007e373c2318f5a813f1b3426e84d903d607cc360885b0b92212c39a80ed10f609ec04f828510223b141f58f011daa0c849698f4c9b9f0e64982960e8f7b1ef41c9444d8a0e141428e84ff09b2135426d83d12c260f641e98dcf1e723d2c97e805d1d2a11fc7ad85d708961c643df96172c2a0364943927d006600e47198dfb1ee61132b0bc4db0bae136422587f50e7e05bc0c48e33007a52cab0ac07900664a1ab09c3d11e420f5c785961309fe3a5423f8f150a3a37ac72c80372c11584e27f8e9508fe3c547a58f1b09b6175c26c844b0fde1f5c28084dd1b6a3c9c2018f1124c211d4b08c3e90ad23aeab07c5d709b2136c2254db589b2))))) (q (q (q (ReplayFast.packedGroup 6 0x476541f39cae02741448ded28ae3c92000c1f306de0db461087531dee395c706875905ba0ae4795878b25ee492400082550a7e3c7a3acc36f06da32620f9c36f06da30843a98ef70eb207cc765475981fa0db41b79463059a0b5c78981051c3507ce72b800506da0dbc0818e1b19320b74795852f0ed607ca3a9ce57050e09e479294571d711b2e01a81b501591b0629f85588c3b100c6f4458b81ee2972279c21f0446296226ac7af0e860c2c0ac93fe876315942c5405187264bc476440099ce61d6478e83b100e601443ac8f1d08023d2436084051ede0024a7343ad81ee359a02ac43718b101466fb87d31e3a01447a483ff1ede092c3b088392a2a3b042b2852b0d82161c2e2807280a31f4c78e80510a5e11a47ba40519bee01fc3e98f1d02523cdc01b86c1046e091c02a86cb00a23dd202ac46b1c5d014630e86c1006e091c3b188410eca1cf43ae87eb24aa01fc1c182371b92137c26a84e509e61c6c4289447025e181ca1b805700aa014477e8215035a1c7c3a981f510261e7c3cc8aad280e4bdc7688e79169a4b3c7ac8ec1089e0c841d68d268d971d940948f3707061b2c279871b00ae013a3e9cdf7006e1b042988e4a8d831b043ac8f1c8d9711bc71746c188d21b2c760827d04f63dbc3608df68ee71f4ca0946c18d821d6627184e5016e0f441e9950b1e6d1b2e7ba852f2a2a3d243b9803b0d9637dc03f87591e3a4df474d4759807613cc297823728fa54547a483850e263a8c02b83b08d973dd43b984f30d9654547a483850c3a14bc04688111da220ec3f28758907700ec297947c9023023401d95151e920e1430e852f046e0c8413a855d163a1f962e080728ee71dcc36547cb8a5e534474747739c5e020c6fb86cd811a075475246cb9eea14bc77e8285050e37dc7b793df05263a8c03985c10d963bb432a876927511b2e1ec86c1880a3c72279c105020613ca30ec5d90bae13ce7688b4d1eb113c62eb845084cb01f430e84f309e21dcc132461d848e18743ae84f724aa099230ed451048d1836266821b01a90f1611681da83e31874306851a83d70dc42dc86ec80071b341e280030bf21b2c26e81eb03e21b0426d848d093a126c6c88d4710762dba22bc1a708ad1e4e020924c8d9b136c26b84dd078a363400185f90d9607ac0f886c1092612445b88d9b24d20c24a3b8d008d8f1f2c34c465b8cf6131426145e988a612fa226cbf9087a29ba1e2c85b0bd20f14226848d093a2042226c4d709b217a41e284db1b46124c2268b80878b136426d84d70f26368c3f287930bd20f1426c84d70d8e1b346d887071aa6196c6d646cd8bd2263443487b510ba1e543c983c50da213640f581f109ae354c425959c8d8f17a44c68865108e1e4c1e280030bf21b3436384d903e21b0426b885f2b6a36b242fc7071b62217c6a9498d800617e436586c10cb9217e368885d10be1e5442a869910970cec1a6834119a22fcc696922d2a8a0ad417c8d088f2717a41e286cd09b207ac26d870f091a353c6d2865b093235bc2a994888cb7000c2fc86cb03d61b042e2865a8bd30f142f484d909b6135c6d1870d1b4d17a624683c50006136426b86631b5d133e267830b060e2d1a267cb59061233aa1e2c003131a133c1e085e91096135c26c83c514462b8451283f50a3618a466844cf89b2135c42583c500062b84425898d078a136426b84cf0bd2288c51280031b6610a410483f50a36190ca0744cf8006136426b8537099e1f922f4c84b09ae13641e28a23144a26340018a1b0f26110421185e91b651e4e42583c509b2135c001879315c31854668479390960f1450d84d709b2288c5128db30f25286e00185370a66101a3c9c4d7078a212c26c898d077235dc1e08a23144a000c3b780d915ce10f46d687930a36164494543c5931a0fcc22983c4931b212c26d84d709b2368c42dc00307e611841e2484b891a13bc11780030bf21b2c26c81eb03e21b0426d8dab1a9e2de424d8da710770c2c934481189b2136c6a7830b16f1202e1f984068fbf06a434183348f9721dc3da92388f2714cc2e7465b86fa1e4c32d45fd8b6e0f0421444cf8fbe0f641eb8f0a898b0e342998f3c88af068c018444188461094371820909150fa621184250dba26321e2c4bd097e1b7465343b383524dca001c4410f96137426d84d700060ecc1e28d8d1b3a114ca7643c5898a0ece22083e909b2136c26b83b31b45000e22083e909b2135c22b80030767124c2488b811b5e135c26c84ce8007000c3e5844108ae0fa41d984dd09ae13145048a0b0922114c6cd85fd097e12f410081a703461b6c33d848b078a00c47ad8e7700665822262c7cb08ae13143b78423040611fc25f44c58f96115c36e84530979115e22087cb0006137426c84db09ae28746d18d8d1436202c40886dd1b66115c1f084c504061092408c4db09ae110440584dd1b1a1f2c1f084229017136c26b84410f9613746c69261192613646d183e90006202c3b7842301ba03841e68509266234ac13b8c611d89202e26d84d7143613746c684d91b46287436e8db308ae12f2220c49b08811ef6384880a888312343de87cb1b2e12341f484dd09b611046c8480bab4e4c4a33dc67b0cfe146a3f1c5af0edd1f2e26e84db09ae1f8c1f987cb1b1a202c24d8d9090170fa43f183f309b61f2c26e84d71b1a) (ReplayFast.packedGroup 6 0x1d443a389d302b21274470474787160e3c3c684951332055c47046cf871e0e344d783b313ae132c0c88ceb1102279c3788d4703d2257c1b58d0909b2209c3d493410d9e1e1441187470716273c63c89e32b2a22acafc8777257d33ae1c6838f0cd633aa409cd091102279c3788d4703d2257c1b5838d071e135c10d84cd09d6204c40d88271ad233aa684c1e912be0e2c1c6859f0b52108c4e748819b4a126c4ed86f51a12275c24889d303d2257c1b5888102b2128c4704da583d2257c1c5838d018a03445f888aa9a1312444e9849b13b6133437a81e912be0dac1c5838d071e0ecc4d784bd19c2063c36e82030856273c06884a3246a238263cc38b071a32825f8d595139d07a66d88da513d607a46e38d0913c633a44e785050a260e2c1c6893d06ba16742c091e5082a47a20f4cdc71b6236944f58d0913c61bcc67489cf0b42137448785050a260e241c6838f0766275c0c88669099624f42ce8581268e21d4437874d081602745f88c7913b607a410a882311c2351c25389e69b8f36946d889eb121e0d3c49e4d09855e34226afc91d1abe24aa6d8cda71b62276c67489cf1b6b166421989e29b634dfc6844da787120e342034da59a12368e1c4838d1b3702ec2044d9787160e3c0ab81591b2326846c5c78d143935be2c0942e9177226464c88ba8dff35bc51d86ff148135be37c86fb1465357e6af8a3e9acb241c3c689169abf13245174d4f871a0e3ca76491d923a132c2668a24923b2484263891c9a8f0e2c1c786310c5e26643c689d29a130ab46844d37829e11c2696d39900560e2400e838d017e1022684c8ab19d2273c21b89e299d316ec6744ceb935e19a41d989d699d30e2c1c680e30855334610081f903b5329e13e90cc994316bc2114c99833e3382649d3992b9931fea05867905b61aca35cc0e30d71064e160819298fb418c83384af20c93186a1e922b0232499a0ccc1990272076a0e3c1c705d130ee11493f4986708a4a954c3198460c0a614c47f08e1308e2a486471d2930861a0942e9813152431d8e94980f12ec2384c05885a335a600c5af1c212fce2b5856d0dd92f2e0ab830927fd2f06abc95289763357c5d88bcb069a34da5d8c33f18012ea65438f8118d92e3e6508b3d060a32c230bcff92292436c28f90d88c17182c30b851a97030e4c29f950496f300e41cc4b6f847e01741c580411ec92d660ea9548968f14241fe4b1d8a463cfa58ac5230a7e3cea589c43516e52b860ac928f2851286e2d79596931b03643f14937813215ec13949318e7a04aa438c62f2b91219619f932e90bf063c1a381c290bb132c63c485b84de0374ab34851860a4eea425c4e3275d211e2f782d49077063c18c41a38346116425f481186460b523ffd45d171d1f962988e9a8227010c08947d384020cd23ccc6f70322132c740478b867e4cbc0c793e28ed71becab8475984de0244ab941f38a5607ca3a9c1790cdb087c9ea461da3b60f5c8eb4601a96208422eecfaf04f23f522a1c4092bb610421c3c28b1f3d0dce5e08ce886c714c429291b0862b14a4291852d24510c3e291932083e700dc14494f4836308fc15441938c7a0c020b9c2c305f9041e9de81d680a73f248b390db04f64012000ce5706de0004083805302e6529c01b81b11c36064c765876b1819064e706836f032506c672b8173006e529c0838053000238341b6836f257a3b2c0c9c193181a08e415b824d126239020c9c371180905ce083805300020db46f4885326f6516c7658eb90626515477b41078002395c37086d903fa08141b783710ea607cc77b8de926f60754a2d87591d7209f412d8f251752187478c84c309de31f42648c7e80a7000472b8dc71c1a0d8c1b78371070e3b2c3008c071846014c6f4937b28b6048475c8313062a0a5477b82dd03aa3cac5ca852f0bb2086412281bd0eba1d1c3c4871f020e0af2029ce57006e090ca53836f0c02308c1b88c07070e3b2c0008e5706da1d743b0924524ba20e4029800d0326041c081810b1c3605cc75c92d328ae09c47878f250aba14aca6b933b2c0e161c5be83410cd2566a0b9cf1306de1804611893706e2301c1c38ecb0002395c6e38e0d06c60c4c18b8297052a098c77b82dd1dbe3cac29782550a861514784847f185211ec3ff87fb0ea20dcc41240538eba1e2472b8037294e0dbc3008c23126e0dc460383871d96000470682391b8e0d8c15e8713176213d427c866d0bba03340298f2b1dbe3c7c0d88eb9062605cc77b82dd1c3506c672b803706da4b4ca2b8f0f24de3c920b9c75f0e2e1d8c3cd8315052e06c4187855702e61c0495441b18dfa528c43c8b7703621d42300c3871d9651a470643878002395c706823906da0dbc1b8946310a63c4c01b83870f16386c16b949d05b63b7c77b85d10a223cac138852f04863ae43ae876310821e6430094d3181118061a083070c011e661b78c23067e0d045ca86010282528c589478b86de0db4a318f131cae214c08294a11dbe1e2ca2c8b7710e206d4a478f2a8f170dbc3b58c2300021b64373866505b2186c77b834118611dae1b7836d28c63c4c1c38e571c1a214c01b94a7020a08e41b882430eba1d94389873d049a302476f83050e9d0006000836d0eb230cc76f8305060e2c542518c3a8eb338340f9885328d23b2a000c36d06de30840f9885326f6)) (q (ReplayFast.packedGroup 6 0x35425089f5038603544fa8a3300e210f445f4379887a28ca0e1c1c318f2282a0e1c071086222fa06ac0d503860de4490837f193228921bfc0d506f223b451d81c312420dfc5198d0909b210640a78a3f0de2365c4f38389071a0e3c63c8471141617e42048697017622fc2a8821d1026123c50e865d10ce1ff40fa84b32835204e45f843113e91a5e28b85050a260e24286838d080e15fc4a6888503c90dfe2df837e88330e2c1c7862f0c6236421bfc0d506f2070c490814f083228cc4f18a3f14761bc44f388ed07120e3c64c8471091e28942fc8a1d06fe19a4317882510c2342432e44199466278c51f8a3b0de2279c1c4838b071e27d42a98c9908e212ac51285f90f1a13643348b070c6226821bcc1c306f257321d9c35119b90dfe26d84d914310de61bc9355273222621bcc0e71a5907a6aca88ca838703540e18a3f06f234b4ae641c381aa10644768a3b10d222fc0e1896b0ea2282c06885a90d2d070e43488bf0de208546cb888f06fe0e2c1c6838f19d207a4505834d0616204c26e87af0f661eac3d687430e9a1ea442a8dc5024604941578a3313c61a5c0f780cb0e4a070c51283b3097a26ec67086db1ad20804245862f1439070e2659277268e070c2c094e290d3365c2a8869713c628cc63c8a0b0b5225ac0f4834d103f0c2c9ce48138616507234bc6f1042a365c4f3838b071a0e3c34b8a2519c212f40c682010db6199c2458a6714391a5e37882151b2e279c1c5838f09b219a40c881f525a2209c4d0862f1b15154606380c513b510660d5802b003a1a6c05f8379a6aa573206ac37901aa133437a821b09d6207c3da8e5503c9035606a8389071e106469b88ce883303541c4838f083234dc493441984420de437a80d509ce135c1c4838b071a0e3c2a887410e861fdc40b84eb08e2053c4a4891d0766338425e83e91216080436d89151ad2122c20c9429122d154606a838907160e3c2a8878d1a1234dc1108389071e245c0ac94d502ed15462a8822107120e3c2388121029e05dc0ab890686f323dc52480d507120e3c2388121029e24ac1bc88150e921a5c34dc389071a102234bc92b0d36088404e8697037d1a6e0c6819119c228ba34bc09d1256139c2648d5f2ad233844e1818d12ae0d0c0de43798df6088426b838b071a0e3c6e18a2f2ad2338425e89c307d2063410086db0cce0d9c50a848b086a10cc51088cb148a056431782af0d3625ca06ac389071a03541bc840901765734306c8cb18f210d450a437981aa292447b85f91256079437d822107160e3c18583790cba2fa4318881286f3219c434881b0f6a370c1bc9569067e270a06ac5f90d2e035447f81e9145623ec1c6838f069a536c266860d0616199c33484bd11d528ae1c6838f124e0d34266860d0cce19a425e8a2a91ff1a5c06a86f50bf2139c1c6838f11fe12f46af81e52b1a4bb440b8815103e218442a87b51926249c515834d135d324e64988cf12920c2c32e4c93869a50244d7830b11d523fe27388ff19c2357c2fc86670c1a324c47d494987160e3c31786311ac923fe36e86670db61bd426b838b071a0e3c0c682010406122c2158949099a233c49388ff122e2454110836b02b218bc34d494987161b6c1c782010916199c2fc860d03ca4bb41a68817119e249c48b886106162fa206ac5f901aa1bd427384d707160e341c784cd123a233c49383b319c212f4110890b031a080410186db0cce1b741b3842b0916245448b81590c5e1a6c47f81e910e60c2ca48469b8b52339206ac1e5071a0e3c113834b25da035440a881f0cce19a442a87b5097a252447546978bf21bd41c4838d19321a5c2638d47145623ac11081e5069621cc18587af0f5a218442a84070cba15fc36186988d2f1a5c34d92ed03c91a6e64c86f5102a207c42a87b50d3608840f28949869621cc4d78a2a8d373264475866919d61a6a34bcc990dea145c28285130a1a54c44a482210cd213ac40a88550d2e15fc6d34d479932131c4a44d0986160792675c34b03c9183630680d50442233a649c34d03c92fc61c5838d086656544f74a05869a1e624f5c433140922de21f88b693cf0d941b581e912d5278e2d085a313b7282c674896a93af1d243d693cc93a748ccae949cfab3a0d244a649cba192454413d8ff0935f19a437b869a93574f8473c499981463a024afc2070dd924f631e82fe921f491444048e1a9b2492ca2743f1833a0cc2009c0130fba0fc2132c03704c922ee29594b88fa70b0417f82fd0db61f4a455cc7913dd22062a295a2902726ac3c68a208eef4b7c3a3c4cd098e22ea367c02b0a2609cc9dc41e58e8e276c36781e513d60e241c68751139e36d4203475187160e34aca474783ca27ac9bf86cf83d20acc0f289eb075316646d341e58d9e278c1d489db03ca243c1c4838d18f2273c21a8d9b11551b3e1d489db0d9e0e2c1c6843317e11b3e21f88aa8753079448786871925079667581e912be0dac44089e71a8e1bc4684881313b607941d488290f3e507c49e43a989b213744eb8dab139d079640989db0e8e085447081e5092a274a0f2c74703ca1b3c44089e70de234240f4895f06d633ac6a3838f071a26bc1d989d709b220943fd881313b60ea424c89ca8e8f33ac1c7838d135e0ecc4eb81911102279c3788d4703d2257c1b58d0909b221e440989db1b4a) (q (ReplayFast.packedGroup 6 0x3edc7fb853f0a4a156441580ed248a030c1294751913a1d44868908f116622dc159889f0b7e4e644b4843b12c2433c28f8f3f073a432a45bc8b3113a08fc49680bb15fd22ce11f889d125a2bfc014801b01ee02fa455c2b1017d1a8644e895d0dee1e644b3837912b62fac35084cd12d11d4644e823f125a2bfc014801b116602fc459889d125a227c3a8896d115609f44ae8241273225a438193cd0f5a215421a89630b5e173c3688707245a4e344b8895b12ce131c61048b38ea222be158896c8ea3227449688ab047e2bfc2df82b3017616fc159895d0e0224b413e809d113a23f410c8e890f5a21543a8897110ba259c1bc895b0cd61a840f289689157227411f892d15fe22ac2df94c6915708fc44e915b0a5644244968aff0052006c4b682b1113e02fc9cc8969087625848ac8f3f073a454a451c0bb2722227c21f8968913b24b44ae833d0696256c4b8874712b1226604e8bea912b4cac4b0488f8482053c16f4885899626ba439c6f30b021a62434c14f05cd219e3798d6e902b12744b44813887225821bcc1a906f11e569bf89690e0e25b42198cc112c51dde4b8875192b2189c12082e08e8f090411f835325cd1d161f98cb28d9f256c47e80e70e8a25c472a87b30f561d343ce92e9006a1b3a3a2c95b11fa0cfc9bf86ffa5be25a2367c219067e19ac9cd935705062cca350d50312de127424688d528fe259234fc5b505511a6e11681d88cbb1a8435d869e8c1b096c2d193090b91154610d8aac88fb1e9440d838e82ef18c40ab87430f2e21840bb847d0cba0484a0b4335866a0cc42bc8474836757a40d994288a2f198433186ec8a27360c5f084cb1aed1066611935a875314fc292855a871b18e42a5438b8436086410b8abe86f3090411f8683067107a610c821711510796266869c8057185ca23401d8a2e144c00e802b03ca154451941e58a2e0e2c1c6959503d100ae00e85130a2e00ac34d88c28057145c21d8378803b0074158802b0a260ea40f2860d147d079628981e5069610643bb88be8833144c28b843b18f210c450543a98a260ea436785170832230c45f8c79085a22ca20cc2b10ea21b3c28b8a33085a283a1d4c51301ce1b3c28b83d10752106451946cf8a2e10f428b85130aa21a6e21c88be805700ac25188d28a2f145c03a801d11ca128c0154517803a145c472802b102a129c4fa46978e1619922a8c38b071a10bc21c95951415007600e80f70d35153620a90ee803b145c00e40258e0a153200ec025003a527a28bc49f0055144e24d802a8a1b0d940c88f628a0b18f41814419887620521c7c6f509d50e2606293652bf10be636d86b283c7078c91d42af867e48e20dfc21f108900be9d69540805700bc01588c7037e28441578a3b18f21264520843d13f90abe015802f037e2844463843f18f229020dfc02f0056231c0df84351475035624c8078805700bc01580d5147500ae9bf802a81ab00bc015838b071a5654508843307522902017c02b07520e2c1c7802f037e03541c682af08820e246b342af891e00be01782af143e06fc06a89eb07160e34aca88b6855f0ea401541bf8056127434b40d5805e00ac1c5838f083228743c68493134223b418481bf01aa1bfc519850d12420abc3a288670cbe154c17c42af892623b410a838b071e1e349dd89a081ab035410f81e481ab0e344c68a0b0612055c6a78a2509b2279c06a82af12d6034438f8191032e248436789ba81ab1eac06a89bb0a0a2484286c747130d14160f2833f2b39035628b85050a26143406a8921139e079206ac35501a906fe24988ed07160e3c3c689a10612055c6a78a25117e08740df87411d590be624789f4837f22fc2a884d913ce1e5438f881305f2065c15a9367137500be017849d037e21a445f802b093a0ea4519843d094227d2434c1bf005621a421d84390752230a434c1bf005e128440ac8af086a10fc4f78c7913f106fe015802f093a0e2c1c684a12b2a0ea40df838983d22fc44fc41e9885a10e450741bf93ea282c2178a32805f00ac434802f11ae21cc47681bf07160e34aca88e7075210cc47741bf9a9e23ac4678825102a1d2410d84c90322189c1c4838f112a07a4a6a81be83d3145c28285130a1a07a2439c6970055209637d8dc2902724844f388bf0322154438f402f805e1d0c3d78d0903ca1bf463d402f805600bc313815907120e3c68481e529aa3712017c869120618bc0ac82150056204c4c3802f0bf207944bc86fd24d1204e1c5838d104a228caca897d0866204a434c02b0e8e4e444c38da31146209621f88138752262a3a3c389071e189c69b46978932009400e937f00f107a6051953081ab1c1c33c85990d6900be0178389003a0e3c9c8957e805700ac4c985170a0a00ac31580d503ca25e4499806511ae087c43987af0f661d0c40d8697130e0e241c78471091a04840f4897e8d2f4bb426394db1306326448141e982b237120e1c6f52639035601580d503ca0d2c49940d583ca00ac24e80d51932261c9ec890281ab145c282802b0c560e241c780d51abe050c23840d5a5be261a015c0d5093a03540e184a103d207940158ce9055a0aac6b3402b89420dfc158802b06964b7c3a3843b086a22aa015c02f004a00ac00e8941087622721bfc071056507a606a84a11402070c1c5838d085a10ec0f48a148387) (ReplayFast.packedGroup 6 0x52949c941e583ca090411f83330da20cc40ce8379049e119c98782f58712133417a4467848208fc198819d08ce02740f2817d049e1bdc0c683330cce0de41f88e81096a0ac442244b58dee4d5c34e8227043e21dc48f88cd0f6a129c1bb83071249119e23381e58ea205f412786f7048208fc19881f706661b44333819d06f20fc4014801b017e223cabd87ad10aa1a7427781e50713246c263891e83cb1a740f282f58996288a0bec241047e0cc40c6819d119e0de41f8824f0ea2030c1b58029003627544cb890d09b2132c0be88a9017e07a405183891f6e0bcc7ec417d88ce090411f8331033a0274486824f06f2275426588cf132e07dc0c683330da2199c1f880c306d613bc8c29157224a276417a82970dea05f2233c3f10ea2141c28a823f096a2bfa1f8c24f0ea2090411f834b069e1e541f8890c849f1d44120823f13d2093c19e834913820fc4494424f93220904061875111e2096c12f82e10c42090417082df1382119c46789a913d2030c11a8a47060e11bc8c090b9222a46848cf824f0a62171a478c9e9048208fc884913b22820bb44d488e725c6291c18588f491df199c334866b2ad923b69e695d311790bde3d587810f660dac0628223053a0bdc0fa488f8dee574c72a8896910b0c1418388f08ea3090449d89550dee1d4444788f9043239543d987ad0e9a215449782df05c204842fc8885128e0de449c866b031e1a640de857f013a4f02447c88f125d1d4649d8241047e1d441a68331033a23e2475c241038a1974090941491cf090449e47518ea224ea472c62d24b5235e4e084c7136d235626d88d38c5e208a467c241047e0ccc19886db2985232e061823f04b60d1488448c785c211b416f489f84b6254226ec9090146229a0d8c33d1135030e06181b10556227c26e8435055a230226ec4dd055a28320d8c1b101860ab451882ab113d230e18b82f305ea4aa245fcc2127261a8245bd5f706b122be37b95f491471c1c9d1489f8362030c26e889f112b225445e489f8362030c26e889d887e10dc50448999152229c19f8896912b10cc458486d93be1c0c52189bd129e141c28a859d047e0d744918aff099a2262426c14f03b119be337884d16ad1d461a089388363030c3a880d72b7206c2422c8451246290c3cc8a26908b1c044228929145a064474048458b0223e43cc8946902b205447c833f1271205619e83491211204e11188448f2b24ec4f4834513591dde4a789df067a26f23a8c0c3093213743a8877713da22b421b89f68eef1ddc458842f11811dde218843d14191d4611f85b10e1e0aa437fc1fb09dd1b3e051834f0f311a8645c8379114d193e1a095d289bb038c2dd81b08187030c26e896926fe0acc06184dd12d24dfc44f864f12c2008c2878431091a258c1e6936289bb193c4b084dd11fa22744ae92df099210e421d842d12ce25b444f931712c5193e26e88fd01861a8444e895d093225a496f84c9073a259c204841107e616644b1843312d9137606188a309ba25b440980750565137606186a10b324e644b4889508760ac444f40c389ba25a44b886ff12ce0de44ad866b01860d6c367819f12ba1bdc44e875124721eb442a87af0ff61a8499c814f11aa0764115889f087625841ce864f0bf24d2c34c464f88e2123c24f844712ca506c4b744dd92e21bfc4b3837912b619ac367895d0dee22743a892390f5a21543d586a1125a0d942838515047e4e643bb8dab12da167444f89630b0221cca8184dd0b425374327896e8dff1b3c4b886a1125a141c28a823f0dfe131c4b49399093612644b6859d12de25842c085531aa91bfe4b8895d113a1d44367892d272616044b693990dfd1b3e47e897101860d741bc8967125a257444e86f70322132c4cc889f0ea24e4c2c088ae8d431d4406188150d421b3c1bc835c8d43006c0148815017e22744ae937f12d2275c00d8029102a02fc9bf896911fa1a8404e80c3113a319c4b3867706f20d6431387950d61205640a886d11474e444b4486d8176227c40a86a1086a258c42e843f12d92176383928a902b02ec44f86a10ea21b3c3bb8969086a258c436938c8eef4e646d5896d086e258a3a8c95d043e089c40a88d48d9f25c44b3895d013a227449686cf0b0225b43a8879911f91d464b3895d113a4e649cb89688d9f257437b809d113a217447e80bb2726131c4b4939905651a8604e80c3113a25742bf86a112e21bdc36788fd06ba08641bc885d12cd1b3e4ae86a112e21bdc28385150b3a100c2bf80c3113a02ec9cc889f12d2088cae987af0f5a1fec42a843512c616bc3b78423087625841dc89650d9e0d444ad8c21098e259c23c84a102b22352367c971018622744ae835b1c860de43338967098e4d5a350c59912da1a8445188fc8d4324b44ae859912da030c35686a70806027444e8029003606ac74480bf0f664c3c3a6896918ce259c1bc84c306b2080c057876f0866258a061c029003622dc47e80c3013a02fc35087768187257445b88fd04321d442bf889d125a1b3c159889f0b7e028c2cc89710dee395442e87b312ce3fd439a84cd018625a42188dab12c51b3e45f89690d9e1dda45fc7510a0e14549bf93550b391b3e44e895d279a1eb442a8703116e23f43a8857f048208fc35084cd03ca1b3c3338332916f223c4ac48b38a7e149443540c39f42)))) (q (q (ReplayFast.packedGroup 6 0xe74891426389ae090411f801325ce24e4061836b052e0a54131893512761c0c9e688c30f6607d4178918084c7030c14a824109ae030c1b5893b279a1ecc0fa815505f9093e1f8894b11f2086c120823f00264b9c49c818f032a030c1318029003602fc12785bf08f212d47ec859928be461a25ac0c3052e226c06284d706d60c5c25a893509bb230c381893a896b135c061836b048249fc4a2893b0e064f3447387ab11a6254223cc5bf003600a405f80131f6e1664a2f912687e30654120823f00264b9c06180290036096c4dc83f1096a09ec23c80bf114e2bfc25c843f137912e62cc801288f30ac4120823f00264b9c4848241047e004c97389bd135a4f343d984330e9a26cc63389b70cee11e225ac3f1048208fc00992e70186096c48484b5013a12e49e689ac8973090411f801325ce1ecc3d6874d0ef6319c14889b70afe19dc35a8707198226f421989b2896b090411f801325ce2bfc7d084dd0b3209721f8c241047e004c97380c304b624241a489ac849f226c4a5843f129d06560ca894b049e0654120823f00264b9c06184b5056224ec47c894f102a1e2c43286670ce21eac4a3878116fa250c07b83f0896b090411f801325ce030c49d88f9113620540c780c5279a4ca43d5433181860c7e14982b2849f0654120823f00264b9c49c4195848208fc00992e7049e26e44d68195056209764de843900ea26c2127c3310482093c009831f04ba261218fc0f7063d11e61f98cc1097a119e23086b2863f08fc1a182b100260c7c4ef846713aa19dc1f884331399119e11f84c922ad0c7e11f83430562063c00980c3279a4f943d5879d063e199c23383f1144e10e403a89f087e33f1c1f89157036e4102233c0c3279a1eac3c08b7d0562283421c807513d90fc666083f30d6611bc20443318482004c480825d8c4e0b82127c23f002600a400d80bf2af606540f1891f112e10fc49181ef0b32093611f9509215907be009823f03cb166457f41e3847e0d0c25c8fc6832b006c01480bf048208fc00992e701860a4c40a817d95fe04262cc82b28027030c1208029046a08fc00d8751049e0fc40be81e303ca097405f957b08f20bd41988467095a1bdc447825b119619ac3d587ad2276427c7e387810f3a215401b8b7d283e0c7c34c8889122607bc084819525ee0fcc14d824d22aa169400944798ea2097400d802903ca02fc1f8824f018608fc23c825b1f8e12d448684b9814622a225ac0c304b6223c3d587810f3a2df49f4941f123636ac48944798ea20fc40f2825d02fa093c06189ad1212229c44780c50f661cd443d425d83ca05f41f8824f0ea2030c12e93552a0611e412d89ad121226f44df82190b46160458484990aa626c223cc5070a2a1d442ce81e502fa0fc4127823f22b616044de892313be4e6c9f08e5484bb07940f1817d049e1d44061846704b60ac412e4467921213344dc4331921a13344ec425d83ca05f41f8824f0ea2141c28a823f0b3a456c2c0886d1461079628385150662167415885070a2a0cc42ce939903c6093c23381e513b2131c12e89d483cb119c11f83f101861d440f2825b213e145419891590a4a141c2ce93990afe090489d824f0cd6232c11a86f711da1eac3d6879d0ef621549f4831f051e1a640848195013a00dc97b922f0492093497c875d111a1c4a233c7510186079412d83f10a0e1454198859d273215fc12783890dee23b43d587ad0f021dec5be828f013a077c0a7897a87132764454843513990cc60618293047e1d441f88aff01760acc9cc81e3049e0cc44ec88a9098e10d44ea89cd04bb067c12e433181861d440f2825b047e0fc41498aff0176427c8ad82b32732093c0f1868f22ba1a342c18241227619ac0d588ed0f561e7418f810908da1ce4820425da5f20fcc0fd93b083cb1d440be89ad049e078c283851503ca16749cc89b906f6235c3d7819f0ff6509c453815b245e4be421a89b282b709042018435097e130c4d984530db61b7497c8423136a082423c830102b626520f2c751018605f40f183f1052608fc57f80bb114e0acc9cc89b911ae10d421d89b313620e7440541e382fa0fc4127875103c607944d6825d0b0226f49cc825fa5be26e212ec0c30ea20e2412e825f02fa07940f183f10a0e145486691ed04f616747fa91eb2732101420180bb137247648f388a707b210d43b941e587e21d44061823f04b6455a0f1c17d07e2093c3a880c3005208fc00d81e5121a242412d866b03ce248c0f188ab2af5078e33586f71842078c9ab41e583ca05f41f8824f0ea2030c23389ad04b6063ca0f87a50f461e743a6878510de57e443388a913be4c5c198446787e21d441c48ca70ea2030c1278e550f561eb43ce941f071221543d9874d07e2093c0be8751219a09ec475897487130fc411f915683cb1d4412783f102fa0794061890d12362424334825b27d2065c0f387a50f461e7449187a90f0a1eac25c8b7d111e0f944c6891283cb05f41f8824f0ea2030c11f81e513aa26dc37b825b2ad62fac144909e83cb05f41f8824f0ea2030c334819103ca26b412d941f0f4a1e8c3ce874d0f521e1443795f90972219c45483e513be2634198cb7d139907960c883f1049e1d4411f86f704320e24740417d87e2093c3a88241047e0de419888cf033a05f40f2899d120a086426587990713) (ReplayFast.packedGroup 6 0x4a109c1e900260d741bc89431226284c4e686cf140d07a60f488a90426232445885a9044e087c45e849d112516a644d88a90dee004c28688a706a222820f4c8a90426232445880130676030c44b81e911360d741bc888f11721eac2658a05113a4e4a109c8b109b2230401485150e0e084c45e842d115a16641ce840707fa0de418f88a70c32231437d8389044e143444d421380260cec24e93c71126126424d848d042622a445688c5116a1bf4a65830b25611436009833b0186096c572923889b3225426c88b1085e126445644d9887a10dc24c89ec85ef004c1ae8379018603141b5894711f225544a1893b09b219a40c882171caa16a437b850d0f560554411862d05ee0c0c49a489d8f020a0c5be4895913a225247fc0b507f6102247ec0611c1d23ee26595ba91ef08ac05d88f591b20762478c0e1006123b6082845091d71b8c36a866491cb151caec48dd8f9a50c222dc45b0bd6047a305c19f27120fcc05e8408803b00743054113803a044a0f8c01d03e1196e00e865a8f2700743c9467b803a19ea22bc01d08ad041e00e810691b300749de48d3803a57ba468c01d26e9233e00e8d32919b00749af48cb803a4eaa461c01d277d066e00e819a915700746d9489f803a50aa069c01d01a5226600e9410827f007409f4147803a051a444c01d27a5221600e8c9a82bf00740af4877803a4cf2438c01d176921b600e92e490d3007495b4867803a4ab2432c01d2481211600e923e82cb00740b24815803a48da018c01d0061146e00e851a90231a3c2c4480b87e605da3ccc3d916f11e564f6955f13e51e2e12092e28eef09f41448fb28ee73e6c141908a8ea3132468e464fa21e09ec7df45c7843e553a2c1c23f2a3513ce260854289bb2614263898089af188417244b98186271c4f993e513e112d6102895e88f3088c1be44678dee193a1f8c6f910e10c7e33b86b0862f390c009430f8232204214ec531061d0a5e11384f282e7058c0b9425d86a654d2127c08d0651037e00e82930186037a126c0352a6d07961e8955a83c70da476741b1842a2ab20bec5990821050637e952e8027004c0f281b1028205f4061836b0a32141c28a850f0662093412e893b129e24d42d18701049e252c26b93cd0f56509c0cf89470ce2208c497863103c509760be80132722030c0d8825b047e0504120913b22120934198807522820bb44d1899f0872266a126c33102fa02ec0be824124620bf20d8c0c3052606c4159801303cb1c1c25c9384836306c40be80bb0282090411f801325ce07920d8c013048208fc973937f04ba26e20a0c17d028202ec12681b102fa004c9c88141048208fc97389b9136210e415889bc8363093414b817d00264e44120823f25ce030c12d833d036227644e3859908721dda14bc24d02fa004c9c8894b0282146428385150a1e557466c8d5c849b01d40a041e383c6254a0d8c23f2af609320bbc0d90edd05060bb81b1052e0cf414e84d9032e088c06180c506d60904497814103c623444a886fd06160df43d981f502ae056449a927f12890a760bb8297067a004c1988707128e4bac313892e852f0cc44bb801304c716649f5424f80264e440be41efa732252a0d8c177036222a20bbc241047e004c9738177137e078c4ba4177848208fc00992e702ee23740a0897482ef05f4120823f00264b9c0bb86fb272226e20bbc24f048208fc00992e7114e05dc0f78994849f090411f801325ce0c2c4d641ef848208fc00992e724fe26d40be8975135a4ff42fc886882ef090411f801325ce229c10e8309135a0df43d7817712e9078e00982410c360b820a0c17d0482050416f419591b222144d2417d832a004c9bf81e301860a4c159817d0052006c47c80bf03dd078e120823f00264b9c0be8815121905f60f18241047e004c97380c3052600a400d824f1136226405f817c849f06549bf801283c7093c0738241047e004c97380290036098c05f81e303cb079449c41e3862e078c1278195063e064426c80c3042e0314120823f00264b9c1b583f10e3e07d414b87ab0f0e1e9449a95d306ea4a8435f82ed05390fc61208467126a49fc23c4317849e039c014801b062e02fc1f884b488cf055c23344b58026090411f92e7132a24e40518fd91f6e0bb47f143f183c60c7c13181950026251c2cc8294863f039c014801b017e0fc218bc1e3049e085c0738195048208fc00992e7018600a400d927f017e0c5c18f829709b63adc4da825b12890c7e18f83f108f325140ac8467893a23421f8c2170186031411f80a32af64e8218fc013048208fc97389b502b2127446e431780261c24120823f25ce06340c789b70cee119c9334297818603141b582410e3e07d43d587872ba61afc37e829b127a227c4df42958e124aaa131c0c301ce0c7a0f1c0e7048208fc00992e7135a030c014801b017e24ec12d81e2849f093c19f83431275093e120823f00264b9c40a89ac832b0fc40ca8241047e004c9738815127506561f8894b11f2086c120823f00264b9c49c818f032a093c120823f00264b9c49c90b3062e030c8478295052e098c49a893b09ae030c1b582410e064f343d987ab03ea2394411426381860a5414b84d706d61372127c3f1129623e410d8241047e004c9738939031e065412782630a32141c28a850f0562253c21c955d0bea)) (q (ReplayFast.packedGroup 6 0x44f2052c23501aa00b446480131142226c1ab8897047e090419d88870052006c05f88a90432030c3a388a704b6063c05080cd0192056c052871b0f221db4389875d03d207bc12484f5057a0424a6e82ed221d042606a802d1192030c149810883df0354450802d1192226c0618747114e096c149823f021242b20f4c23f0afe0a24845858305da523412a415b9f3a3f0c0de81210076040cad587131faa1d7468740a181aa2284009802d11920d5c44b8747114e063c44d81e90186096c454821906d6090411f815b114a07bc8828eaf014107be061836b047e0bbc0f781f485df08fc74382ed1d65056e06a88a1002600b44648357112e1d1c453818f113607a4454821901860dac120927f05fa22d40aa84db03e9035601680d502b626444bb82ef0e024e044c442ef925e004c19d8241047e574c3d987ab0e9a1e74177890106b2028c1bc95f7130207dc63393c713090bbe49780c300260d544ba93e9271e260212fc25b018a1e1c3d982ee82b7056c06180d505264e04159415b805a056c11189e882b700b4009815b13820de41a8892912aa030c062887b145a24a44aa80a313d2004c19d873102d21d243d88c672ba628f437e849b148d056e01689550186031406a825b02b6063c0cb8929145a27a4198825f0e5e05a43c087b105df0a6c35f95f084bf030c06285af01da02741f984b882b7030c12d80c503d2000c061836b048207d40aa815b05fa26a20adc23f02b607be17782f3220d07a6061825b00260cec3c387a503870a6c362938a82b7004c19d80c306d6090411f8319220a1e94050c1f505e244e2016c02d0662228445480d50b5e1a1c00980a1013a056c0e188b906f20fcc25c835c8387004c19d93971179056e45486f701aa004c19d93991b561c3c44b888f11721eb433484cb10aa1432050c8a901aa028445e93991b56225c50288b88143226c45480d50b5e004c19d80c30dea0dec11387b30f5a206c3bd88550142056c462870b251615fc14788bf04b6131c350415b81aa004c19d80230a1e4b7c2a884c7112e07a445c40a19136030c45088a906f61eb43bd87b310360354009833b093e2314250839d112606c444b92df06a2131c45388b904b60fcc38a828e805b1a1c06a8013066211ec0e1802d06ba0de417a402d802600b41bc835109b900b6009833b018600b4448894b13b226e405082230dee48e466087ab190a288a016c5af03de00b4009868706761bd411284c702b627544a388d7111a48e405084a10e1623a451484d5091e285a0adc5af00260cec061824125f20fcc660819f271a12fc10484232582173c36d8447074e127c2bf8301073a102404e815b127626b44e889e504b61fe423b415b813a15fc11280c3018a004c19d92390f5e1fec0ad93a1126a220c4a2402d8046143c0f4802c83df16bc1e8825f0dee088c009833b24721eac3ce85af08fa07ba25cc76f040607ec42641ef83de10ec511447d87a2008c28781e885ef114c1e6425f8046143c4ec84c713aa07a61f9819f097e114c1e6842283870cc423d80d5038607a41bc8cc1271a199c17b893b13b210ec12f42f781aa004c19d822309b24d5a12fc0c3047e26b44e3825b215202dc1ce916283d3030c009833b03d224ec17b897711de27644ea8351135a065c23e938a83d3004c19d81e925be288a0f4c2230dee004c19d92390f561e7406185190a0e145428793930afe07a41a8825f27d2169212fc0130676097a0f7c0c303de10ec9f489b8805b00b401180290036250418bc4b9136107a618b928a838711ec06a80130676070c48692df123d070e009868706ba0de419d8241047e070c35d866711de19a419c8947031a26620e1c0130d0e0d741bc833b0b4e028c0f489d9038627520f4c1e900260cec120823f0dee4d5c4cc857f031a0ce4368928a8b4f004c19d85190a0e1454287893b0b4b4b7c4a6447b88f60352286c69d09b315fc945447b8046143c9b18499260d07be21d81ee87131bd42639302862f1b44383831685ef089410e89d9093a237a109c283220507b6386930c83d3089410b891e81ab07a426c8013048208fc06a898912f610d44c2939906c20d649e381f72bed035619880c303d203140098029003607b43a38357017e084c48989cd1366250c10b80a3274215fc20880d5141210ec1ce89ec81ab008c00d942501a9084e0f4843508620bdc1c486cf03d210d41118212871326e424c89b085ef00b401180290036252c24c89408427004c19d80c30a1a096c35d86fd16fa1e0c3cf938b031e247c24d892483db07a4009821306a207b450989e91382255421a82230a1a28f4377930c83db030c0f480c500260cec17b89cd1366250c335846704b61ebc3d587fb0f021e7414d938b27d21b240f68a0707121b4471084471c4a11ec501438983d2250c4e6888b0143030c12d80c508ce1eac3c0829b0b4a169c2cf801306761e7418d87ad10aa1dec33586f7044608d42e7857f27420a3434c80a10a5e4e94a3c42f7a73207a421a8389129626e411186f70a19084e0f48213122610d4218891f09322442109c1e90426284c21a8431147a12644ff421383d2084c218843500260cec2d4837905ee1ecc44781e908621b3e1c48499138d0bde10b801306761d3417b893b13aa028c265931a85ef0bdc0518a0513e2126451145a986ba) (q (ReplayFast.packedGroup 6 0x1e1e21c8786909b19ec25e48478042047c0ae8a5c904300d439e872b1e511ffe08a816c8ffb518c17242439d52090a3fcd45d2b221ffa3c8cd4d060a34123c3c42d1a0507960f28787189507960f2843118b11e2ea928a848f0f10d462847838a5e1f6a3b8c24b0eb34a4440844ad89f6157422884ad07f91d1e01b87710e8d1d3e69f830719ed1d262b895008e8f00dca71472f8bae50d2390c2890ac6517a38dc30b16c11c5618380648ddb34e421b8d408dd34a9c1fe46e5ab5e2a7236fc3ad05a11b5e1ad884d06b91b3e217842d1b751b162178bec8c031804362842f18091b163008cc708723312305c60b0d8a402413d916c8d8b09f41448fca8aef15dc1fe46bf954e10d467946bbab5a2ae2350c6a11b3a10c457946a18876569227ec105036e00d42a88737025d003e2938563070a12bc2eb882109fa1f5c38c800e8137034c018845d0166115c1fd809a8d3b3e7c86181b72049187e1fd84be8c173e9487382832145180665f8cb7086632f22ffc27d217917ee26684c717bd17ce0d281a1006117be27c85fb0aad17b6229928c8bc7037c15445c1886629622d4c035036e49ea2d3c5212485169607d82108a5b14b497a4583839208422adc0950421138e10888d909c5146629582448013002447e4517801223920f4c00903d11436004851689cb0024aff44e380124992270c0091781137e0048bf289bb002461d44d580121802258c0090eb111f6004884683d700240f5447b8012373223bc0092af1112600485ec87cf0024afd43dd8012580a0c2c00903090eb600485ee873700249fa41178012045a1bdc00910e10de600492788663002496442ef80121c8215fc00910d10af6004929e821f002408742b780121bb2108c0090421083629084490c0906b601b80352049040608081ad025d081e49b933083ff13ec27c83ed00160ed2094c5c52509020e27d83ec80e736a42178d8c80a3178c15f404f804e09d2004c009009e11b402785a5010605bc03984df09c60af4235846309560f440ff81291cb639b474285d700a104a60ff808302de137c02785a509c612ac1e8846308d601cc15e85c128de3cbc78b86550bae04a20ffc04f08d601cc15e8e5128de3b82094c55b00e60af441988310f8221041c98ec91e5d013e041816f009e160c5a686e50dae1994094807305ca0af403286551d0a117c23b404f81060e6c09480730b8211a40278309096207fc72d8f0d00760f5c9d441ff80e6148c17a946f0f7650fc730404f88d201cc027839b03fe396c29287db09621d744878f0c83ff01cc027839b0a460bd4a3787b9248a12c44408e60825301cc0948ee10a4651bc7284129810605bc36b84df09c61b941f3408382520f74372820d02520c0c03980830a4a1f6ca23876501fa1cf45a08b7b05de17ac286412980e6020c292812903fe0484763847128de0ada0ffc39b00e6020c0ff81290dca1b5c332852509be1384a378f2f0caa01940a4814f161a2e142648b8a83ff04a403980830a4a3b8477a803f297a1f0c3b3947881430b5c050412983fe081c1ce812908d60e6c1bc8ee306620e7437486d709be139420285cf07590de6235839b025201cc04185251c663b1ca2387650ec6041439e8841025606ac0db837b06f2195420286090d1e11ea1f3c39d08d2500a1bdc39d00e61b7c36b8f431c0e101435883d708f90cc66f281d9036e01cc26f84e507ae2f8423e84d52801020e1f380731ca2396c2348e8506f60cc46eb8083036e3b24498885687cf01cc29184dd007a0f7428c83e71cc20f541c992f10b511466039852307a214641c944dd80e6148c94387bf1082169c1f38e6107aa16a423684dc8b53394403986d709be1b9427086651d0a19541988d7b1b02131c2ff45a787a201cc29192870a32048426ece5100e6148c94387bb0e2e1f0c39f85c10ab61954742846109b9146672883d10f761c5c03985230b820e6c2ad86550a31169636b86e508da19922c1c6d709be138c37286650c6a12aa2a8d25d0fd617ca28cc46d1d0914363a780fd16f60b6416842ef8e9e04ac08282ee89bb39b4a598e0a89b3010c0a944d58dbe1b5caa840b18a4602c225cc3d1016d0e5601e812f258e0e5223ec4df09c2144c5cf84c9098e2f9a007d607001e13c2198c5d70bb20cc4736447b89c6138476c950d1ec111dea378f2e86f73a1403986e90dbe1b5c26f84e109ca0e7420286b10b9e39fc6b3868f0b8a02ec2ed4379873a00ec6f08249288e1d8c0b7884108be137c27194a91be90cc65a68e4c863329d453684c714dd08d611a8be685eb148c01e928685e70f5405b42f1aa3e4e2a177c1b91df50af629085251d090ade5a68ecc805f00bc8848fb704f6423a11ad59917a107be0cf9389074a182a0f4c5cd1da9056e2c885970a3504262c9859b11a5035630f860f0a35032610f86fd2905029606e80e1028d02860888b58805b0b5416882d92819006e009833b018600b406a88c911421d1c1ab88a9114e225c44d8219031e006c3d287b326224e2a00dc0c30142032406680d51142004c01688c906ae225c3a388a7031e226c12d88a9043200a400d80bf110e0cec1208235047e1d343fe815b0212029415b810b114a49fc3c588e7116a224ca0d88c48213035401688c91142226c0618747114e096c1498241047e426c15982890b32) (ReplayFast.packedGroup 6 0x28f636d86dd0a9512ee25d840894671bf45194a3b8c8223422edc4e70bb5229e1ec88a68bdf14842f741298a3e04a2519c30b2a41032618580c884cb09ec13241078026041a518ca2d271128be1e9899292130ac44844101806a0402016c5eb0059187e10d9256834f069c30f415b82b628b6158801a8b2b01bc0348075003600c22c7c5950b1e0ac400d851a89b7136c66449d3842e274a4ccc349133128ae1a98c7e8ed70da43b54a298512517a44cd53f1131289ea9c89a4944b21b42a54a2393fe311a510c937080d287ea06950c943b435c84890d5132642822bec2b1003615f250cc091012a0612187c2e5061e0ba2468d53f11a127ee6c48b6d06163512179d0c3235e46d417991ca921b27ec4864a17995e2cec1828c9e942b04641084a1387a644b213bc8cb04ed28464ad82e6941f0cfc692457d90da15f2506c06b102a059408b848a84ef025413b4a0b98aa282661f83071849212e42582b693fb307c4fe8c10940f100423849f993f2310a501c2e506a60b52374c6e90a351e3625584630f19255e4ab8b16896b067c25a4a0185821f424ffcba5069a31da12bc33f04ad27f61a68b9293f3546463849f582b24c524abcb25069a2bea25ac205096a06744ab499798ae0d345cc48b78dfa0dda0a2c145026a00c2447c8b706c10e6e46c899681ab16ac2d680d511d5052e447835a81a7004c3ad89772b8a08ac7a7839b0296034a289c5130bf62f9c2648d7c93e3004c0ee81df008623624f7c457097d27b67d5827f215127ae14282791fa127a67f990cb04f6454a4f3cbab06962eda4e8d45713a12796013809711790cd6160833493c73b7475882791c9d277e7f190b904f64502199c33703421b7c19949dba2ae3fd413d90cc93b311b49bd49d7981219924eac3e1071927467298de704f63ad237ac6f52605273e803827b22d52736a4a88489387055c2e349c1898e105a487c30f121d22f619888bc915322a445389bf807e3e7a4dec03d1f0926ee8b2827b200526e698784aa8c87190c2a543bf8c860efa4dbd1431fca09ec85d49b58c3257924cfc99f050e267c13e915893671c1c9c249b18dba1ad24a3c1d5128e0d824d7c6d90dd6173a4c6c98d213126564ca827d050e44224d6d141217209f48d3464f8c9e42624d4c6d329e126961ae836105820ce24d1c03f1629268613e82891fa5267eadf90aa933b1d6c0ce8976907b0b6441e494785ae251a2eecaff0bba09fc14290ac932f17cc1ae43fd812e115c1fe49938ad2264a4cad08b0502423a4c9c085082a52d42ef4991a29e09e48d3498da21e09e4893497b87a6014a4bcc97912f62f0c1a28bda9317124c74a49898af20ada4c3c2851fdd261614382891fc5260e14491b293033eb414190aa92ff405487a827b22e925f6a6e897d0506562a4becf9f04fa3f12197c32f096925ee19e834b179d25e61a4834f0686347a4bbc9771a8a0d14689497786960cf4692497592ea2dac5a1830716a525d6a568305061633ea4b9c21d14dd25c6320936c8d0b15b4342496f812a4aca224c3e7089125b6013826e8afb15f428d4681812a09d232fc6f90cbd19f619c867d0d0125ae135835c92d30b041ae45db8bb613342638bf4926b0af449a4967827a00c24aec6db12b9244e48984b092cb22847b54963977e10224b0c6af0a66257e26f859c92bb15f4320495ba8c611c24acc68326b1255e26f868492ab3924a7090e492a7195485749518a7e14f488c494f8b36164c320494d8342084408a833892930f9c9b445158a2a141c2ce491f803e247a4a3c33906b925161fb876e801300241e649438c820ada4a0c63d00490f7638283dc92770b1c19c49398ada24d633e851a9097212c321851a9267131ca874931952a293c1828a92919323246b043bf877e152a486cced121a3562497c22114a524b62fb811708aa05b2224c44908e124ae00e88ea8d031a0428d4929a7de544a493c65523ed190632286410a35249613a89238a220b52490c5710a35247e013816c8ffb14f4106411382261ff248ec21109aa05b408b84709237121c2554917856e0ce41d68648922b0c9c04a854092270c9c10849118d4e1ab415b490f8ffe0842486c30916b5242e1a78b5e921302bcaa3490781220392482d4770955240e5eb83431a3524066408305165d23f632a91de8c3b478c30e48f9890a0842477d14307b24532417c659105d23a646986648273028c5e840d38272034a433c6b30db6152c43348e5811a0cd413748df811602fa46bc63d0cc92326678830916bd227644e8ff6918b37f42168aba9183080c0fd81da915b1b6c36886648eb71d6c4568bd08eb70d2c1a48be683ff1f1492e81ff0eb522fe1198210917b05b410848b98a7a22a215fc8d3057d22d60208a5d26d6137642284dc91631aa41f348ad869e3512454c5231e75229e291950516f1229621d8cae9143060c0c58210913b19547fd489b99062cac1858c8c912f3eb432a8fb0912b236410840f9822200c2078c0f901e20842449c05929d122464488faf0a3e3eb2448c5250a564072447c22b033a0762446c8670d611d5e310875691170db416384770061221e5538ad1060e2ae238acc0d0e2a3042438ca5f28591e2e53e8a7b060e2a220f2c1e50f1521a61b093d705c92086410876490af115c2604195832a279446f8309132d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37be5d08ba31bbb10fc53048fd92a602dc9e788fd23b5254e44b895304fe3774869495392a642aa3e8c5710fa24cfa244c4890421013e02782b69bdb1c243594a4b8442292a6f5cfe5016e3e7a153c2a72a4537a615282b29bcb178c15949eb93d6276a2d3c6550b4d357e3698d5e9bc30894a934ddd8caa433a53ac939066d299637185e28d9356c45328ab7067e29d2337c6c90cdd375e21184250daa1bfa6e6c20f0dd61dba6e5d1e123ce455c4c991249b930eec2db84229b8f1dbc21285b707992a7654e8d979b2e32fa6e0c89300f12a6654c95d5288936f64788dbb91561dba54fd2f303b12a6654c842f153d36d65348be3086e2f726d9c5251b6306dca8e40a5814a10a26d7c1d103960cc258bc3d9162d362e00c944a853b362c14e90dd0a4243626d4ce6f036e38226d3d1d928e6433222cc4590b290ff6101842907f934a6478842899af10e42ed4cb38c62055c9344a9d953a2a7c21d8cd6953b10f421c8a9c859b0db41664945806223c44a24abb95762b022a3c5471d292aee55d8abe80bf024402f80e4975f10fc21a8d28975732cc6de476b818a1daa57ecdc12b3929266618cab197a536c5d64a0f97562ebca3f8afc846b08d45078a4906220d1c11a4da59a82361c1a68be29b47433c2fa91da957710cc21f8aba9adb361c6c184331ad92e2626684cb1b5a364c21b8ae696e310dc6a445c18b822dc421b8b8891e3037447842f98da60be2535c43314d5366e1e0864297d306d45f446cb80fa1b2a6cbca97087e32f26c8c8650601362e14e852f0a4a47ea6b7cad31b0e10dc6b64a1fa1a617d48ef4a11aaca50a2507ca0f1a89220686685f523b11f363e6888085cf0b9c2388a1f142135965208a6f086e2fb26afc6db0dc61b9c4254d5d8a2e146a6adc065166e0c2c6564ce199c2161a027c579065a013c23e474f8e9e36026a7caab193f10ec64f4d4d9ad60c1c6794be197c210d45ee4bfd9a6e1e2a4fccbfd13f1351e5dd830717c92ff65fe8d5b069e2f525fec34b06922ff269bc43b1a69327e0328caf060e327a69acc4318de0c1c6154d338c824d6a64ec35d05ae25622adc0910ab53036606806488eb0ab423a4c0d993a0c1c65545198b124a4428c46598cb21d82587d52312252c0605e80b5108906060c084771541242e4858b0f1601242e1a4890a86470c8c17e4997890630320f8c5cf0b5616b40f8475b8eb6265a452c8a5152930ee31c8c3a81ab03542e7413982722ae2696c76f17d603841e64b9595f60c145ca4d1d9a3a2932363c6f70d8d349649b84089a3f35b456984351b052c3e1a58b0e9a3b52bc53e4d1baa662c62685cb6d06962d4a684cba114c210d45cd4d058562006c06a8dce871f08941c748bb8aca22ea681ccab2b02019246ec8dd1005298e5318a949313516c4c48ca299f7561469f4cf195a20c2c52a4bb981462b5656a8bb916020c245ec4ceb920a3392674c6bb1a7d3396528890d087625d2670d283073123261a783491191337653e8a89061629322c7c8b10d46145c2c74cd9855a24da664c065195e0c2c59d4cc7842e2962525c2250436292a659c4cb1b5d329e68591b2935b42f484e908d132642fa4c8d1af016e430a4c2c985132226b264dd0b9016e467a501ca0305d1326630886230a35324e170949b05d11d662958759048d32168cf85f521712ef65de8fec99031c3c9a94c7f93524d6a63dc565145131e68538fa9050643da136c26d055131c62dd86b901c634d2319c6330c3d319e320830298b751dc1e38e190a920c0a610c5bb1841316608182b8987718ec1e64c2181c60aa2606c2b70a2e19225f7c64105fd084e7d88213215d264614082872139261e291852923a126164c890c6870f0e1c5f78987218d18267cf827f21390e1e5f78985070d180e047840689eb182427a860291f7160437988fa92cf05444b34c05854655d25fac4cb15cd2fce1588a9697e3028c6334bef9fc642e414491a697d722ac2114a7397f629cc21f8bfe97d30f647184bdb87b23bfa5ebc28520392cb659691ee97933ff413d915e93770f5c1e989ba8a0714442814bb7976e0f325d8cd451a7e131c69e4a5394a62d6a56fcbc9176210fc5324a37946e2b7c57984371b392b7e219843f15bd2f3e29792288bbb55ec2ee4bc38f8a200a50dca1b0b9d2f062e290d8896b12d40eb4bb7a586145a5dac6a90d46250a5cfc3bb07ea146a5c2c4351881294e529843516a92dee2168c5a9627170421f8b1296e7090446c41cd83a607341084af786de0454980495d8dc6257251bcaf71b7610d46d04a158062045608a8a14920728dc481941896bf056c5aec5ad0a952d6696e8406969b1b9c36c8664968714cc26f86a30b392d06382866496672d545ae843316b52cbea40956116e610b45c44b25a80a581454c8433153907c60f888ea962f0f4c83a43a987521494a724b0daa163a542db817694b70c2c0324a57869e0d2465a45c194b6170452b4aff807e2bfa474c70511d1265e4cb8c3e96131c14359494386de250a583c63d113125a6174896905c926f601c89bc95ff00dc01d8f8c95cb10a4556c6e314db1b742fb88aa94cf52142054a5f926e102a055c52501551b16a008be10d8a2fe2524c34d1a25140e281859c948f10fc21b8d26948b1854521c4c5081129065f78a71086a2fe251fc8ab0851) (ReplayFast.packedGroup 6 0x19f66a7867d2315353e85b8e69233519f6038919b1c960f4415880e701ee0aac7f091831c9a39443fc8b3106e606542e28d4f233a232ca05867c9ca3308c17f4e4da16e466c2928727126e2e0c89f4e4b80e211ac1ef918305ca340c49e943a814b006c02180a51b1634a26eec293126d06060c381809a9f42dc144827b233a4cfc89f4b3f8c7a2d020c0c0710301169607985a48eeb0f64a1d4727808a0ec602e849109462c3403c434780fa1dd43938839167e02b41a383b09a2b025c4b247cfa8da1f3a425c84b1bed29e66098c19087629e2684c7070b9d33866a78c0c826704cc7814c11844603b22ffd1450bfe46e254fca9f03bd2e9e45686b0974b00dca3583b6974710dc6294ba19622579c6084b9984f645325cacc7105652c1e0e3854095f717141ec8ce0851b4c8c1464a618b62551a376c6ed15710ee61dc8afb00e22984250849d173210ec5d043b9972a2e845838b9507712e7610f862f061630f2332c6650b9e2e5e31b863902b52e565ca849b17492e562468b9d28fe2e5a583cba31bba0ac468a8b97160e2e94af3848f17392c1e158849f1a290ee65d082b114c210ec5cc83b909422bea1dccb99056234245d08b070772392c5ce4b078b5e2e5c451816f278a38d421183f300de2e9c20b92df172a0c2c4f38b071749392e5cb8ba1093e579c5d24983a176260c7f2414d86520532724d1af0bea430a723c0970a85390e11e869f105939062058e3d926e25f2680cf871f2e09f47c249bd95fe26f24d5c9ab1ca925ee4bd860a817301c41588b2f053e0c1405c8787038102e603882b1165e0c1405c8d0119ed29b637188cf14d938de8618e5d235d38be0db824289ab08cc26a49b18daa26c2178c367018a0bc2716cad101462f92714d5230edd018624280609c4707dc9e34e1d98a629fc21f8c509c3701640724e1983ee130a707c2031ac90da61b4836519cd382e969840e9ac7121425549199232358a6c7c46b081d3586139826f0af23dea68acb9908722e8a5ecc937081927fe60d8c15085e304a2a6c54d21c90d3e4ff8d61069e2f6266bc6ad0d4e164c425442d887210b46c7467dab8214d428a835f0cf929d65f28d431af628146c4416d94ea488a030c06102d92f4e87290972156264c8774bc799ae144a103c20712b10d0ea9d8c44867f0cfc1a18bc7067a2f4a1a1c34306923452624d461189108e611c800e9c1314fc12a4df78a2e0f32417c51f0b8a20bc74c4def9b1235141838cfc9bcb100ca9e876e986f452c861827d239929d687d827d22f129ae0098a74913b01944ef8a6b11392e6e36e8a18867f31045cd833f186d372e2ee89fc97270b6433e4a6b93be555c32a8a6a968f0c1c62049fd93ce30645c992df1821249604a81150656249218ac31513fa47ec29391f893fb147c29091fc878f2d1c1e3411f88c2047a4f3c9e713f936de138850925f9368e1548c212b0d2d0e36d86d11685300e249950a93ff27fc1a583491805248e19089232a01367e6aa90ff0a4e44026aac5250a42147c881467fa51a4b4c13a867f097934366868d01885e3402687c2b10c0126861458fac930335544c089a11aa92f3e1248d0f179d366e914827d22fd24be3a1934e852f0a5c4974ac5852e2b1410e8abe9acb082408f88f0998f08546634d5d926e17725adc27d1fad2b1614b892f16b52af655e8abf098e2b125b8c27d22a5295e7dc827b2215279e52b89e695772aec9a6843f16e134be5c28a7c93b72aa44418ae2925f089449746df803600c44ed80be859b0b3436f4c8789be3572517d0ed212a42a451790e2970b2e146214a8595062a142638a8a97f702240724bf78146300a4cbd3cf219512ee25d845c8deb0d3c37a456d8ada265c26f41eb8c8a07aa5aac381070647ca5a2cb4516a9007600e88d303d5291e5238d2e979b46948cf8fe3222a14fc4534a2d84464c940764a19856e152c33d41479432051a4edc8d9023d1e464ed879083df28b40f74bab8b6e366a5d4c6f72be509b606d826c854f15d415340f9848203e2490c23f124127de00d82b113ed24b6104892c94434f7c51040d38676034a48bc36d122d22d600d88b49117090444544db86d2136a32dc5330cb528061a98a0093870c144e14b8989420542027cc05009d2b7e42084f494e7454c13d8ff294d7457413d90d294832eac5fd8c03098e2fda4f6c9391b3d27ae4648ad482a312640a849db86162f32480c901190d0ef61de8d2880ab2ea4a7b8055150918264f589ed13b505461f08df702a2118c1744151891e37dc30484050806382431a8151027a2a8471a81a71542022446f858d019e027411983d105c2214c26a82c11bca54f451b88fd15be2e246e54a1faa7a551a47eca411aca10fc47e49539bea06ec0dc8f8891fb29045358d648c130e746fb840905d204f40a884631c120f4400d8db70566037c47e8e0b193626446f581bb1bde182453948fd85c20b041548c212a7a4fc451b8adf193623f46428da30caa287a304c28512a6182464d4243806e090a705c90d14a210fc3fc4e0993ba37de24c8df69c0f23640ee4e01860608241544b93983e2e4c2668c18829b301415b413b829a04ec0184db7a5a6026449b928d2bb600c41de93ee97572eac26684c91b6d37ee2b892ee9bef0acc1f093ef164937d682691a3036e3f8a6f9d2610565)) (q (ReplayFast.packedGroup 6 0x1dbc0fd93490b6e05dc6f944458b6e142449b8e2888831014287804511b24ce472643ab8a6616721c1d0c507ae42f213bc3e12a1612546b341ff85ca071ca31400ba06e002c37290708017002c7cc908303fe41ec8438441080a42242e28045070638ec1d1845f20fe12bc13b89f71af227bc25e805d0db61b445cd427783fe41ec841907f095e1104022908707ae41dc02e8277097e27bc25e82032ab21b7491e4277a10e0f5c83b800b1f32101484485c5008a0e0c07b8e4d15d2127421d8dac83ff002c2008f98801711040ff80e70756422404e800b20f6421c81b85251c762e0c82480f301f608fc2b884d507ae41dc58682ab04ee23e21d5c00b20f640dc01b90870a4a0a2493794ea80170ffc8449083210e171481b8289006e011412583ab14521d743b2876120ee15942b0855f248a1fac39587e7107201748248589047e0264346803101fa13ec27b845f20fe12b422784510826132c26384b3088a02b407480eb207a002c26d825487070ac41c181ff20e10e0e2df865d206e0e0c84346e5816e19761ec90868a8f14942e2925f1451135681b8f99006e421c1f2903d08ee41dc26a81ff016e41c226ad05d206e421c22080e700e20aac58688db28ee4124a1d81c7267d11de29284d48707268c81e41ffa10e40dc292823708ee41dc1c1853d07ae151c7cc84050802422483d85631d3210540ff882a8a8f421c83b83d7206e0eac844908307fe41ec03f841508be41fc25783eb0faa1f1c401903c88ef11dc7cc80451c9a017400d84411c76151c45085f30cba124c6e38c028cbb40dc84383ff25a6422482485c518f5151e7cc80451c9a006c22090370a8e107c1ff950b2112125414481e48a8f420c81b8f99006e01740228441210e41ec206849308be542c2a3907f128a498406e80fd27a21544824875d04f653aa23bc0451c9a017400d8441206e421c71d84050802422483d818b030611dc05f88d9093a22840ed865d209209f474981e5106a104c92e944e8cbb017415092ef289a14241908e830dbd110622083e320e113563e785de88830f4405b903687932ac412d8a8e871319a41c4437b8dca10c421d8cc4838b080c0fd81d8834f38b453a418183be0ee20a9cc210792368a050c7f106f62a840c081c506f62a843f881811ed60dec2358aa1011e101c24780a10b2e164404487f10302033c02388df08da006c1f084410b2e16445508089008e1c8c0a980cf11be006c3f882e109aa19041628a248143006c231846d06f62a843f8818108d6023c20381a70142071432e848f1acd02862cd80891bca02844d7465d86f611ac550808f080e069c2cd859316ee022402387f10302033c46f846d003612ac0a8844181422fbc26a43cf886e2ae20d3c37b15421fc40c081a7038b12647b541a786f62a843f88181034e123c0478b77008e118c04488df1ace11046b188be834f2ddc1bd846b15421fc40c08463034e11b425581c507c238d20e2caa1011e101c0a8833b07a257042bf80cf013a04841e793f100aa23f451b8b3305e607143a5874d0efe21d4148865d016e249a599c5db099a2ccc4fc4b7786f62a840478089019e127c24d84911b8e359a512c597144a056a1bdc7f1039e072400d80b503aa4edc1bd4b33886e2fb447d8d928bb7176c8db49f9899a2fd24d7caad1d410cfe4fc86c9086a0cfa0b3c16705f91fc62358001013a5332212c7f11eed0d164d79252810f00f4043433d868a32d460f833d19510d163438c0f068a0d2c65242a788460a9c2124adf84020814489448989120ada171c2e300c9133e4868ad50992133a50ac9df1909045e08b809a86f3004c2f9837890df171486248438482521c04c8a14875300dc1d446519c9e378c6888eb08c1b019460c8ba1182d172600185810df2168c1a2866b0b92194430646998cfa09a416086e30dba55322e4c66b0df235a4421886f0b92195434c49d580e20ac459948858a362214136491f8dba2752435c91f0ab51bd626686f48cfb009c00b82690bc507ce93e8adf0f7d04b6852910d025a45848b885250cfa1f0c3b381f28cfb45c407b87991f9907ce09694c922c104b603a812d08d245ca096d1710a7e03dc7e69147006e195442493a90eba0f5c3f5916908d62c34821847308fe51ec8b741298cfa006c85b919b0a4a3b6c43583d907ae462c8c6804500ba39340b781890316060c82581291fc211dc01880fd16ee06ac7524129a33621ac33e83d9231601141eb918d1c9a42dc0c4904b0a4a1f6c6a7919d0ec220e43b2873d007605bc02e801b03e604a48c8913f013200c407e812c9a9f466c435867d07b2462c02283d7231a39340c4904b080a3f8422f83ff232e465427e919090d742dc435803f006e462c7f08d4f080a46726a7d0b710d600dc7f0803f231600cc33e9113233614fc29285c50ab220ac3e28d4f1c9a46342ef84012321393602e83df00f1353e43590b700760624825486ba226466c29f90b70a4a353c8ce85c510d5353e6a78fe1216e101405b918a9a9f42dc8cd91130a7e14946a7886a9c970f8c03c4d4fa33617148ce919b216e149442487650f822de48c5845f232e0ffc2359195232213f4825467da226466c85b85250cfa46341eb8d4f10921d743b2875f01ee1f143e087171fc2177c5bc8e992322462c1ff919c9a9f42dc01b80f71fc1) (q (ReplayFast.packedGroup 6 0x1b740d1923d03f64e1c478456181e601cc91e86dd271913567cf85f51fc912b62b08065095a13522b0cc1305622a5c65e855f19561c0c2b0857f0b32330cae388af0f5a21540f78cbb2b124d1a2b0c70b2516157e65e8cb70c0210d45f944d5997a0ac454b864b1a0632ac20b8435196e16bc2e7870719825622256c2b1152e32f43258435196e16646818cab2b8e292496f81ef2b11121e26a8c1289031be43798d88888b1234a86442d92ea294421e87f880c30aac03040d7abd6554a030c445085a01c42b8823f28ae09cc99f8937002e007c01380950cf201d4256848126fe08ac25580612a0249fc2d280fb125a36f4039406180e201d4256848126fe12ac2b88273085a4cfc04a8027126e515c9ef80d7047e54f43e8806109b251dc5988177090d0186a9e807100ea4dfc25594770592146c03880750956190c03085a4890312b449b842d267e19e406b84812a7a1acc384817700e5120629a857104e6025499f802728ae01c41a984d900ea01c42d2937f090212aa256c0710ae209cc04a842d004e515c3828b3f2c02558c2d244878d8a0f764a98df51fd606d482b422b9abe234c25540d7845612b406b93df25b24cfa06bc48701ae01c42569457272208ac2b8855f0d4e25bc108816b00ea12ac15183dc890f12b406b807128ae08ac2b8855f12de0d54108854110d6121c15189108abf08ac2b880bb27f112b61558445a7be0d7c49b8535081111062b89457161d10b611e85330ae208fc977945706be4dfc35186a90796248428b8a3f00e50f2ea2b88b10bd60a8c3e8401d8e0a0074474427f8bba2744003827f1c890a7e14f899707b20702187c7f90872243214fc29f279e09e414283d91fa50a7eaab83d914e507067d690ab04fe555a0bdc56b0b7902e66ae840a80e701cc24881c100e601d403880b906de05ac3238c5b2a2e01d403880f70b4a391c4b141759732431205cc0750562269c0388b2f053e564c05c821f06fa1ebc3a1817b02ae10b40ba41c1838201cc158807500e20f2c1878600879705ac62d8440861f01d415880730922269c0388b2f061e055414f80b92b26087c98a430f80ea01cc07b81c100e2039c220805d07960aac284850b017211a423582e5061e0ba42d295010ca111062488bbe885b1e1c68641c180ea01cc323863f038201c43738469085a1694235830e885b18ec48d41c180ea343a0bac1c119ed01ce216807501720ac40388b2f053e0c2c4d3860112821114362807302b212b42208e550f5e1d0c0ba8121128218844b444ad885a01d405c82b100e22cbc14f830b134e18f43008941088a1b146b68e5505fe1ecc15a82c1103626ac30f8d20888b01d4158829f056201d42228795085a01c4597807302b2087c18580b90c02269c4a08d6d00c601ac5bf8ba90f5e1d0c0ba812111ed111603a807105622cbc14f821f00ea0ac40398071165e10b40ac830b017218044d388e7128211042228ba90f5e1d0c0ba8121017608ac031806b11e9111622294cf056231b2222c2b108722dea216c075056201cc0388b2f053e087c9a787430f5e4a8c158807500e22cbc039829f043e4d3c3a187af037e0ac403a8071165e01cc14f842d043e4d3c3a187af0e821fdc0ac8d990d7a4a92216c07500e20ac414f8b2f043e01cc9a787430f5e06fc9518d7e80e72464216807288831b3c6d084391b390f260228e4a878708a447a43c196ce295421f8b688767158ca6b926d24ba10f4940425f84be1bec37e8d3e84bf36043818d42836734fc21f8d40827f154c0d941378b6e108c6e481370e4e04fa11cd05f02db0f64834413f827e16dc3b780dd02ee4dac204413f8b6e108c1e18dc902ee04dc09f85b708460f0c3b780dd03f6080c2878888827f128c52e4137a4c2111425685b70ede037410482030182108c1e083c3074e05dc6e4853b0a1e142427f841318ce04dc206809d14ba4dac020816f006204fc0d18407118211a422f833b108e0ad41598a1b2b6e3424377816d2bbe08e455583b306ee1ebc3fd8a9b11062a4a11cc239193e303211cd351195e10ec11c41e384fa45420b6c1a301fa06ac04e816d03c6097c21d93511aa634646a88ced25421e9c441425f87660ddc12f87af0ff6276a1d9ca7d157a30da12fd26325461eac3ce825f1562131c55b425fa5422a0c1e4831b15d9078e0f18a7f15722b2c5468aaf27ca2b320f1c2391a7e35c467b8d211aee088c0cb81e284730894076816910321ec427587b7176105b604e816d04720ecc12f8d431a4632349f38d8087672ad45758ac315224f94578425f8876356464a8d3118221cd412f423997fa31520b6c16d0f1634dc504416d82da35546cf852f1b3505b61d9865502da08e4a23908504fa411211cd09721fe43d411c90ee8767002c39c812b220643f487890f90e6e497439441378b6e49840bb82b30a1e16dc93084231b9a37240bb83c30a920f043b780dd095a111410185cd03d216641d98045080a1104518803100f22edc09b846908be3594163832513ce22744fe43b389fe1424285850f0b6e108c6e68dc902ee0f0c1e0876f03f60374256820918ce16642e6840914ba4dac020816f027e00c407e81ef176e0ecc315829d19c2157c81290bb172243222afd44709b751cc82744d5952e028c5d6414585d205149a244b3808a127403c44ad8b6e) (ReplayFast.packedGroup 6 0x2862027c001009d163e000858e822b000408a46eb8002257a373c0011685073600081cc8dc300044b046d98002244236bc00114191b2600089128d230004487466d800222f2004c0010011112600084488c27000448e45d9800225222c4c00111410afe00082be81e3000407844e38002138a28bc0010a2d07a600081e88a1b000428644e580021392270c00109c1137e00084de89630004258447d800211f223dc00108f50f9e00083e6830b00040c243ad80020eb2198c0010661043e000810e856f000415b42118002084225ac1910ea10bbe00082b100364a4c1778c98888311044628ce8888333a421d8dfc884f0c1c5dd44259646154c590425792f2095a1d5c21f10a1095e1dc8257189104ee06e813a87031b6c49a4371861656721b7c6130c4a146a1b6c001045222521a2c3cd0a1e00c215dcb9f1b750a9e5c9835c82db4fbc49b82a6807f41a401f906b02da417c83382bb1f1610048318563068a002c34786b7008a004c417906100ba117c63e89ef05d2335215dc03f20d61714813852b02da417c01b8289048e1d8441c881105750d160b6846920bd0aee234800a82db05b4813903b007e41ac83485c513450a2e13e94d884733874a338a86807f409c01f83d1047202dc82f4239873a00fe11c8f8b051600fc1ff906303be0aec1a28ca1068f04dc4c5815c868b41a41919061067f300c0ae432387ae10545638c4b01462f7215dc239007e077c1ff906305163e2c8139069057641046fd832320c20a9c1eb84151b6a312c0518ac6864701740ae84b31ace0c4e2498dc6857709ec04088db0eba4974a27843117450a2e11c8f8b204e41a4073806111b6410211cc405007f08e483490270a4a417c01f83990f861d9c715427f8b120eaa133c62113b908ee6098cab06922eb2105c20b0476434c14491f084770a14145910284173ec481082871ff50816100832283fb1954005400180020db40fe8205041601c4234846b04760ba413386d7080a0d1211dc00108d208ec1b6826706b60cf47838edd292e3bfa133c20b00e2494c00084690dc21b64aa8420b8416000420280f70689082e000845f08d611a411d81fd040a0dbc0ec826715aa0c4c6d482bb041600dc7b38f7104fe3d52189cdd51bf237446f88e031c66175ca198ec8857736a40db820b006e38c40058e2704ff092432a872e84cf393c6f18e151dd63b9c1058db08477510c000420f8cda3712105c5252871075e3c88b4516e90206292827b076d001e033806d00610006000800728e639d2003c007041e001c727800101023cb47794081800e393c0408001041607f41b884411d6209ec38e40079c1a14fc000823b00e2075c003423b9c1a14fc000836f000e00e445383d90b7e08d4929864b00ea25d2003ce0d0a7e000442989d9000e4dec01f88490fe21d747018ddf248a0bb439442358a46109a04fc439287502060409457013e00047778e4f13c600fca7587650f820d1c107d37b0fe2378a04fd4a10002027c77f8ec31cea09e401f82470eba1d943c487c1041e1f94429420f9d863834769826705da0c4c27d82ba813f000411a80e7013e083c0c4937a841f383429f81d78476494a04fc0e700020dbc0eb809f041e0b7c24f8774847716fc453420f88da2d3204fc1d7010215fc1b78b3105c2276404f837283af02042bf800106de214c04f8373013a0db4375820f03fa08141b7864b169a17aca29924f0c360b540eb8d8b0bb20f842528429067d08d6040857f00020db437586d903fa0dbc373823b013a027c1c0842504fe192c5a694530bd6186c92784b5046a17667068e5317b60ea211ac36d0d9201d411a8be9077109fe1b7827f14a1109611d809d000207f4102836f02de01c40c481d70f1651941b6836f169a514c30d86c91ca6385c0988ef8870302042bf823b013e00041b78381084a062416f84a3155510961b78d1c87030dbc038807507b2346a13fc07106de0dca11dc36f13b22d3442982e1166201c4555409f813a1e9c13f40818102027c04e823b0f4e39ea11dc28b0512394a04fc00726f61fc46f382871bfd0206706809f0a7e00041c0808110a62764003937b007e53ac3f8875d0ec2380c6f38ddf1bfe20e434885d91d2e08ec6ed4081800200e404f80811cf653ac3b287c1068f148c3cc4081813e00041b68371068e15742b28271010239121a3c0010072027c2918afa813f00041b683711dfe3ddc21285291cea00fc14382470ec220e404f8f7d13b202741a38a671d85049e08181268f4f0a144e88f048f2b14cc436850c8f0f1c2c9a942818502352a3bfc39d1acd1dbe5d78a468373086413041b5837206d480d474b8a462e0239ad2d3126e1f7c494428185020a1c5b84281a1420a048654729a5ee003412a472780e226e21e5c6af079500a601488848de7080c56f46e586da25321dec02307791b3e03a8b0c863f1c2418f415d808a3932099c15d02651b161c889bc852f2b1427382968d7b086c663468d870a2d52136c5b504d9018615880608cbb011c05f8583839e1fc42c14651844e139c5a480711bc1190e2348a448c7f22ac69640d3933a034a31dcc9d06c10cce1b68332877b00541de462b8026381a300c3d11531163e383858e8beb275452945bd9216255a2c4c533176915ae3e6880283df27dc6d581ef033e15846b3938d07e6)))) (q (q (ReplayFast.packedGroup 6 0x1864474816b0b32008c9c88241002624f41ab8a17171e01d404f416b80461864423402390a6008c05e80b50176006c432816b05e24ed4970801905f90bc605e80b511a105ae00d894f11a1008e429939102d61b8c323864505e2253c011801b00ea0f3417cc7c900e50bc642982f906aa05ac37192e100320bc417e82091c2611bc70582a885e3214c0b593910c8e0bc446d82b285e316644d4416b90a654fc45f8853085605acad4939105f20d5466482b305fe006447386d90b760bc455d48e798d616e4700416b90a60c0c0b5939111b701d425542f985f248c4181442b86ae577417c8e8d113202d492842f9a76a10ac17c48539662189c0a7885284c70d5c13148c592022c9c59441c3831e096c0e14335a7ee0d4419a48bf8b320ed646688a285f70bec441853f0d82015c92c83b4917b170c41142bf8b36164c15f48b181ce1f7c05448af844652aa450c7b510d5227e050847090cf0d449284809901229ea32ecf6b00b64d1402c865c8d1f362c0ae8d288cb314ac3c1868f0cb11f2e158801b12891aae17482d287030ac400d8381122d1a7e172835108f91796158801b06b60e0471f455f88d2489a26ec03b09b9106e74e841a8a6f1e2c9ad8cdc86330c644fc8aed09922bca26ec7830eca1cf43ae87eb0f9649d4265927a877707dc37443979ed6010452e92cb103a0cc21bdc8d909c10b4e1bd855e859f4ddc52e41eb870e26140b1c08d26d503c64ca898c803317ac16c92f30d561abc352801902c601c498781eb057a05ac0789318857b26d425541eb80ea058e3578162803300643579318803317ac16c8f5d25e61abc078801882c711a400c8410805307ac014401982c617ac16c80190e460b4415e83210566308435586a503d6090464c869f03f613bc59242bd82c61aac12089a910ce0af42d68c98854b2f8453441638bd60b6400c872305a500662f583bb06ae0d5416982cf004e00840b18019039a039443389a925b64e44592401987760d5400c92d30bd60d5c1698027072e318454f81fb054a0aa468482b2854b17ac12084110ae614dc45540e5854a03946f440198bd60eec1ab8355059e0b4c0b1830307760d542f5835705a6009c16781630032073413782410c462572137c2a104dd00661dd85eb06ae0d54169801900420e5c12083c326ba362a1ddc623077503962d780e487770eec38393c909ba4faca2944dd87761c1c9e4839719a24ed418143bb8bca0acc1dd840124c24e443bf43bba7d6101c15980bd016a26c430c93910bd6090444f93b905424b7426e8b2527de17f41dd84aa913f0e5c96988c10551225635785e50d461aa421582b703d21abc00980bb113e0aca215c42b0d5e179623681de885711b437185990d5e230405d80130bca100c35187f308564e443138b24911b0ac400d886c91131f2439b488599a2230430342f1992e10fc1858b3c8007000c1784879800635a243ac003131d1d56001875483eb000c0fa471f80061c7a435c00310f120a60018828904f000c41348238006208a433c6ab0d4a0ada429c35705d121461ab819a83b308a40ec8e130406181a425c6791591211e3828ba6847308e470e843b087a31b202dc05b268920d68e685c5239520bea5b8360904314f48494809949a29f440487430755202653e87af2bc5179e0f282b116fd00062f382b100362024330800102b6100c512891f026e542c02e849714b9179e40486610bce07a240cc34b088120264568b9703d1022e044808b0f991fde246950a8fe714cc35485930a2e146a2c1c05b00b2160a3f8c1b710423a7a268c80909a11e9e04987a68fcf19ac68b47df80fa01fc096476dab6e4a4a39bd3ef056519d632a89cc848f00ec93882468c0f01c400d806d0ba3019c1b642bf92560afa2dcd2d308190f761c383dd07710096234849d004913de1b98bb914a10a0e68082830512408a127c849179d00963ef824f09ee4b8401244f7849e1f7c9bf801b02130424012424f8e1213bc0fd87f70fe21f7c1d1937f00364e44343824f0b260ffc20282b30fce49841a986750b72146c2e884f68b5342fc86084af218513de159829307c60f240ae845f08d6013440c84f70e6e1d7442785a90016181c6e9876d0fe620bc80b90110836406a417c035109243c419190e88c0f485480f922509fa487a2d4c6070a4214bc87d8fad206616a487a44f7a48a49746e98253286213dc9029201200e52fc9014819885a44747da9039223613f488f46758b264dfc13a83e31ed5093e38484ef03f61fdc3ef83a326fe006c35b86b1111a0d4c33a881104ea093c04c840c8dff1bfc51f48118b720aca3f8c70909de07e43f847f7a52e228a3f8c7f125c20c0a3f8d3c726fe07e41d1801b0b26319a3efc3e30fee4dfc1ff85990fe20acc93087de8fef1c2435886790d6e4e441ac431d831e0c723f8d37f27221c243f383590cf21ac41ff85990566498430045b98b720aa23f3c3a326fe006c384953d02ba219a3f2ce0105651f7e54b8cb7086e32fa3e8c5af0e891e5609b8e951941000600087948913000424447cf800221aa3e6c00112c9045e00081168f6f00044f247b1800236ba3d3c0011a29156e000855a8f33000442545a5800216920a6c00102991e460008cd68eeb00046fb475180022492394c001190d15b6000856c828f00040a3471d8002) (ReplayFast.packedGroup 6 0x184a2b9c099039d13ce15880312b3e14549bf82f8891702642b78189268a3dac231805b00b21ec4245896f02da0ca4279448b89160acc2e58599085218ecaed448b85ba0aa49f786e30dba23ac2b9848b098218ec71184aa8d8b062417f878d05fa1b4c987805a8133062416b806900ea006c0a7848f12ce1264050840900ea025c04c801b04661d4417f894f0db62692077c09d01dd16362d787ca851714ac14544218d8a1082287c50f0b1909be048826e8de7006441e4371843e0dc22f8c1f70de508fe101823e877b00841de417d804a05f217ac2b105e9133e32584ce8a47148ca8343b187c20ec225dc5f1097515b6288856c8f230b0417f427780e209da3a8c0930f6d1bd62cd87908437086c37a467b802627b211fc1f70ea1051e11f814682d729440b5890c8bd30b0417e45db86c20d7419282e489ff15c4977896f0b1112f646d8ad0874b29842f143198632144c21e85da835b06b40ba42f78036359c1f983e9074a13fc1d184090bd21b749c684bd019e0bda2f4c3f3247a572c10185e8874b0fcc0d1954b115636f43a283a50cf6570420347f589ce19dc31387f5114202bc4058072914319dc00d8d671982552c3a2931f115521be43790c6913b0f9c262486587ca02742064323a9e60c8a40ec8b31f6d1f7e33488a08eff0234abb45838efe101a2aac2b1003622fa0e4c04102c615542c181c884e315c479182708f87570412b8f4b0c391ade6a0843b1aad1aae6588a5b16791a3e369930c8ccb08b496a4639a4724cb443245b18e1a235a2c6c4ff0a122fba0bfc63916b9016e0bf805a85c7038420f82c9826e0f32019c58d0066103215ec4b312d20b94174869105920d72019c4910936128c362842107c6163423488ad057a23ac0198dcf039e0fdc2d8805d1d2a0b8c0ae83450a1e23dc41745b185f210a407083c88b1b1b1421083e308d200cc1ff849b076223ac21181cf0af31c2c33244b393ce0d8405943df87be3a52210caff1f4600d481441c38f021e740e143478c7a234217ac5b10b5e53fa00ac01f002a207407b92cb066106b60d6800f0a460bd43e18767109242c434e8103010d0c8e07387df014d070606c8e8d00d651dc46883f71b8d060662282b114f904fe2bc832281eb555c0e08279050a3f4a077c121036e0602059c0b307c611a423580ef01ea126c35540f581de11ac01f845f08d20f8c05980f5093a0ba409f8d031ab610c4ad4413fa352468c8d084dd217103d6077846b08d20f8c05986aa81df03dc47280ef056211ac23483e301660aac49b889c81df01cc059c3e3068e16bc234813f002611ac22f83a308022ab444980b309661a3a059c0f5016603ba1a3c13f08020d1a052c7c9014904fe1d1858d11ca0fdc1fa846908d61adc0ef813f084253f41748dca884304fc234845f08d60114472858d07ee004c4858421155a243c03180fb119d243e234868e92170b8c3e4868f85d22a72171c1df0d6e107c1748a9d05564f0c6e5413f8b1a0114472846908be11ac1fb801309361274246868f12160364118930f102a0aac08a86ef0da64f0c16f8d9115ca0b8c2ee8c1316622c444808c17074e04fa485c013093a1a3c0ae87368d1f011415885af0d1d2396206858d91ca1634235846907c610144858061039e227624d82e9113a27fa485c8e50b1a0f8c235846905d25122472c58d07c6101423581df08d214d40228013056216442e585cd05d2199403282d3093a12347b58a0f14762cc46fa458d88d214d42c685af143d16361f183ff068f05dc1a38422839f01cc6b341c98026163404681c9039e03e401888e50542043a480c065167a32c45198cce91f30fd45f5472f8e5e1e0a47acb2d11ea2f5c87f48f5850e2682473c0710471137e32a94c085371d543c2829a86271a8c189432f89be4bbc2ad854105460cbc10848dba7da361226dc4db0ff122ee328838b17a903be40a80ef022921fe1dc886d836e003a2e0cb130b81072e0e581d10421052e0a581de90cb1bf437b8dbe85070a0c680903504f6411a429c87f0f051fc670c93488eef3fac7f48ff109ba3e7a196c32d23911b661f1808a88f70adc192847a865b416c19691d48d8300ec14394748c8f09f445d454785121fc2125c24b274e151a1a7c34f14451916ae08503148513a64db88a902e9136e21781d688570c941ae43d58eee193a196d1cd09ba431a191c32d04e900461ea8b14801f4094191904f0022003c81c43238722416482783d90855003e82c853f20b6171422f846920aa002c11b800f1f1206b4144875920ad003e2009057001e414a189c6a9056d02a6038801b09fe14246994011a04a136c0229059204a149405483d107ae10141ff90511f12414c234845f00ba415c0059055095e175c81c853f002215a481f823f00c237ec4f7815d09660c4c70f40a9873a02a481290590a4a10141ff8f8920a609ec142903f209a01846fd8915207213a4828816d0bbe0c8c3e2869b1056359c2df86c089d316240ae40a9a04a416429283e3080a3e241db875f0e2e1d94395875d0f8a0ffc829807f035a02a407390390bbe1b0482885bf00ba12cc70e442ba04a02dc82742f18e3e13a2120cc5d16360c2c620416b886a075a04fc2b100361854314886c8007065c0014023804618640b585930b36027c00d88e8813f05ac2cd85930046)) (q (ReplayFast.packedGroup 6 0x3502077c6310c5e33fa054c0a92a2d00fe247860c805f1d6c01f84b7005e03bc09d402f81ea00bc58a89e8896f182444041c58e6612dc257939282773e8440e8ff681c3038409d81c48c772b3456984c7159518de9ee8d668c672d4c4d58b4e846b14fc11a461d891a054a300cc3f18ae4e4c62745f797a22f9c9c98bde8b3b01743ba457390122a2227fc6bf19ed0c6617b831889171af4525897288474e4430c87050846359c42592da8847166431d43d399fa36246be8d8315a6323c6ba876b17cd0e3e3c99394869b01146e041e383c6475213fc18b0ab6001a0b1c0f702c50996200842283e31c2c0f84217842e187c957863284c3131c1c74181843e284413041198c6e17da00fcd43069a2f9200ec181012e006c08c83d1003a4fbc00f8ca107ea4d8c2cb822b0b5e10a402c846516be1734224418196a200749f7801f0b5e10a408c820902da03b44bd89a91b9e122a08cc955003a4fbc00f85af012e006c0368d2901fa05bc1e8842900b211942ce816d01da0994438401d803a0ab4076809707a2046449b817d1ed64f44205417d8036060c0c5806d00ce12c42f989070b1104661e8809716a2255400e80ed023209940f283b902fa06042188c151882317c1a686f70c3a0d7413f8b1b0306129c2f4878c84ff0c2caf68c5d184e341431e85728303007407683d1012e255413281e50b7e05f408c83b916a206045408a7715160d3472a861d0f560d743c08b7d1a222814541849d0d06289c68e4119803a4e644aa80ed012e0464132c9bb0f9504661e881e4803b007400fc097056500761e983d1012e2d4413282a101da006c0e78411003e00740c1818b00da019c27f85890ab60464018401d8ae20a8c00d8f6b0a82071c13f85330dce10b400e835e803f11940c4805b003e15042f4849b08590f4e04b860084cb0a4c07689550f6e1f0c3e583d707a6015c801826522c91f2e4e783d917911f0e52b83d914251ede04b84ea8f1b309c5a38c5c89d7508c0c940ed89d60f4404b808b008202fc5a882b327de073c0f6849d261a10b436980ed0c0113ae1e880970116010405f93990e4e1674275870b00024a2c68282d28b3b2c5c2ce472783121972275c95507a2025c0458041017e4e645a88ceb055a022c020801b0306062c033849300620dec3ca84030c2e13aa2ced06d07ae41ba26dc5891b15026e43482e8812f0f44158809b039e026c24d809681370ac43e486d50b6e16cc04d930f0f1a23ac299882d057f167400982be812f03dc3c68b5100e20ac404d84db26fe145404b86ab085e356a26dc0710562136a04dc0f70821025e3c683d128ee4dfc11880f315ee018c03582b100c2570428187270c86026c369840908e20bfc04b814f05821f0a3c6c07105622d44187807107a22412268c105095e1544268476d94a21fe421b81d68abf11dc109c21305122d6a26ccd8b268a1ec426c4477a206157c07b878d0abe1db43b48477008a006c232808b001613ac0184477a45244dc2af87b7001600ec02e92071c661d943e08477171a47f223bc401242e0f5c23b455fa0421edc00587cb23fa157c0db845f24421da4a8e47cb8f6e002c01d94708f6f11ac3c6d47323f91db688183e3097247f23b4c52b25691d4619b8a3d14d5046608c82de8e53227c20445618d52188c30886af0d46004c39444cd9b0a0c2c6a04343929e33d20c9cc450eda31b40c98769164208843a88c630616578c0cfc92f0f5d064e6398193188a1db463687691642133419d819f082e008c1828c75183630b41a087d31871067e266833b032631143b6856118d2067ca13878d18ea0d0461c83431d4d1e36382861925d515860c9876d18da3114381875118c61da45908159098e31d4011849f041e08e40909542899b064c3b68c6d188a1c0c3a88c630ed22c840ac92df099a31a42638c7500464de2266c76d0326158424f823883271db463683b91836064c26684c918ea31a424f87f4832731143a88c6325be064c20b476d8ed22c843a88c63188a51fc24d8c728ed312743b442bb857628fa3b4c071094208e23a8c75109262c823a8cc45091a31b42488c732bc61ebc3a19477179630b2184c309196512a63138dec86874cd402a4193988a306c48183430ea2064ca628c2d060a0c1c59084a918e5064e100819309422c820c9c30b03251d46622876904021d44590947f03270c14639819318591da662294c5185a0c141838b21094631ca3a8c4e711cd1cce72a8801268518ce26686330146217a024c0490efe237c19c40e581ca12746578613058701dc033814303360b6439940e5893a32bc03b8d3f00ce184c020814300e2006c17282e9056a0cec1a88d19016a2c0401886070586039467686c5092610046a881a31aa64a843d087fb11064dbc1d384231a911cce02080710306022c23086de8d8b0b644ad437b80360dea31dc6190ed9184e0a181d88af314fc3b482348ae70bfc1628b5e8a0f23ac2bc41e183c249cc23844f39f56406c7c9872f202513ae07e8d8b02de511a245c30306e50356158801b0e16000406a40ed9d1a226204cc4eb0e6603b204bc0430916018c07d80f3021e025c71a87c90062141c4844097891603cc07d806301320b5c16e84f3012e184c2b944f3891603cc07d810f00c60aac02184f28ae7122c15885728c27062424d848d0d8a) (q (ReplayFast.packedGroup 6 0x53c0ef82e7080602d415d800081f316641ce807703c20b24285817f0126231c2cb85910562006c5af86410db601bc03482ad01f20ba423084990016215c07f8257079e369c2678a4081ff17cc3a840f988c6493c07c8c930f1e1ca2049c2c90a162d7c36d806f00d201dc0f085cb0b320ac400d839b01fe0d740498d2902da24ea049c59901fe0e74034806f0562006c2cb85910592142c5af86410db6172c1df817f00ee0784156849906ba006c1cd8233058605ac04942c385ae259c3e7833881270f4416186f30ffe54041638691053a222c0188093084226b412480b70eba46ac8d68ebd222d03fe19d85970b220ac400d82c90a160e745af86410c5a172c1df817f00de01dc0f082ad07a216640d5939906a24cfc0a786c505ca17e423084b701fe100c000c16b135a02dc00040ff852e05ac6f5800f01fe06b42b98567115e2e120d6c1ad136d03fe16680ff1a0e0e544db8b1e859b0b342fa8d592a2249a2166c5c729562e2a164c07703c20e7415685cd0b9616442cc85970562006c28d83ad07ce0b94170806900de0e6c0a7835d12720b0e005833883c316442cb82b1003617342e582c3075a078432083e116bd07862cb85990b220e742e585cd0562006c24f85d905860784037806909ca0b342f9802729fa0f843a841e1875a0ac400d835b064a250c0f042c3873a01bc03485910b2e0ac400d849f0b9a172c2cc82ad17de2cc4164851b0586002c2f242c386f20b0a164c3e10b22165c158801b093e2fbc59885cd0b9616641ce82ad0a961b6c164827106660b0a164c5cb07c2152c36d839d055a16640058e3e85870d6c19e83ce844f49fc4b884aa83b315fc22082530d8e086414b8223044e076453742538d42347a126ca6915722b4c3998aca841b14bc39741f58a5e1da20e4d0e52156264c84b41b588d20012097c18f03e904b6134814c825751dc59f84aa82530d4496a411985ca071c4b68922821735ac38d8d38820b193c1ea877280a3042c028410181ee0722053c11925b9020e20f816c80ff1b649b5400d9b6e12c2000c2b1055a4f7c8a185cb0b9a000420191ad222e01fc4c991ab07c2003203fc2b100020f4400e800d811601742c7936b14ba0b0c2ec400ba7be3492002c3ff08d60f8c22f812d000a01fc0418037001614bc006800f04921d7492e87eb014e41f484085d7095e112c1f58473082a04bc83a40a78a5e09243af87170ec621043ae925d014d0036041800b0a5e11ac1f1845f025a001401b807f070a011420287830eba1d943b1875f24ba1cf439588410e2e04040068105036e09345d28dd90e7204ac073821d050a03fc0b78f6b016606d40948ee501d20bc20dac97f29de464a094c52f1d92195427c820d275104162979219238a029e764865509f613e49d48557085e0fb2006c7830ec621043ae852f006e08dc2eb84dd020a511c389816f009a01e407380611a22452c7649178801711ac00583e308be04b41ff8005010600dc11b807f070a011405395d10a4a003425781051c66511c3ae816f0e26013403c80e700c234448bd400d8a4a002c90d9135036e38cc29f8ba51bb21ce43ae828504f604a40069245016645dc12982930e91029e235800b006e01fc22f80a72436487c0db8e330eba1d9492e872b101e21f2053c46b001601fc05392251c661d7492e87eb07de13ec47640a788d613f40054083825a11ac1f1845f000a020c87e800b09fa43e2041c07f07fe117c2358083206240bc81985d7095e029c3ec87d50e321f1c278844b001a11cc097902b082a53ea053c46b2062117c81784af07fe0fac7488415204640ac03082c8810701fc1ff845f014e43ec86190f30caa14842eb81050bc2213c92e87eb0106113c8718473025f1b3c16440a7806a01fc22f83ff036e04bc86085a909a2041493a85510fde1c943eb80a7086a0faa097c1b7006a01fc22f84fd1cce43d432a81b50fba1f643ea873f0e5a210438b8101025e04ac0538ec909ea03fc10e80e90ba6175434585ef03ea170c41341b588be0ffc87a83e3008a020c87083b105920ac403086cf214e1234a278413134d020e1eb8082800b10140028fad1f3e3e1444b8fab1f623ea429085e10bae106a002c405000a406c0059017203e12bc08285251c661ce4a23875d036a05bc92e87eb01663a441d78fd7025201842b883211ed609d2002c4050a5e0c8c7ca800f1f263e4432a85d7095e178442788590fd61d9c228800510910c8e29784050eee0c8c80c865509e50c8e3c1875f0e2e1d8c420875d24ba00ec202853509ba405432a8ec909ea13e434385ef275216fc217835f289e3f3a096c45f08d60ffc202812d202240347d3900b09ba3e3a096c45f08d60ffc0968323006e1a74319800f20e6137c83c46338a5e1e0c3b188410c6648248df8653241d18ce26e8633237a47fc26fc3d709bd1a760059211242a36cc9064323a17e437c87590f121de175c32a83d70ff904b622f846b07fe0b2403080e7064634440964323a05a43b48758035036e041419142c980ba0f8c0228079067e124c164420d887a155a041c53d082a020c1064633a42a41e426e920a88b718cc5b642bb802602f446088d90062334422d82ba87bb077c1ee460d8cee334a304c615073a2d6225bce0f25310f3e85c9473233d04ee007869d036e39747f240f5879e) (ReplayFast.packedGroup 6 0x269c0728d7b27ca3152072c0d91616202c37186d50dba02bc7468775271a362493f8be5056a26aa05dc099003e28d46818b6b169e039415880bb165e2db4057880b1c71039604c801f19f628d467883c1086a002c5b095b70fa238e204cc01f19f60aac678843f055a563a00fc3650112026424e801f06161bf45b680e514aa03ac5a783410cd6119c3d5879d01fe2caca3b80e916c60ad4317845b063621e458182590b3e4c343698e0081ff1e0404480ff16d2168c411862f28ee2d8a07fc0bd16c228e44f040eb893a340c04482c101d30bf417f81f90da613ba070c2930696168c07040e586162db46818089056208c41558b691136168c05d8b4f29f20b045b189e10c5e0d2c07088f3033a053c19a40e18dfa0c2c1b292390f56208c334820716c902ee18582b116d20aac44d95c313c1007e24e80991b1203845688d0301120aac44d82b11b0a1bdc5b5821f0176007c5f292390f661eac3d480e51a460b044f08581038a081c6bd40e58f3a507c62a40bb9a060aac44d82b11b0a08c405d812913c2570c69140e181323624070834b18a9038624e8b6b01ce02646c486f7043e340c04492390f561e740708add1b5635ec33480e5261a4b1436986d52a8a348c9b0819704b221d470080c5113503966bd8d890dee087c91c87ab06ca2f9453a8191099603a44e981710e3d03863ce878101ce3624044800b055a1c3c9cc80bd2b6e173c44d8be513c23244993941f034e096469181a9134a0cda05ec00b1efd026604c849d26fe33c204cc099017a12740738d0300361c240448025278e36ac0fc80e1088a03942c9859b18cd0396681801b0112104420383f518ce18940508a0681c30c0436d8342817b039c56e9425061602a65b4843716c10266073800b00360ed2044c97500e2221c04c8089015250943a740a9887e10d461a8d4d00162172044cdef12ea02a404c80892796351a044c9750c2625d4038801b01122c043034089813a25d411480990dee01c4443801b181a0304044800703320cec9a840a9893a1d3a04cc099190603841568d4081330a4c07080a9013225d4114814300ce01c400d8c33017a2c040f7837a815303846a0897500e202a438380e50e9e002c94586ba81cb12744ba40a992ea02a424e8d3e815303846a0800b12ea01c40548d3d0d7656dc3e840a997a237bc4ba8071110e350c3788a0b0eb602a498e409992ea01c444380c51a86039424e86fb01d62ec4309897500e2221c112809d013103ae0708d4104c63032070c97501c203944ba8071087e221a070cc3f17a225d4038888701c237bc21b88fb087e34e469e8dab1a7d03864ba8071110e509421f874e815304e40518426805b14cc00086af047a570415340018002002e016800b08063284158808b26d64e6415685cb0b9a03fa005c02d0b22165c158801b0016172c2e6817f01c21c7405440e18562006c0708428815306d415880eb0811002e2cb800b01521c3c0ad802d0562006c2e5871c82b702a40da8409005a4d8c15880eb8f4e150a054c5cb001600b4054870b0a0e0f9c5af40a9836a10241f2800b005a16442cc85970562006c0d6822701d60fcc054951702b654b416940eb805a00743ad82b10afe144c12680eb03d210ac7fa41ad8b3200b400e840907ca0ac42bf81ad0a2609340759001016e3eaa075c75b01d617dc0518600835b1664016801d05620fcc15284ff03ca094c220939f060e536c56680a31bd5002e01681b5003a16442cc85970562006c36986db0dc619046af88d3055a002c11581ad0fa20a9427f8441273e0c1c1698deb029221b44c841ad805a00743ad82b10afe144c1e982f30e9e194496f83891a79002e2cc802d036a00743ad8597056216fc9b1800b269212740fb8051142a0d841ae833907020bcc6f582d70a7613a443f417f8562006c9cc86130455046e29e853f225103fe00085910b2e06d401682b10036010405a87270892386c5af822b0306174207cc0c5018e3222016c3e1005901464ba81d708622942017c0ff04a500b62cc802f1e96542c2a485091c22017415887ed18b6014419f8493091a3dac6c58a5d0b9a07a4a7e866703c217e42a1802d05be0cec0ec4051805e0ac402883e100ba1fb40da8c292a150146017859907c2172c2e6950b09221762017c2b100ba1fb41f085af0b32006c2df857f0b9a0ab4966813b0db606d40bf83cd0f2a0b8c285853b0f4e100c97c8685023611c40d08007005e17643c8886701f225d45288373118a2b5427b829f018a232443d80510e6251cc94d40f981f226dca398f9f114e4312017c6db056216fc24d8621005e384c0ef8c3108f60adc53c89b7035a51cc7cf42b7a876285c21d8930805f188424d84210eae00bc14f89fc8343362c0d085888237117408d84da82ff05fc158801b056e1f8c478804108110ade2e68bab08fe16bc158805d0fda006c44e847083c3006c0a2869f0bb505fe15883e10926362a09dc3e1056e120c2ce40ff90320792028c4210562006c7c68fa320063f94719875d0f1203fc672870f0ada165c246835d0f3212ec18883251ffe01447ed40ff8b7e192c61d86970c1e03fc29d815a81ff14944e640f9877204ec71b4093891a35d2000c3e10592142c03b81e1073a0ab42e583d10b22165c158801b00d205fc1df8b5f0c82024c07c93990016))))) (q (q (q (ReplayFast.packedGroup 6 0x3a4017812901ca000415885dd00fe000c670818905be0ba411f84690b12007415080c300bd01fe00089a9005e02ec3c380b8805f03b403f80b302520ac400080e9031a03944d98171005e16bc750819b2aed0636074800118fd01fe15880ed00fe03a40208015055a0ac4965818d01da1004249879481db03a40008c7f056203b40adc08b26d503b6020812901d20004158815b002a4b2c156818d0b5e03b40cbcdcf0005063611482b100362c0427040ed808203b411482b10036000458084070422107c1bd415b825203940ad817180020ac46708e0505a5056e0cd80e88253155409480410562056c96580e9013a039400d800102e2162404580c1055a001c1398e1b05ea4a2c61b8cc10dde06145d88a2d0c750616061817f84ca03b20b8c5ab0a221404284812900820ac407480670036060c0c5808b017e0ab41bd83f511f2124cade415b81d204a41588727000222140f541298252056c07482b1055a05b40be415b82b604a20b4cc0102cf00046e7415b81d200040b3815b1d2a1034284841f0b1225bc1c34167980603a20adc49301d104a6000897c81d30ac4094872708d603a2094c2b102b60e5c09480e5000212ac074845f270626a49bb416188d2103a0adc2b10252056c0728cea82b7056c15880e51ed6362c094816105d20004255846107ba26a4167416180020ac40b084ab14f251dc4c282d10a2253f20b0c2b102c1056e09482b101ca0b7c0ad81618006332421d95a882b70ac41568f6b01ca000453c81eb1ac22612094c2b10036046600081f080230004008898082170cec12b89e70b7a2a944f5945881ff0f645de40f580a60f644c04011800216fc029860b00220412072c49901ca00041588f7f19024e64074804111be033c5fd858914b903a6000841081cb0e7424e93990e1e000415893831ed6057405e80cf1352173c5ae85ab0562006c00083a3081a0eec9a440df82320ba2068c0010562180c40340c389260b8a05dc70b288102be36a888d28820e7c0014099802e0262044c219055d008e00b800306fe005c044889b13c203842d180e501be27ec01180bb0186007c1758b5317a20854689825b031e02bc15a883b0f421e8c3fd878505322df42b59477285234ea057c25b24fe059c69d815901a234e407480c5157202bc3e483cd0a920bfa074c36b053503461b580d114721e143aa40bb81be27ec05d801701120b0412e83532ade09c49da40df81c2005c4f080e50df2226c2d1836b0176022434385c90b02007c68994f90582551469d8bd10eb618bc06f8d3d0cd2132c97f882881bf06a44ac8937098502ee00b80890db602ec3c880de81cb007c6a140e18006563a06fc89b06d6278433380030112037c06180e1099a0c2c2d186f91a26096c2e489fb0cee34f49b0879f105218bca3b8d3a81c3350c6c28c8d03ce348a06fcb5316d2079c5a740c3978a008c4bb40bb802e000c1bf4017811203a406f81730526002406180bb000e33ec07287d304ea005a05dc2ab05263dac05d80e081bf05cc155805b00860c0c2f480df0dc60aa413a8681030a3daa074c08902e60aaca3b82930186000c28485b504da03a4003805b00863a5432e89e105fa17a42f182d705b631c42a0820b11ea195456e40e9811209b40b982930012030c00380e919f5005e04482930186005c074817305564d140218a651d1903a604480e5052602ec0618017055651dc074801f16a503a600184cd01121f4c074810b0b763084638827525a6142467140e9800603d421b8cf081cb022414980bb0186005c15580e527060e5c746816700b21b8c16082a90a8216e2054c0a914a9039614980bb0186022400b82ab072e039416080e902520c0c10081f901fd04a637182a9040607ec07fc69b278e0d72074c5411c15039617f82fd05ca1b8c10082090c52189c34d82a912d62fba05dc0c30012026404482ab1ed6005e0b9816126b608bc37180bb002e156c2f140bb82e6001a04ccd03093a32f2004c003017600246818071003e139c0d98ab8801302242738003055603a400480e506a21f4a004c4e701120aac119947701fe0b043e982050a1e0bfc00486e300060264444844081ff139c001809925b61102074c4e701c302240b085e900060aac20c8c711acd02ee00f8c828007022405d80028017007c61f40039a06038400582b10112007c55c8b531a7608740ac80e919f610d469c82ad0b5e226cadb89a91a1227846a280ff17a24e34aa28d3d0fce344c4bb800281ff0ac455c89c5139216fc10b87911a2503a60708d3b16a605641588ab9043a340c0058089055a4e64adb889b17a20dac06289e101d21d540b4887a81d34e645e8818d0322063c69e8d1305820ce449b87f081c351dc044401f811202640b08071003e038454e85e9003e026407080e881d74c7c31f40e980e2039696d8d6681c3026404480bb801631fa04cc01f0112340c05d80e90616026407283c0813303a40448d03017653e41858b630c5e0b040b380991136007c51a82b116d22cbc4f080d901c2371c5b683f5140103a60448d0301760b040b3801f29f2026467d80e9056236144d389e101b2371c49b83f304ba35ec6c48581126503a625e80e5801626a43c840bb8132226c00f8cfb1a06022405d830b1a46039425e939f001616bcadb89e127ca1d146bd40e58562) (ReplayFast.packedGroup 6 0x32603a80cd000a0ac406e80c90325037606a83d9130601844db40c9887201d4066807101be0322066c07105620c3c05a40c380ea01c44824005819a01d40388905019a030c002807105620c3a066c48d01e611a4031937f046203dc022807108d60af40a595e116e60b92002c0f701e60aac15880cd000a064a066c0dd0186033411882ab01be0f5c2e281b512fa0e1c8dc86c9126e121436740df8aa6311c03882b1084a06fc3d78743043e154c1d5934f185e51dc63240dd81860aac15880e7218a3fb406a8193085e00dc23481b523a6474429383b31706470449b914c819b01d403884ab05620334a3b80d5032610e4064cc2b18862c7c0648c6e81ab3fb40ba8061177903361588469036a11ac22f832d0b8a064c15580d4818711ac07b807100ea02d406180cd05560016234800501ab38f420640cd80e201d458c8c3f18aa28cc626947713863092061c06301f60cec0228075020e1d6cad9823a816b008c681409f81ee056a044c0b323b651cc867405f883205a4600806d00ce00440728001056226a468481e50b1a017c0018d370a6d017e00082b1002a1c8cadb82ad00da019c00d805f026a027c1ae839b105e0b1c0448338813f0ac400a872300be16fc16f82c704ae02cc5e6405f802a16fc1b084b313ce2f3200ac01500ee00fc0b4803580be005403b8035013e004438a409f807e005403b8418807f00541588077002203940f28035002a01dc2d780010262065a01ac015056201b4033803f003600d201fc0e5002a01dc0008011056207942d7928b0dde01b400d809d1d42211430380c1030a29fc5168c3e807b0ac400880e503c9005601f80e900be00044d483e107c60f442df8015082616bc70293ef085205b406e806f11a22cc472089850bfe03540ea800f007a033445c87b91786448200ac05f01ca0ac405a80c3002a296cad48cc9086a2cda00ac09f0d0e00fc074805f07c6000407782ad01be3904086801519a103be01f80e907c60ac400d800100d201bc15688d91c8213840e980ee813f017c07282b10aaa027a00ac001272a56dc158801b06b6074c00a838f055a53fc49b86e4813f027c66d40ef94422612061c0e500be32bc158805f195a10d454a40b5893e03a204fcccb086a2a8a01fc0e9093e03a402f80e5007d017e1318001135256dc08180e907a2039415882970186017c00d83e307c22d74247932b27e6027405a83a111a20dcc03f8e490bf2118430a809f1c42146c2e78a8511f21bbc6978567145a30f406380ee820701dc08f80e50186040c0c182b103ca050c00d80010406016406e806d000e2144adb95cf271a049c0988c4f18a230fc4e08c56826316bc0bf8612824f03f407280c302060004adb82b103ca038c0a1800f082605bc0d585bf05c6107c5d5847f02660b1c42d857d0a3a091c86390bf11c2427208fc1830c0d040e06182b101ca017c00181e50b5e006c000811f0876040c3c5411f81860ac4072805f03ca16bc00d80011a6a040e0b9841927e634a206fc01100020ab42ca80b51c81030e0088077018503560008ca6819b261c97a40c38022017c07282b1003600041f183e113522d7499593f3016a0e8430b88d100fe1854304851b018623e40b540c38002004499583e3029e0f440d582b10036003c4c28015071e03f41ca8739217501fe0a782e905ca0d44362405f893e0ac400d80e900ce01b406a803591b24ce2015c00105dd004606180e9031a06240b7802f00be00440c5802b20663eb401a80011302033402981830562006c15684b101120c4495c9100805704a40c680e500560ac46704053a16a3f7c144919880230044017800100fe157c000802f01d2062406f807f00a60a0c09486550002004406f83150b7e49f40f987bf0f76210438b85ef0c0901fe07481890186004409480e505620ab40c6807e81bf00bc06f80ed80020ab45ec40df818600440178129000216fc6aa81050a7e157c32a94970aae00ac41888410bc2117c63c40c3894603a2008c0e900ce00440a3805f0562006c07482ad002202262f88183031609fc2588321023d00460748189005e04a400084690842014c044802f02d20042044c3d9000500ae02f802f01d20ac400d80010056022416c82dd0506060c0c5806d055a05f436484611c1d0226015818d005e000404480df050502260a480e88057063402f802f01d205bc000812101860a24044898101be0b648cc810308d200aa06fc2ad01bd022600080c3051209ec01d8121031a04a42df8525011211dc32a8675041a14fc89981ff221d02260948e330ebe1c5c3b1879b0eca1cf43ae8789248a149400080c30512017c19d80e902de16fc16c80ed0a7e155c32b808908d251cc8c440ed80020a240b78ec72221030e0c6802f025203a40b7800101863ef408280ed08d23ee409884611f7503b60908fc103fe19541068fba818700040178891025200ec0c6805f067603a42df80ed0a7e19d406182d92042033410940c382420b9423480c281db000401788910fb61d9439e803b031a017c074816f13020334a4c8fde819b08fc190826f0b11030e3ed875f0e2e1d8c3cd87650e7a1d743c4924502de16fc29f85570cae02247ed813108c23f72044c03b0206049c17682511c120ae418680cd03861eac04440b98caa157a03fc0df19c1017e074800118fe)) (q (ReplayFast.packedGroup 6 0x1a1c1ad939900d6000c19d843524c632dc9999588815701ac19d8c9706b601ac64b8d8905622b4403a800301861ecc40d9399273e360499982611af500ae0178035000256dc4d483611a1216b4015402f815600bc06040c3916e0dd41118ad0818302ac04e806b00ea000c1588a7f18aa302c37e80c5145902ae01a80010156177460940ab80022f6201ac01100ea02ac37b806b00060ac453f8c55044611e43d787b30e86206c01a8b19269e313406083b90362123462840c180ea0ac453f86f700d6000c00084790f66206cadb939914fe31442f38261271a313a01ac06b006a01d41588a7f01561bdc035800308f21ecc40d83b9093a187c62840ab815602c60008d090b7e27dc46640ab81564e6400082ad1efe01ac03a800305622b4c62b8d8917ce028c07c86fd145902ae03a8001056202ac0588ad318ae360c5f380a304a612d4adb85af0e8a35f2058c707000256dc67a40ab84c6004462b4075987e01ac001812880e7431405b91b080e3089410e8d3f093a2d4a035c5bf13ee0462031cd4100c635fc03992a30f5e1d0c035800500e2108c6c28acf0e0627dc03a8b6909562f2ca3b8cf880eb057c3098607013a0304516407380d600140388423003e3502035c0631afe01ac6bc8d87098e3504629834b25bd01c60028acf00c635fc6a0870300d635e45f195a1032226640c94063893636140318be31a82127407081b90f5e1d0c5b48219091a4d3c6b9406b80d601d40398d871b4a01c2039c07300ea01ac2468d730cee009424e84a9100a08ec055407380d612346b9833b00e6361c012849d093602ae5b481591a823614070957d173a0dc410785f90f5e0484aaa847080e70cec0358071893a01c4035848d1ae6126c039407580c601aa039cd850de22da410e8d4101c2067cae94063a722361c24e8b6900c63502035c9f700e2039c0358d6680e30014567406b81ce552c1f98cc105ee0fa4a7686770a2e114c075406398a6087c5d487af0e8612346b9849b099a4d3a030c70d13ad004e42984fb0cb1001607b800500c601ac030807500e6036407d82ab00e20be40bb8c0907ee24dc00988ad168202ac0588491068902c6087811505ca38fc2ee93fb13f902ae002807500c201c417c8c0900262d0415895c1012d004e030807300e205dc1fa800500ea0be460480f7056202ac1ff882d0626004c32240ab80c201d4002807105f2302407b86632882104204bc4911d2901c6030807301ee001415886e30daa23ac2d985b7288210443708533057d018624d80058156001403080c300ea1fdc04b4061819203dc05582b101864dfcae08231055605ec03a8f4b0a0614540308071016a018c035800509de102432286ef0da215bc1fe848d01e6169408b8155098211c409080cd139626dc06a8951115202c4aeb864d01a62d4c5b68d0b16ca0d943ef837681a7083c0bc8d45190634f43a0866906d6208a066cb19041e30fa064c0f7000a1042055c0c901b2030c03a8071056202d407b82ab26fe03349e180ab0a2a25f449f40cd80ea018c06c80c307ee12346e340ab80e201d406c80c3046203dc15580c9016a104c273800501ce20549e1810f084236ac9bf84430fd21f8439687bb019a30fc26a8c57291622c4627914d213a02ac1f28732819b035460e89b6819303dc06480c3000a01c403582ab01a603340ca8075012e017406c82b126fe037406f806114bd037e04b805d053e0e6c2d2933702c903766e383cd126e570407a40cd80ea0014066809681a70324002809700ea01c41b980cd98460702064c00501ee03741588193000a03dc07382ab01be43147f691b10a622e0c3a388ef126e4702061c073018603ec07b807500e20324255947701a6033407780050556018c035862b06aa216c4be86a71c4a4bec18b93db102903be03a8071163224fc61f8c251386230c19d81dc81a703dc07d80f300c601ac03a8071019212ac06180050562025c06e848308fe358c0c984110ac210e4204847112960fdc4b384e2819b001406180c901ee01d403884ab28ee0aac031806b019a03bc06a841300ea0ac407380d31afe3604221854f1c821f8403087bb1bd62de44db40ef81e601d403884ab0bfa03dc07d82b111c62d4c58183491c8201842cd859313be1024416851b0dea0fdc22a8a6c81a701d412f80711692034c5e88be517760df49858bca81a701d412f80ef01a637aa077c0751a86339c5e587430812205c1f988251a79034e20b81b70ea5033603a825f01ee03240028071163230fc62883b90ea6105c0db84d4819301c403a89050199030e03980d9000a01d403882b10186007417c816d2b2a1b8c07d80f7016a12aca3b80ef12fa14541fb86d6818701d403882b101ee030c06680c901de034c6c28b691a8233e46c381570696207a069c0f701aa01d41b4825f00e212ac1588711055603ec03980d90b86034c5b38d3f13e6322c6c08d8319ee06fc31895c30f56208c69086670cd2232c6bb8489083a4dc2069c0f701aa170c03a836904be03dc0388d630b4a034c083810d0206270c6a1410d80c601ac03a8ce7133633f420b88c308ae17ea083c06300d601d403882b111c62d4c4618457178e105a081c63100c601ac03a8bcb13861d044e38d451046232c22b87e681df097c58c8c3f18aa314462b8c250442105c18486931385) (q (ReplayFast.packedGroup 6 0x1c03480ab0002128424f81508157001c03480ab00025704281853302d211840bf40ab815604ac07581408157189c33b800116120762034c00707c2044c19d800700de01a40558cd308b20752055c0012b82140c003806f00d205c40ba821302560e74055840907f606cc60340ab800e01dc00095c10a0601bc034817102ea22b41ce868301ae1b7436886670db60a7410983d10afe027420180a1097e1a340d1819d088e165415a847d11fe0c0c0aa8055037e066c0c8814704a6086c0c38125024606bc50e823704921d740e8831d0f421e943fd80ab2836032c6c641d18ede043a0d7c57f016e0a44517877d0ef206bc3fd879d283650846954113800e1abc35681d106a6183433b859500de01a40b9811303a907460a0812a81ab194406a8216833b0b940a2418783fa41bc05b9032828b030c095811d80020f8410940c38186061c08e81ed093a0674097c001031a0514246812e833b08b424e81b50676007402e858b13e1061e00380c3093a126c000818d091a061a0c6c131087a32c20c3c145025e067421e8bb2828b2cf421e8118825f01941b88a5b0f5e2184480843d07e2049a061c12b0002047424e849b1a06018c240812f198632ac03288131b5612341b287af0f5632ec65c8861018504f621f80f8825700040cb849904c903ae00086a90d5a1c140ec40978bd61a8c1044059830e074409940358002140a00dc1330cd9001e00d80070002570409a80970069006e00d8159039a06d4255947701d6047409582e9028a0b84231805900ba4ddc36986e308fa10a42f695db045104ae08e801b01d612aca3b81cd000e0004299846d0c2a0d7c16f82d52b8219ec00380010036056408e95c11d4a063208ec00103a503ae08e801b095651dc0da80eb121a472c4c883d9235d03ae19d811d25be006c2559477036a0004075820b0872264208ec001003612ac08e847f006a04d208ec11d000e06d4000847103d61ec4131411d800e000400d820d036a08e200dc18b0306001c00095c1003600d474a8f4b0906125c6108711065d00d600093ef039d006e0008134800f164c2cd81b50002001c0e681f10036078409584ab006a118c23f845514060074113403588e24ddc0f5401b8b36164c00381f102b206d4000889506263a94204841d0426073a003c1b50002019c036818b000e225401a8409026a006c61081ce80371abc2c9800100364bbc4218734800f0004003825f06fd001e0c481b50812078c003813d023a11c209ec0012b56074a073c147061606fa06fc13d105d033606680e7060a037a04ac09503dd036621d80d884e702cc86541fd83fa003a138c08b03c61032075c6b701d507a68e591d3001e471c26e90c4807f128400085af077a01bc1f081e9007e070c0d8841081ab088c06a406b8c3a0072002c00500d500be00286ec8037006c0174049800a0122137c005102109b6002853684cb0014a2441a1800a0682016c01b005901460028050815300140544263800a0c62130c0050979097e002863684bb006c13f425b800a1fb2129c0050915001e00d800684a3006c1c7424d800a4e0a123c005069908ee00284228473006c3224233800a13620b5c00502d508c6002876c845f0014243422b80360dba114c0050e51089e0028d96844b00142754221800a160a10cc0050efd085e00288ba842b00142164213800a1cda107c0050e4d0836002839684170014672405b800a016a045c0050115082600d87f28213006c084420780361bfa102c0050fc907fe00d836c83e7001411c41f1803608aa050c005014107be00287cc83d7001423241e9800a0f220f3c0052689079600d83c2828b001400d814483c700143d3415d800a05720f0c01b11d1077e0028b9483bb001436f41d9800a2e220ebc0051575075600d885682a300140a841d3800a2a720e6c0051b150716002844c8387006c69441c1800a35ba0dfc0050b8106e60028afc8367006c4b341b1800a1c8a0d6c005114904e600281388353001466e41a7803632620cfc01b0c7d06760028a62819f0014067419b800a28da0cbc0051649065600d89428323001447e418d8036190a0c2c01b0dd1044e00d811282ff006c426417d800a07920bdc00511bd05e600288b482ef00141c54055800a01520bac01b0cb505c600d845682d3006c2624165800a4b6a0afc0052b51056e00292ca82b300147b54157800a2b6a0a5c005154105260028adc828f00149f84141803621da09ac005056504ce00282328263001454a412f800a2a5a093c005153504660028a4e80f3001403c4031803600c208bc0051511043e0028ab2821b001456c4107800a2b5a081c00515e103ee0028ab881f3001456940f7800a29fa079c00515c503be0028aee81d7001456040e7800a2aa2070c00515a1037e0028a5881bb001457c40d9800a29c206ac00514dd034e0028af4819b001455f40c9800a2ba2062c00515cd006e002801a818719a431788bd2bd103066518575131102fe0f190c881631a2441140ab86ce04ba03ac1cd06b219e41b0406b954e10dc6794035800a022c05f402f8dce0f2c3f9402b80c6000e1568035005e00ac1588a97273212b403a9399015600044d482b100d6000c19d80c30f5e21843cb87fb0b7e03040588d1f0826124c9ad8cb919fa4ff40a0852105f503069cc8cbd00ea) (ReplayFast.packedGroup 6 0x224390852b000200c47f6804d1f2a1f6c3ae87610f1220e42c28687002a21a41b0835d05b20c440298c5905da3ef2026c00307ca00046c740378ac60a1c77840038b7e000c0448037050e013428c8695241d013666c8003011200dc14385bf1de214642b2869522f100de00180890002484c66c917d04f200dc842942d0eca1cac02686cb20390136a1687611072100472e805e806f000401b901d011e00540a54037800233648be827900fa090c0dd92228007000401b921319b245f4026840124460354018901d00fa38bc8428003170611bc0fa40038002474407280bb00c20e74001406187a210ec02d83031a6901360008037009751cc8fc40378b7e012c66c804d006e034401880610516159441f8a290ece398c801406199b2018201bc04d19b216fc200803100c615948bc8fd3006e1d64237917e80c716fc778404d99b216fc02684010062018c2b28ef080c700c48bc90451fa606dc00a83b8809b33642df804d04fa51cc8b2404d8a560184145883f0ece398c02640619cba4592025c52b2382012c144827d201e45c4156944d0d9a0c441909079231e1f6c3ae878918b20bb4898404b8096483a023c555008e05ec03f404b809639748fa404b80c241e4000804b01ae10342aa815b00fd018629585bf00761f6c77886470eca15748b8872b08ea403c0db80ad00f653f202fc00123f2185c2df94d92512459466c91f4809b1cec837403988be4872018c001130100a6003849b00510016031802f060a0012014c00100c606d406180230902272c4db8149005e07041b2834b16ae51cc03987ab2186170c32680b0802706d40038001003a187409a400f807226fa006c00d001e004c85d803102b200a402e81e70b163f944c189b7050a001c2a0919f019601840e380c3025e03141174029802600c40ac91172362007401585c52366001c014820f041a467c752822d278e26740ed4029803a00a2018c0132362019c0368031005617148d9849d000d00c60098129003a127413b8183000e260c653809f03fe020c203400f801a004c007800301d2041c00e400f801a004c0f9800d2362003c0c98553087a126c08b400f801a46c400990bb06c6017c026805d2356003c3ae87c510c6104c018400f876e1cec7f2820f001d017e00691b10026127488b90bb06c6162c7f283a9076e1d743e28b19006203dc209821d10062b842468c4c80ab154c21e81168063064c1128c4b086e03da009c113002500a68d58057000242ec1b191b11fca00dc0149143136e2e0c0408193086e3a2a014d1ab10921d743e292450bbe50c46ee91ac802746c48d985c507a242ec1b1824b1fca004c6538101001e00ec4599116802717141e88013001e1cec3b0875f10721c5c92f858680270f441258fe50202450c2b2883701b646aa006c123001a004c01490c508023fb48e5854708d6003a014c0130b8a0f8c0f18469008a00ac1eb8401021201740ae80db08be02fc02a803102de003c07e87771dae017c01481b7218504261c18fe7236a0a243b840bf893a0572009c3e308d2474c2e2801307ae10048dd8ff1239e057406d805f0c26003c0db849d0051004e1f1802a801b0f8c234801323a6171400691bb07ae00aa006c469219211ac00791c307c604247f891cf0d8202cc045803b23a601140da805d02ba117c02f818b0306048413b80bf24c20774190800c8213158c08e91d28027117c235800f07c611a4092810902ba07a42e2806307060f5c00991b48213124c24e8183024a11ac1f18045036a042413883a3112604dc6e38031033e080c16581d2824b0f8c0da8015081a09c47524123836a11a4235845f0659048628f94ba823b171451441138932001a087c35d011102f605e8cb1026210fc657818d093232aa05ec10f026212646558431017a32b2087ccaf035a32ac0988435087e32b401f8cb0821b18640038846819f10440d880cf04a104260038220820f01dc02f40f386160602077c18304b901c6111807081d7009400340df80020d7a06dc05d04b503660008f7e81af0004adb40d5800226a2065c0010479032600095c0818f129400340c5a722001a055c001047101fe366894680d30004721405582860792014c1c50872036200dc00106be14d406b40078036123c00340278002084a00dc01b00aa051200dc001026a001c24f805500021c44003801b0a06570429986e70dd619240b980290b29006e00080552b82140c388801b004e16540b986490dd614d4649807f06b9009e00d800100aa140c034802708ba07641ae814f0c69006e0558027034a19f406d82690d321b74aef8077003502ae000805503b216541a880de80ab015408e800680ab015400084a1039d01562c9859b025601540558001018a05440e740c58c4e04aa055c61b03c10156095800106760d5c08480c500aa064c0eb8069000202ac91c87b310361d3406380d50196370c06440d580020642065cbf1086a3652063c00117f2366407780a3018e4d42062c17701a9015600081d7067604ac1ab810900aa0d4c03483650e024cb43d987ab0e9a1e7406580eb0b4210dc0878103018a03cc33888d481d704ac1ab835306762fb4693810d1b26063c05192a1037a0ad409095aa81974cb43d9881b00d200042198191028e10fc08384c92b050156000805481571bf43818db880d3)))) (q (q (ReplayFast.packedGroup 6 0x1940038019022606d401f80c301be09a4299801d01b62c1a032c113036a00fc03282a10ae21a040f7827480cb00fc6108113000e00640648f4b003900d6065803f006a001c00c81130186017c1a8801b00c1017e0038019045a044c06181992bba017c280853305d2083c9fc801280bf001c00c80df074900d601f8113000e0064064803500be05a4930804680bf044c02f80619842011a02fc0070032017c08980c30546026c170804301b604440e1804680bf044c0038019005a00dc00982a310d2036c05280468027044c00380191842004a016c0070032044c061802d040601a202bc2df003d00ee172801e806f003c04f402785d2007a012c64d10e5007e05e801f0076015c013807d004a006401b834b0105015e24e80248077126c0124029801e241200fc01f00ca127c00f80650936018200fc01f004a009c093849d023251fc05e4027891a00960078060803f007c030848f017a10fc00f8ccd00c2017c01f93ef074e03cc250803a803f10f40128499003d009624c95d4803f36ac65d80bd087a006404980c3003e2eb450288650e65007e0f6849900ca12743808365087a006459a80af003e024c5a58dab0f5e1eac65d88610cd2009c2e188230c5e0092013c0652bd200962468cb880331c240138025278e07e40fd802900ae1044037848d0932009402b8411080e023c01493c703ee1c2423086a524ce006428b83c707ea069a00cc7090052009402b8407278e07dc23092670c22188c00c9391004e081ca89888e80df01d435840578052009c38486a7025600fc9f785bb027500a69e381f7004e1c24014812b00ae19e496b929d0d66025c0b64057809a04aa014c0250e12101c20882950d6a4ecc047804d0aed009e24c93c7005200fc0fd81f7284a03ac01387092722015c2dd809f02b2150a02bc03f0c4e03ac04f81590a860aa40268a2b160d00a6012840708221c249c880a10362015c313802880af1c249698353018100a663592e10d620b940398672804f1c243de84ef03f600a4013835325a6100c18f83f9016208aa014c02508221c2401383530c1a15043068dab0f7a0fe42cd870909de07ec0fb87bd01620612013c6771609005600a80a30071003e1f1800f02261042007c027011e0f84007806f1d4a01dc25c803f27de003424f8028801f0f841f183d1001e020c0898617010a436487290970a8a015c05f808d0b2a3a9407e81ab0142021c81940bfa1b2185c7d6840b13022de40668936810b044c00783e107c60f4430b808521aa033c848882b248a02fca1840858a461d2c410400f801e009e0899394801f009c1f083d1010a0034437908d12a242f4063840300ae003c01f8399019b0a4ca6f4085804e171403b83e107c60f4404280c70226439c0669098810b044c068402780ee0f841f183d121b2439486280271f5a031c5bc87b9010a425a063c1132291009e1f090e507c643641e88027212e023475281ab018e100c30b90ff21f616041c987b90f7e1f1440688030866134a063d09721ca153487788dd03920a4c510408d811e02345e94027a18a01dc1f080d321fe100c06380270a9a0902069d0c507c243941f190d900ee0f442949097019b0e4c3dc808587a21f1492280570a8a200c12a8413086610dc1758085094a0332068cbc121b5033e08d85588197126c00340c5a7de00fa031c0c5073a018c24e820c818b10041ce846900c611ac17480af1bae091c09b849507bd018e1ce84010092498401f4029810a018c34788d08027004c01440c1a76a4ecc06040bb8126160401540638176018a01dcb3b023210fc01d40bf852600fa049c09316da02fc24e8d828127024c0b780bf1b06126c4fd409381f2087405f8d830056351438089f5012502fe09e802a800b10f421c81028003000400240bb8002039a017c001005d02c6000826e815f000413240a9800202a2056c00104c102160008230810700040c94081800218e203fc0010d5501f6000890080f7000410a407380020812036c00103e5019e00081de80c700040eb40618002074a02fc001032d014e00087f8809b00040b2404b8002055a024c001039d011e0008148807f000409a403d80021c4201dc001167900e600080d2806f000466f4031800236e200ac00117fd004663b8bf701b9000e19382108003000c000801507c6033a001c03d01b216bc0b380030b7e00ac1ec80d500220032001c00300620f4401f80d501ae431400a80e500ee127c0b582ff006e0b14160803b114602bc01c403b8216043a01cc001114633bc446403782be332421a8d5a8063000c01e80d90b5e059c06a90c5002316fc01580e9002209b49ad8d36800700e41ce80e5006e00ec018800307ca03a40838ca102f900ee01b80ec807300dc000800307ca102a01bc001006e005401c8219009500e600a8001006e45f4026855506c20d74023803905b2005400183e50002035c0248406807300dc00090850076000c04285692452093c3ae876524ba1f041f7927d23f2488c2578038808f035c023404d802a1554000803700060224026917d04f2095c18892cf24aa1d747318245285a47e40fa846f2109013600a8162806f005402685550b7e000c2b18ef104fa00dc04480e5002201040b183d1007e01dc0ad914d016e035406b9165017626940b5404d8b7e000c2b18ef1006e) (ReplayFast.packedGroup 5 0xe00a80070a0209d419094930c5211ac01d40018002126c00240018002128c00240018022001400081cd02b2006c0018017064209d4284851105aa51dc31e8e8d1d2a093400e4003807e0a84002810d0022016c0e5805900060d7200bc00509ae00fc0088005002e056400d82a306520084286803a804300440028b8704762ce200dc03f000230840254017846600460028001002e083c0208057004e022c03186630cc20074008803f00ba054c24b858a802f001c2ee800500020054602801701b611ac00e401780ae009c09f850c802b024404a4011868e013a002c0010022005400b820d0036011c002835d06420314728800700f603fc0064005800a000200dc061007d001600c8004802b000400a801100420114106801a8043004403c805d003e0d4403380468023004400bc001002b12740024011807e00442c5805d27de011a008c017003e001c9f5834f01660054a3990d100223e8200bd251003d005600382731fe60a248ee4011802a16040084005800a00c421d80388003005c00c80bb007e0a4c000802d01c649849f78021009a0fdc02e875b02f21992016c001007e0a4c00b8019012602ec0158021069603ec21b8d388043001c8688089224e02cc292857923b9000600b833b004200b40198019000e129c10680a912fa00040f685b1127a0b641b04033805a005c19d8021003202ec00380330c7a129c10680a90002048c208402d802e0cec010870d005900ce386814d094e0562016c03f18424fbc0268c090259008601f8017003202ec015800701c2350c0388081086e1eb46b5877b18420964147809d27de12740ae8410802f005c00f814f015a005c00f8267015a128c0108017015a08ec00f83510176001c1068033005a530442483db0eca44bc3e0815d282644aa016c0070b722602010c017015a08ec00f80bb000e43fc81a84a3000e431c84c803f0526008431084768043169c4158833248a1f04a18852d21ce057486d4017802e00dc234801b800e104200bc0ad11d600dc00b8033021a00fc01b80070176007c174882f10d2260408285e3046a0f6c02290da802f00fc01b88eb115a001c06d81eb0086062402d8463071a008409985050bc60cc4235823f0a72029c207401398420122003c02d000e006408981b5007e005c24e801b041a02ac0094017822600b4003801900ca25dc01a864b007e030c00b81b5193500b6032803f0226001c00c80350c96030c00b800d016e00b402f875b217100b600380190226030c03280350c9600fc00b800d016e15fc19d8351005a00dc7cf80130272096424e828d0371019601f8065000e044c0da806a80cb)) (q (ReplayFast.packedGroup 4 0x46001899f00060224003917d04f243fa004c003000e018c2ee40058002192c0028015001200043258005002a004c0178019002e024c000802b0df2001c1b2834b116e1ebc3d687b510c22154008886b248e1a2441a40178b8600aa004c02f0056000402480190176024c1a58008802b000c61040138006004a008c6c30049002637c83770f5e2184337865e800b0a4c00480988007000c0028011041e062400a4011854200140d0800300ae0cac2c4801516de004200ac0010c96001c1c388f5016a154c02987d300fd00460018027002a00449f7951308c219fa008c469000e101a002c003002a0a84000864b000e4b4c13a85110022015c013800508d216240e682d500520f140b1840e8023001c107840c800b08040fb8003054200043258057047e045418186d301de13bc0144003802a0a84001800500224b4c13a8511023e0004325820d039a00a416a801700761ec40f34017800e0582008c01100050016001800500230d4400f4005a5a6127410680048007007c00a82a10002192c00186d3002225bc13a858906a60c840d0803d05fe13b4246866c8023058c2bd8005800e1032001c01506520a8c09d80030af609ac35c835d00320122001c003002a0ca4151813b02c60a84000864b000e25bc0ca858927de014400683910821) (q (ReplayFast.packedGroup 2 0x36000800300aa020a004c0092189001624e80048013007c0078005093a000c0009473010600340118007887a06a2000c49b0c960004036400580da000e01f80090006083424e80128007000c0008007000a26044be846901710016002800701e9002600280030012000400885530526001c0788b1d0501) (ReplayFast.packedGroup 1 0x212840028001801e000c0418007187e03dc58c821f0002002c40987af0e864d3c626947707563092003c003010600340048001000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34176 : (runProg 6 (evenMask 217) (s34176,get4 s34176 0) p34176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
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
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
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
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [27, 40] [30] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h68 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R Z6997 u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z4588,(R Z7773 u116 116),(R u79 Z747 79)⟩,⟨(R u102 Z1957 102),Z5191,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2987 u26 26),Z6095,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R (R Z7167 u110 110) u116 116),(R u1 Z206 1)⟩,⟨Z1085,(R Z4791 u86 86),Z1085,Z1085⟩,⟨(R u108 Z2219 108),Z5441,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3165 127),(R Z6230 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4134 u26 26),(R (R Z7291 u82 82) u116 116),(R u1 Z411 1)⟩,⟨(R Z1390 u92 92),(R Z4910 u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2526 113),Z5628,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z6523 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4402 u26 26),(R Z7567 u92 92),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5047,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2768,Z5784,Z2768,Z2768⟩,⟨Z3536,(R Z6708 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3765,Z7036,(R u65 Z25 65)⟩,⟨(R u15 Z765 15),Z4692,Z7842,(R u15 Z765 15)⟩,⟨Z2019,(R Z5340 u86 86),Z2019,Z2019⟩,⟨(R u106 Z3007 106),Z6136,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z259,(R Z3994 u26 26),(R Z7192 u82 82),Z259⟩,⟨(R u88 Z1158 88),(R Z4824 u26 26),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5518 u26 26),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3203,(R (R Z6278 u83 83) u110 110),Z3203,Z3203⟩⟩,⟨⟨Z459,Z4176,(R (R (R Z7340 u83 83) u92 92) u116 116),Z459⟩,⟨Z1478,(R Z4949 u86 86),Z1478,Z1478⟩,⟨(R u49 Z2543 49),Z5668,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,(R Z6559 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z656 79),Z4456,(R Z7637 u92 92),(R u79 Z656 79)⟩,⟨(R u106 Z1752 106),(R Z5084 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2814 63),Z5836,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,(R Z6906 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,Z7071,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4724,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R (R Z5365 u86 86) u96 96),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u127 Z3057 127),(R (R Z6170 u82 82) u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,Z4038,(R (R Z7232 u82 82) u92 92),Z300⟩,⟨Z1262,(R Z4856 u96 96),Z1262,Z1262⟩,⟨(R Z2344 u110 110),(R Z5549 u26 26),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3235 63),(R Z6336 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z497,(R Z4276 u86 86),(R Z7423 u92 92),Z497⟩,⟨Z1504,(R Z4978 u26 26),Z1504,Z1504⟩,⟨(R u49 Z2606 49),(R Z5714 u96 96),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3432,Z6599,Z3432,Z3432⟩⟩,⟨⟨Z694,Z4510,(R (R Z7664 u92 92) u116 116),Z694⟩,⟨Z1808,Z5125,Z1808,Z1808⟩,⟨(R u40 Z2862 40),Z5882,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3639,(R Z6931 u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,Z7119,(R u65 Z129 65)⟩,⟨Z1037,(R Z4752 u86 86),Z1037,Z1037⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5404 u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3100 108),(R Z6200 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4080 u96 96),(R Z7259 u82 82),(R u79 Z344 79)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4889,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5586 u26 26),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6456 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4330,Z7445,(R u79 Z544 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5013,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2705 49),(R Z5752 u96 96),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,Z6668,Z3491,Z3491⟩⟩,⟨⟨(R Z723 u110 110),(R Z4543 u96 96),(R Z7701 u110 110),(R Z723 u110 110)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5153,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u49 Z2930 49),Z6052,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3690,Z6970,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3742,Z7007,(R u1 Z7 1)⟩,⟨(R u79 Z751 79),Z4634,(R Z7804 u110 110),(R u79 Z751 79)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z5316 u86 86) u96 96),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6102 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z221 65),Z3903,Z7172,(R u65 Z221 65)⟩,⟨Z1095,(R Z4797 u86 86),Z1095,Z1095⟩,⟨Z2235,Z5465,Z2235,Z2235⟩,⟨Z3183,(R Z6236 u83 83),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z423 1),Z4142,(R Z7296 u83 83),(R u1 Z423 1)⟩,⟨Z1404,Z4917,Z1404,Z1404⟩,⟨(R u113 Z2530 113),Z5643,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z6534,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R Z4410 u26 26),Z7595,(R u108 (R u68 Z606 68) 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5051,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2777 u38 38),Z5788,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3553,(R Z6889 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3774,(R Z7043 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z785 79),Z4702,(R Z7852 u116 116),(R u79 Z785 79)⟩,⟨(R Z2028 u104 104),(R Z5346 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3011 106),Z6147,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4006 u96 96),(R (R Z7198 u82 82) u110 110),(R Z270 u38 38)⟩,⟨(R Z1181 u83 83),Z4834,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u108 Z2288 108),(R Z5531 u26 26),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3214,(R Z6290 u83 83),Z3214,Z3214⟩⟩,⟨⟨(R Z481 u42 42),Z4186,(R Z7353 u83 83),(R Z481 u42 42)⟩,⟨Z1482,(R Z4955 u96 96),Z1482,Z1482⟩,⟨(R u49 Z2547 49),Z5684,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3376,Z6564,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z660 79),Z4466,(R Z7642 u92 92),(R u79 Z660 79)⟩,⟨Z1770,Z5089,Z1770,Z1770⟩,⟨(R u63 Z2826 63),Z5857,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,(R Z6911 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7081,(R u65 Z68 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4732,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2095,(R (R Z5372 u86 86) u96 96),Z2095,Z2095⟩,⟨Z3068,(R Z6176 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z314 15),Z4046,(R (R Z7237 u82 82) u92 92),(R u15 Z314 15)⟩,⟨Z1268,Z4862,Z1268,Z1268⟩,⟨Z2352,(R Z5564 u26 26),Z2352,Z2352⟩,⟨(R u63 Z3241 63),Z6344,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4296 u86 86),(R Z7428 u92 92),(R u106 Z501 106)⟩,⟨Z1514,Z4987,Z1514,Z1514⟩,⟨(R u113 Z2634 113),(R Z5728 u96 96),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R Z6616 u110 110),Z3452,Z3452⟩⟩,⟨⟨Z702,(R Z4515 u96 96),(R Z7676 u92 92),Z702⟩,⟨Z1813,Z5134,Z1813,Z1813⟩,⟨(R Z2881 u24 24),(R Z5938 u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3645,Z6936,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3864,(R Z7125 u116 116),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1063,Z4758,Z1063,Z1063⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5409 u86 86),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3127 63),(R Z6210 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u40 Z357 40),Z4102,(R Z7264 u82 82),(R u40 Z357 40)⟩,⟨(R (R Z1340 u82 82) u92 92),Z4895,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u40 Z2468 40),(R Z5600 u96 96),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3260 127),(R Z6471 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4354,Z7453,(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5018,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z5765,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R (R Z6691 u110 110) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z729 15),(R Z4550 u96 96),Z7710,(R u15 Z729 15)⟩,⟨(R Z1892 u38 38),Z5166,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2946 113),Z6062,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3696,(R Z6976 u92 92),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z7015,(R u1 Z15 1)⟩,⟨(R u79 Z757 79),Z4644,(R Z7814 u110 110),(R u79 Z757 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R Z5329 u26 26) u86 86) u96 96),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u106 Z2997 106),Z6112,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z232 65),Z3959,(R (R Z7178 u82 82) u83 83),(R u65 Z232 65)⟩,⟨(R Z1102 u24 24),Z4811,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5486,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3195,(R Z6250 u83 83),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z440 65),Z4150,(R Z7330 u83 83),(R u65 Z440 65)⟩,⟨Z1447,(R (R Z4938 u26 26) u86 86),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z5650,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3316 u96 96),Z6539,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4418 u26 26),Z7611,(R u15 Z622 15)⟩,⟨Z1712,Z5056,Z1712,Z1712⟩,⟨(R u102 Z2782 102),Z5826,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3560,Z6895,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R (R Z7049 u82 82) u110 110),(R u65 Z34 65)⟩,⟨(R u79 Z793 79),Z4710,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z2037 40),(R Z5351 u86 86),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u63 Z3025 63),(R Z6158 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z275,Z4018,(R (R Z7215 u82 82) u92 92),Z275⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4844,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2301,(R (R Z5539 u26 26) u96 96),Z2301,Z2301⟩,⟨(R Z3224 u110 110),(R Z6302 u92 92),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4259 u26 26) u86 86),(R (R Z7374 u83 83) u116 116),(R (R Z485 u26 26) u42 42)⟩,⟨Z1494,(R Z4966 u26 26),Z1494,Z1494⟩,⟨(R u49 Z2551 49),Z5703,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3393,Z6571,Z3393,Z3393⟩⟩,⟨⟨Z682,Z4474,(R (R Z7649 u92 92) u116 116),Z682⟩,⟨Z1786,(R Z5110 u26 26),Z1786,Z1786⟩,⟨(R u127 Z2841 127),Z5865,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3617,(R Z6916 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3843,(R Z7109 u92 92),(R u1 Z101 1)⟩,⟨(R Z939 u20 20),Z4738,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2108 u42 42),(R Z5378 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3080,(R (R Z6188 u82 82) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z320 15),(R Z4058 u86 86),(R Z7246 u82 82),(R u15 Z320 15)⟩,⟨Z1285,Z4866,Z1285,Z1285⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5577 u26 26),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3248 127),(R Z6436 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4306 u86 86),(R Z7433 u92 92),(R u106 Z505 106)⟩,⟨Z1532,Z4998,Z1532,Z1532⟩,⟨Z2659,(R Z5739 u96 96),Z2659,Z2659⟩,⟨Z3460,Z6623,Z3460,Z3460⟩⟩,⟨⟨Z709,(R Z4530 u96 96),(R (R Z7685 u92 92) u116 116),Z709⟩,⟨Z1818,(R Z5138 u96 96),Z1818,Z1818⟩,⟨Z2912,Z6030,Z2912,Z2912⟩,⟨Z3654,(R Z6942 u110 110),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z3874,Z7136,(R u84 (R u68 Z184 68) 84)⟩,⟨(R Z1071 u86 86),Z4765,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5414 u86 86),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3140 63),(R (R Z6219 u82 82) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4114,(R Z7271 u82 82),(R u88 Z382 88)⟩,⟨Z1349,Z4899,Z1349,Z1349⟩,⟨(R u49 Z2509 49),(R Z5607 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R (R Z6484 u92 92) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z568,Z4366,(R Z7465 u116 116),Z568⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5032,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2733 113),Z5775,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3517,(R Z6698 u110 110),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z737 15),Z4570,Z7732,(R u15 Z737 15)⟩,⟨Z1897,Z5178,Z1897,Z1897⟩,⟨(R u113 Z2955 113),Z6078,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3703,(R Z6981 u92 92),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R (R Z7031 u110 110) u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),Z4676,(R (R Z7837 u110 110) u116 116),(R u15 Z761 15)⟩,⟨(R u40 Z1983 40),(R (R Z5336 u26 26) u86 86),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u106 Z3003 106),Z6128,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z239 65),Z3980,(R (R Z7186 u82 82) u83 83),(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),(R Z4818 u26 26),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5509 u26 26),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3199,(R Z6260 u83 83),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z449 65),Z4169,(R (R Z7334 u83 83) u92 92),(R u65 Z449 65)⟩,⟨Z1468,(R Z4942 u86 86),Z1468,Z1468⟩,⟨(R u113 Z2538 113),(R Z5659 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R Z6554 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z645 79),(R Z4428 u96 96),(R Z7630 u116 116),(R u79 Z645 79)⟩,⟨(R Z1736 u42 42),(R Z5078 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u102 Z2793 102),Z5832,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3578,Z6900,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R (R Z7056 u83 83) u92 92),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4715,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z2047 40),(R Z5360 u86 86),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 Z3049 127),Z6164,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4030,(R (R Z7227 u82 82) u92 92),(R u102 Z286 102)⟩,⟨(R Z1256 u26 26),(R Z4849 u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2319,(R Z5545 u26 26),Z2319,Z2319⟩,⟨(R Z3229 u110 110),Z6310,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z491,(R Z4266 u86 86),(R Z7411 u92 92),Z491⟩,⟨Z1499,(R Z4974 u26 26),Z1499,Z1499⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z5709 u96 96),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3415,(R Z6591 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z690,Z4498,(R Z7658 u92 92),Z690⟩,⟨Z1796,(R Z5116 u96 96),Z1796,Z1796⟩,⟨(R u127 Z2850 127),Z5869,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3632,(R Z6922 u83 83),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3849,(R (R Z7115 u92 92) u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z4747,Z1023,Z1023⟩,⟨(R u106 Z2116 106),(R Z5393 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3092 u44 44),(R Z6195 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),Z4070,(R (R Z7254 u82 82) u116 116),(R u79 Z335 79)⟩,⟨Z1321,Z4879,Z1321,Z1321⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5582 u26 26),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),Z6444,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4314 u26 26),(R Z7441 u116 116),(R u15 Z519 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5007 u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2670 u20 20),(R Z5748 u96 96),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3465,(R Z6660 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R Z719 u110 110),(R Z4538 u96 96),(R Z7693 u110 110),(R Z719 u110 110)⟩,⟨(R u40 Z1830 40),(R Z5146 u96 96),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2921 49),(R Z6040 u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3666,Z6960,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3880,(R Z7149 u116 116),(R u68 Z189 68)⟩,⟨Z1081,(R (R Z4785 u26 26) u86 86),Z1081,Z1081⟩,⟨(R Z2211 u44 44),(R Z5429 u26 26),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3154 127),(R (R Z6224 u82 82) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4126 u86 86),(R Z7282 u82 82),(R u88 Z393 88)⟩,⟨Z1364,Z4903,Z1364,Z1364⟩,⟨(R u49 Z2515 49),Z5614,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z6510,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z4380 u26 26) u96 96),(R (R Z7483 u110 110) u116 116),(R (R Z589 u4 4) u44 44)⟩,⟨Z1629,Z5042,Z1629,Z1629⟩,⟨(R u113 Z2744 113),Z5780,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3527,(R Z6703 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z743 79),Z4580,(R Z7766 u116 116),(R u79 Z743 79)⟩,⟨(R u102 Z1905 102),Z5187,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2965,(R Z6090 u116 116),Z2965,Z2965⟩,⟨Z3718,Z6990,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z6998 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4626,(R Z7784 u116 116),(R u79 Z748 79)⟩,⟨(R u102 Z1960 102),Z5192,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6098,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z212 1),Z3885,(R Z7169 u110 110),(R u1 Z212 1)⟩,⟨Z1086,(R Z4794 u86 86),Z1086,Z1086⟩,⟨(R u108 Z2223 108),(R Z5454 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3166 127),(R Z6231 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4136 u26 26),(R Z7292 u82 82),(R u1 Z414 1)⟩,⟨(R (R Z1392 u83 83) u92 92),Z4911,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u113 Z2527 113),Z5629,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R Z6524 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R Z4404 u26 26),(R Z7577 u92 92),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5048,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2771,Z5785,Z2771,Z2771⟩,⟨Z3538,Z6711,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3769,(R Z7038 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z766 15),Z4694,(R (R Z7849 u110 110) u116 116),(R u15 Z766 15)⟩,⟨(R Z2024 u104 104),(R (R Z5341 u86 86) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3008 106),Z6139,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z261,(R Z3996 u26 26),(R Z7193 u82 82),Z261⟩,⟨(R u88 Z1159 88),(R Z4825 u26 26),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5519 u26 26),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3208,(R (R Z6280 u83 83) u110 110),Z3208,Z3208⟩⟩,⟨⟨Z460,Z4178,(R Z7343 u83 83),Z460⟩,⟨Z1479,(R Z4950 u86 86),Z1479,Z1479⟩,⟨(R u49 Z2544 49),Z5670,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3366,(R Z6560 u116 116),Z3366,Z3366⟩⟩,⟨⟨(R u79 Z657 79),Z4458,(R (R Z7639 u92 92) u110 110),(R u79 Z657 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5085 u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u63 Z2815 63),Z5853,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3594,(R Z6907 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3826,Z7074,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z885 u20 20) u26 26),Z4726,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R Z5369 u86 86) u96 96),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u127 Z3061 127),(R (R Z6172 u82 82) u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4040,(R (R (R Z7234 u82 82) u92 92) u110 110),(R u15 Z305 15)⟩,⟨Z1264,(R Z4857 u96 96),Z1264,Z1264⟩,⟨(R Z2345 u110 110),(R Z5550 u26 26),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3237 63),(R Z6338 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4282 u86 86),(R Z7424 u92 92),(R u106 Z498 106)⟩,⟨Z1508,Z4981,Z1508,Z1508⟩,⟨(R u49 Z2609 49),(R Z5715 u96 96),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3434,Z6600,Z3434,Z3434⟩⟩,⟨⟨Z695,Z4512,(R Z7666 u92 92),Z695⟩,⟨Z1810,(R Z5127 u96 96),Z1810,Z1810⟩,⟨(R u40 Z2865 40),(R Z5887 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3641,Z6933,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3861,Z7120,(R u84 (R u68 Z173 68) 84)⟩,⟨Z1038,(R Z4754 u26 26),Z1038,Z1038⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5405 u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6202 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z346 79),Z4082,(R (R Z7261 u82 82) u110 110),(R u79 Z346 79)⟩,⟨(R Z1337 u92 92),Z4890,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5587 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6460 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4338,(R Z7449 u110 110),(R u79 Z550 79)⟩,⟨Z1553,Z5015,Z1553,Z1553⟩,⟨(R u49 Z2706 49),Z5762,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,Z6670,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z726 15),(R Z4544 u96 96),(R Z7702 u116 116),(R u15 Z726 15)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5154,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u49 Z2932 49),(R Z6054 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3691,(R Z6971 u92 92),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,Z7010,(R u1 Z8 1)⟩,⟨(R u79 Z752 79),Z4636,(R Z7805 u116 116),(R u79 Z752 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5317 u86 86),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2992,(R Z6104 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z225 65),Z3943,(R (R Z7173 u82 82) u83 83),(R u65 Z225 65)⟩,⟨Z1096,(R Z4798 u86 86),Z1096,Z1096⟩,⟨Z2241,Z5469,Z2241,Z2241⟩,⟨Z3189,(R Z6242 u83 83),Z3189,Z3189⟩⟩,⟨⟨(R u1 Z426 1),Z4144,(R Z7297 u83 83),(R u1 Z426 1)⟩,⟨Z1413,Z4918,Z1413,Z1413⟩,⟨(R u113 Z2531 113),Z5644,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z6535,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R Z4412 u26 26),Z7596,(R u108 (R u68 Z609 68) 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5052,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2778 u38 38),Z5823,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3555,Z6890,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R Z7044 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),Z4704,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R Z5348 u86 86),Z2029,Z2029⟩,⟨Z3013,Z6148,Z3013,Z3013⟩⟩,⟨⟨(R Z271 u38 38),(R Z4008 u96 96),(R (R Z7199 u82 82) u116 116),(R Z271 u38 38)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4836,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2293 108),(R (R Z5532 u26 26) u96 96),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3216,(R Z6291 u83 83),Z3216,Z3216⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4188,(R Z7360 u83 83),(R (R Z482 u26 26) u42 42)⟩,⟨Z1490,Z4956,Z1490,Z1490⟩,⟨(R u49 Z2548 49),Z5694,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,Z6566,Z3378,Z3378⟩⟩,⟨⟨Z671,Z4468,(R Z7643 u92 92),Z671⟩,⟨Z1782,(R (R Z5104 u26 26) u96 96),Z1782,Z1782⟩,⟨(R u127 Z2834 127),Z5858,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,(R (R Z6913 u82 82) u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,Z7106,(R u65 Z70 65)⟩,⟨(R Z889 u26 26),Z4733,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2104 u42 42),(R Z5374 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3071,(R Z6182 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z315 15),Z4048,(R Z7238 u82 82),(R u15 Z315 15)⟩,⟨Z1271,Z4863,Z1271,Z1271⟩,⟨Z2358,(R Z5565 u26 26),Z2358,Z2358⟩,⟨(R u63 Z3242 63),Z6410,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z502,(R Z4298 u86 86),(R (R Z7430 u92 92) u110 110),Z502⟩,⟨Z1515,Z4988,Z1515,Z1515⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z5729 u96 96),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3455,(R Z6618 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z703,(R Z4516 u96 96),(R (R (R Z7682 u92 92) u110 110) u116 116),Z703⟩,⟨Z1814,Z5135,Z1814,Z1814⟩,⟨(R u88 Z2889 88),(R Z5939 u110 110),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3647,Z6937,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3866,Z7126,(R u84 (R u68 Z179 68) 84)⟩,⟨Z1064,Z4760,Z1064,Z1064⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5411 u86 86),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3128 63),(R Z6211 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u40 Z368 40),Z4104,(R Z7266 u82 82),(R u40 Z368 40)⟩,⟨Z1341,Z4896,Z1341,Z1341⟩,⟨(R Z2477 u44 44),(R Z5603 u96 96),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3261 127),(R (R Z6478 u92 92) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4356,(R Z7458 u116 116),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5019,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),Z5766,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,(R (R Z6692 u110 110) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z730 15),(R Z4552 u96 96),(R (R Z7727 u110 110) u116 116),(R u15 Z730 15)⟩,⟨(R Z1893 u38 38),Z5167,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2947 113),Z6063,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3697,(R (R Z6978 u92 92) u110 110),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7023 u110 110),(R u1 Z18 1)⟩,⟨Z758,Z4646,(R Z7815 u116 116),Z758⟩,⟨Z1977,(R (R Z5330 u26 26) u86 86),Z1977,Z1977⟩,⟨Z2998,Z6120,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z233 65),Z3974,(R (R Z7179 u82 82) u83 83),(R u65 Z233 65)⟩,⟨Z1129,(R Z4813 u26 26),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5495,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3196,(R Z6252 u83 83),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z441 65),Z4158,(R Z7331 u83 83),(R u65 Z441 65)⟩,⟨Z1452,(R Z4939 u86 86),Z1452,Z1452⟩,⟨(R u113 Z2535 113),(R Z5653 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z6546,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z630 15),(R Z4420 u26 26),(R Z7620 u116 116),(R u15 Z630 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5074 u26 26) u86 86),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u102 Z2787 102),Z5828,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3561,(R Z6897 u110 110),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R (R Z7050 u82 82) u116 116),Z35⟩,⟨(R Z810 u96 96),Z4712,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u40 Z2038 40),(R (R Z5352 u86 86) u96 96),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3036 63),(R Z6159 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u102 Z277 102),Z4020,(R Z7216 u82 82),(R u102 Z277 102)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4845,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2302,(R (R Z5540 u26 26) u96 96),Z2302,Z2302⟩,⟨(R Z3226 u110 110),(R Z6303 u92 92),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z486,(R (R Z4260 u26 26) u86 86),(R Z7386 u83 83),Z486⟩,⟨Z1495,(R (R Z4968 u26 26) u96 96),Z1495,Z1495⟩,⟨(R u113 Z2572 113),Z5704,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,Z6579,Z3395,Z3395⟩⟩,⟨⟨Z684,Z4482,(R Z7650 u92 92),Z684⟩,⟨Z1787,(R Z5112 u26 26),Z1787,Z1787⟩,⟨(R u127 Z2846 127),Z5866,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,(R Z6917 u83 83),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3845,(R Z7110 u92 92),(R u1 Z102 1)⟩,⟨(R Z940 u20 20),(R Z4740 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2110 106),(R Z5379 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3082,(R Z6190 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z328 79),(R Z4060 u86 86),(R Z7247 u82 82),(R u79 Z328 79)⟩,⟨Z1286,Z4867,Z1286,Z1286⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5579 u26 26),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3249 127),(R Z6438 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z506,(R Z4308 u86 86),Z7434,Z506⟩,⟨Z1533,(R Z5002 u96 96),Z1533,Z1533⟩,⟨Z2664,(R Z5743 u96 96),Z2664,Z2664⟩,⟨Z3462,Z6627,Z3462,Z3462⟩⟩,⟨⟨Z711,(R Z4532 u96 96),(R (R Z7686 u92 92) u116 116),Z711⟩,⟨(R u40 Z1819 40),(R Z5140 u96 96),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2914 49),Z6032,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3661,(R Z6943 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3875,Z7137,(R u68 Z185 68)⟩,⟨(R Z1072 u86 86),Z4766,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2189,(R Z5415 u86 86),Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R (R Z6220 u82 82) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4116,(R (R Z7279 u82 82) u110 110),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1355,Z4900,Z1355,Z1355⟩,⟨(R u49 Z2510 49),Z5609,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z6486 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z577,Z4368,Z7467,Z577⟩,⟨Z1625,Z5033,Z1625,Z1625⟩,⟨(R u113 Z2738 113),Z5776,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3519,(R Z6699 u110 110),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z739 15),Z4574,Z7733,(R u15 Z739 15)⟩,⟨(R u102 Z1899 102),Z5183,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2956 113),Z6079,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3704,Z6982,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R Z7033 u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),Z4678,(R Z7839 u110 110),(R u15 Z762 15)⟩,⟨(R u40 Z1984 40),(R (R Z5337 u26 26) u86 86),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z3004,Z6130,Z3004,Z3004⟩⟩,⟨⟨Z244,(R Z3986 u86 86),(R Z7189 u82 82),Z244⟩,⟨(R Z1153 u24 24),(R Z4820 u26 26),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5510 u26 26) u96 96),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3200,(R Z6264 u83 83),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z450 65),Z4170,(R (R Z7335 u83 83) u92 92),(R u65 Z450 65)⟩,⟨Z1469,(R Z4944 u86 86),Z1469,Z1469⟩,⟨(R u113 Z2540 113),(R Z5660 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R Z6555 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z646 79),Z4430,(R Z7631 u116 116),(R u79 Z646 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5080 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u102 Z2796 102),Z5833,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3585,(R (R Z6901 u82 82) u83 83),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,(R Z7057 u83 83),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4716,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z2048 40),(R Z5361 u86 86),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3050 127),Z6166,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4032,(R (R Z7228 u82 82) u92 92),(R u102 Z288 102)⟩,⟨(R Z1257 u26 26),(R Z4851 u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2338,(R Z5546 u26 26),Z2338,Z2338⟩,⟨(R u63 Z3232 63),Z6311,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4270 u86 86) u96 96),Z7412,(R u106 Z492 106)⟩,⟨Z1500,(R Z4975 u26 26),Z1500,Z1500⟩,⟨Z2594,(R Z5711 u96 96),Z2594,Z2594⟩,⟨Z3417,(R Z6592 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z691,Z4500,(R Z7659 u92 92),Z691⟩,⟨Z1797,Z5117,Z1797,Z1797⟩,⟨(R u127 Z2852 127),Z5870,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3633,(R Z6926 u83 83),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R Z7116 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1025,Z4748,Z1025,Z1025⟩,⟨(R u106 Z2119 106),(R Z5394 u86 86),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3093,(R Z6196 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z340 79),Z4072,(R Z7255 u82 82),(R u79 Z340 79)⟩,⟨Z1324,Z4880,Z1324,Z1324⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5583 u26 26),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z6446,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4322,Z7442,(R u15 Z531 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5008 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2671 u20 20),(R Z5749 u96 96),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3467,(R Z6663 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R Z720 u110 110),(R Z4540 u96 96),(R Z7694 u116 116),(R Z720 u110 110)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z5147 u96 96),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R u49 Z2926 49),Z6042,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3668,Z6961,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,Z3881,Z7151,Z194⟩,⟨Z1082,(R Z4786 u86 86),Z1082,Z1082⟩,⟨(R Z2212 u44 44),(R Z5432 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),(R Z6226 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4128 u86 86),(R (R (R Z7287 u82 82) u110 110) u116 116),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1366,(R Z4905 u86 86),Z1366,Z1366⟩,⟨(R u49 Z2518 49),Z5615,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),Z6512,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4390 u26 26),(R Z7485 u110 110),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1630 u24 24),Z5043,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2745 113),Z5781,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3528,(R Z6704 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z744 79),Z4582,(R Z7767 u116 116),(R u79 Z744 79)⟩,⟨(R u102 Z1906 102),Z5188,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2966,(R Z6091 u116 116),Z2966,Z2966⟩,⟨Z3719,Z6991,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z6999,(R u1 Z5 1)⟩,⟨(R u79 Z749 79),Z4628,(R (R Z7791 u110 110) u116 116),(R u79 Z749 79)⟩,⟨(R u102 Z1969 102),(R (R Z5313 u26 26) u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6099,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R Z7170 u116 116),(R u1 Z213 1)⟩,⟨Z1093,(R Z4795 u86 86),Z1093,Z1093⟩,⟨(R u108 Z2224 108),(R Z5461 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3175,(R Z6232 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),Z4138,(R Z7294 u83 83),(R u1 Z415 1)⟩,⟨Z1400,Z4913,Z1400,Z1400⟩,⟨(R u113 Z2528 113),Z5630,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),Z6526,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u68 Z602 68),(R Z4406 u26 26),(R Z7584 u110 110),(R u68 Z602 68)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5049,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2774 u38 38),Z5786,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3540,(R Z6884 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3771,(R (R Z7041 u82 82) u92 92),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),Z4696,(R (R Z7850 u110 110) u116 116),(R u15 Z767 15)⟩,⟨(R Z2025 u104 104),(R Z5342 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3009,Z6140,Z3009,Z3009⟩⟩,⟨⟨Z264,Z3998,(R Z7194 u82 82),Z264⟩,⟨(R u88 Z1165 88),(R Z4827 u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 Z2285 108),(R (R Z5521 u26 26) u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3210,(R (R Z6284 u83 83) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z470,Z4182,(R (R Z7349 u83 83) u110 110),Z470⟩,⟨Z1480,(R Z4951 u86 86),Z1480,Z1480⟩,⟨(R u49 Z2545 49),Z5671,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,Z6562,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z658 79),Z4462,(R (R Z7640 u92 92) u116 116),(R u79 Z658 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5086 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u63 Z2821 63),Z5854,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3595,(R Z6908 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3828,(R Z7079 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z886 u20 20) u26 26),Z4728,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z5370 u86 86) u96 96),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u127 Z3062 127),(R Z6174 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4042,(R (R (R Z7235 u82 82) u92 92) u116 116),(R u15 Z308 15)⟩,⟨Z1265,(R Z4858 u96 96),Z1265,Z1265⟩,⟨Z2347,(R Z5562 u26 26),Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R Z6339 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z499,(R Z4290 u86 86),(R Z7425 u92 92),Z499⟩,⟨Z1509,Z4983,Z1509,Z1509⟩,⟨(R u49 Z2610 49),(R Z5716 u96 96),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,Z6607,Z3437,Z3437⟩⟩,⟨⟨Z696,(R Z4513 u96 96),(R (R Z7674 u92 92) u110 110),Z696⟩,⟨Z1811,Z5128,Z1811,Z1811⟩,⟨(R u40 Z2871 40),(R Z5890 u83 83),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3642,(R Z6934 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3862,Z7122,(R u68 Z174 68)⟩,⟨Z1046,Z4756,Z1046,Z1046⟩,⟨(R u106 Z2170 106),(R Z5406 u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6203 u82 82),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z349,Z4084,(R (R Z7262 u82 82) u116 116),Z349⟩,⟨(R (R Z1338 u82 82) u92 92),Z4891,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5596,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6469 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4346,(R Z7450 u116 116),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5016,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),Z5763,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,Z6671,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z727 15),(R Z4546 u96 96),Z7703,(R u15 Z727 15)⟩,⟨Z1871,Z5155,Z1871,Z1871⟩,⟨(R u113 Z2940 113),(R Z6056 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3692,(R Z6972 u92 92),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R Z7012 u110 110),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),Z4638,Z7807,(R u79 Z753 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z5327 u26 26) u86 86),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u106 Z2994 106),(R Z6106 u83 83),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z226 65),Z3955,(R (R (R Z7176 u82 82) u83 83) u92 92),(R u65 Z226 65)⟩,⟨(R Z1098 u24 24),Z4803,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5471,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3191,(R Z6244 u83 83),Z3191,Z3191⟩⟩,⟨⟨(R u65 Z434 65),(R Z4146 u96 96),(R Z7299 u83 83),(R u65 Z434 65)⟩,⟨(R (R Z1415 u20 20) u26 26),Z4919,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2532 113),Z5647,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),Z6536,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z618,(R Z4414 u26 26),Z7604,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5053,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2779 u38 38),Z5824,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3557,Z6891,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R Z7045 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z788 79),Z4706,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z2035 40),(R Z5349 u86 86),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3018,(R Z6155 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R Z272 u38 38),Z4010,(R Z7200 u82 82),(R Z272 u38 38)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4838 u96 96),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2295,(R (R Z5534 u26 26) u96 96),Z2295,Z2295⟩,⟨Z3218,(R Z6292 u83 83),Z3218,Z3218⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4254 u86 86),(R (R Z7367 u83 83) u116 116),(R (R Z483 u26 26) u42 42)⟩,⟨Z1491,Z4962,Z1491,Z1491⟩,⟨(R u49 Z2549 49),Z5698,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,Z6567,Z3380,Z3380⟩⟩,⟨⟨Z676,(R Z4470 u96 96),(R Z7644 u92 92),Z676⟩,⟨Z1783,(R Z5105 u26 26),Z1783,Z1783⟩,⟨(R u127 Z2837 127),Z5863,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,(R (R Z6914 u82 82) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3832,(R Z7107 u92 92),Z88⟩,⟨Z934,(R Z4735 u86 86),Z934,Z934⟩,⟨(R Z2105 u42 42),(R Z5376 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3073,(R Z6184 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z317 15),Z4050,(R (R Z7244 u82 82) u110 110),(R u15 Z317 15)⟩,⟨Z1282,Z4864,Z1282,Z1282⟩,⟨Z2364,(R Z5573 u26 26),Z2364,Z2364⟩,⟨(R u63 Z3244 63),Z6412,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4300 u86 86),(R (R Z7431 u92 92) u116 116),(R u106 Z503 106)⟩,⟨Z1516,Z4990,Z1516,Z1516⟩,⟨Z2653,(R Z5730 u96 96),Z2653,Z2653⟩,⟨Z3456,(R Z6619 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z705,(R Z4522 u96 96),(R (R Z7683 u92 92) u110 110),Z705⟩,⟨Z1815,Z5136,Z1815,Z1815⟩,⟨(R u88 Z2900 88),(R Z5942 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3649,Z6938,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3868,Z7128,(R u84 (R u68 Z181 68) 84)⟩,⟨Z1065,Z4763,Z1065,Z1065⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5412 u86 86),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3137 63),(R Z6212 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4108,(R (R Z7268 u82 82) u110 110),(R (R Z374 u4 4) u24 24)⟩,⟨Z1343,Z4897,Z1343,Z1343⟩,⟨(R u108 Z2499 108),(R Z5604 u96 96),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3263 127),(R (R Z6480 u92 92) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z562,Z4358,Z7459,Z562⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5020,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2731 113),Z5767,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3505,(R Z6695 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z731 15),Z4558,(R Z7728 u110 110),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),Z5168,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2952 113),Z6070,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3699,(R (R Z6979 u92 92) u116 116),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R Z7024 u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z4648,(R Z7816 u116 116),(R u15 Z759 15)⟩,⟨(R u40 Z1978 40),(R (R Z5332 u26 26) u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z3001 106),(R Z6122 u92 92),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z237 65),Z3976,(R (R (R Z7184 u82 82) u83 83) u110 110),(R u65 Z237 65)⟩,⟨Z1141,(R (R Z4815 u26 26) u96 96),Z1141,Z1141⟩,⟨(R u108 Z2275 108),Z5504,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3197,(R Z6254 u83 83),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z446 65),Z4160,(R (R Z7332 u83 83) u92 92),(R u65 Z446 65)⟩,⟨Z1464,(R Z4940 u86 86),Z1464,Z1464⟩,⟨(R u113 Z2536 113),(R Z5655 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z6547,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z632 15),Z4422,Z7622,(R u15 Z632 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5075 u86 86),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2790,Z5829,Z2790,Z2790⟩,⟨Z3572,(R Z6898 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R Z7051 u82 82),(R u1 Z40 1)⟩,⟨Z811,Z4713,Z811,Z811⟩,⟨(R u40 Z2039 40),(R Z5353 u86 86),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3037 63),(R Z6160 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4026,(R (R Z7224 u82 82) u116 116),(R u102 Z282 102)⟩,⟨Z1235,Z4847,Z1235,Z1235⟩,⟨Z2303,(R (R Z5541 u26 26) u96 96),Z2303,Z2303⟩,⟨(R Z3227 u110 110),Z6306,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z488,(R Z4262 u86 86),(R Z7387 u83 83),Z488⟩,⟨Z1496,(R Z4969 u26 26),Z1496,Z1496⟩,⟨(R u113 Z2573 113),Z5705,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,(R Z6587 u110 110),Z3397,Z3397⟩⟩,⟨⟨Z688,Z4490,(R (R Z7656 u92 92) u110 110),Z688⟩,⟨Z1788,(R Z5113 u26 26),Z1788,Z1788⟩,⟨(R u127 Z2847 127),Z5867,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3619,(R (R Z6920 u83 83) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R Z7112 u92 92),(R u1 Z103 1)⟩,⟨(R Z941 u20 20),Z4741,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2112 106),(R Z5380 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3086,(R Z6192 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z331 79),Z4062,(R Z7248 u82 82),(R u79 Z331 79)⟩,⟨Z1287,Z4877,Z1287,Z1287⟩,⟨Z2401,(R Z5580 u26 26),Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z6439 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z512,(R Z4310 u86 86),Z7436,Z512⟩,⟨Z1536,(R Z5004 u96 96),Z1536,Z1536⟩,⟨Z2668,(R Z5744 u96 96),Z2668,Z2668⟩,⟨Z3463,(R Z6658 u110 110),Z3463,Z3463⟩⟩,⟨⟨Z714,(R Z4534 u96 96),(R Z7687 u92 92),Z714⟩,⟨Z1821,(R Z5144 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2917 49),(R Z6034 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3663,Z6944,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3878,(R Z7142 u116 116),(R u84 (R u68 Z186 68) 84)⟩,⟨(R Z1074 u86 86),Z4767,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2203,(R Z5416 u86 86),Z2203,Z2203⟩,⟨(R u127 Z3152 127),(R (R Z6222 u82 82) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u68 Z390 68),Z4118,(R (R Z7280 u82 82) u116 116),(R u68 Z390 68)⟩,⟨Z1356,Z4901,Z1356,Z1356⟩,⟨(R u49 Z2511 49),Z5612,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R Z6492 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4374 u26 26),(R Z7476 u116 116),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1627 u24 24),Z5034,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2739 113),Z5778,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3521,(R Z6700 u110 110),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z741 15),Z4576,(R Z7745 u116 116),(R u15 Z741 15)⟩,⟨(R u102 Z1900 102),Z5184,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2958 113),Z6080,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3706,(R Z6988 u110 110),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7034 u116 116),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4680,(R Z7840 u116 116),(R u15 Z763 15)⟩,⟨Z2015,(R (R Z5338 u26 26) u86 86),Z2015,Z2015⟩,⟨(R u106 Z3005 106),Z6131,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z247,(R Z3988 u86 86),(R (R Z7190 u82 82) u92 92),Z247⟩,⟨(R Z1154 u24 24),(R Z4822 u26 26),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5511 u26 26),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3201,(R Z6270 u83 83),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R (R Z7337 u83 83) u92 92),(R u65 Z452 65)⟩,⟨Z1470,(R Z4946 u86 86),Z1470,Z1470⟩,⟨Z2541,(R Z5661 u96 96),Z2541,Z2541⟩,⟨Z3326,(R Z6556 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z647 79),Z4450,Z7632,(R u79 Z647 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5082 u86 86),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2801 u86 86),Z5834,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3589,(R Z6902 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R Z7067 u83 83),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4718,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z2049 40),(R Z5362 u86 86),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3051 127),Z6167,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4034,(R (R Z7229 u82 82) u92 92),(R u102 Z291 102)⟩,⟨(R Z1259 u26 26),(R Z4854 u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2342 u110 110),(R Z5547 u26 26),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3233 63),Z6312,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4272 u86 86) u96 96),Z7421,(R u106 Z495 106)⟩,⟨Z1502,(R Z4976 u26 26),Z1502,Z1502⟩,⟨(R u49 Z2597 49),(R Z5712 u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,Z6595,Z3418,Z3418⟩⟩,⟨⟨Z692,Z4502,(R Z7661 u92 92),Z692⟩,⟨Z1798,Z5123,Z1798,Z1798⟩,⟨Z2855,Z5871,Z2855,Z2855⟩,⟨Z3635,(R (R Z6929 u83 83) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,(R Z7117 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1026,Z4749,Z1026,Z1026⟩,⟨Z2135,(R Z5395 u86 86),Z2135,Z2135⟩,⟨(R Z3094 u44 44),(R Z6198 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4074,(R Z7256 u82 82),(R u79 Z341 79)⟩,⟨Z1333,Z4881,Z1333,Z1333⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5584 u26 26),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6450 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4326 u96 96),Z7443,(R u79 Z539 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5009 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2700,(R Z5750 u96 96),Z2700,Z2700⟩,⟨Z3488,(R Z6664 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z721 u110 110),(R Z4541 u96 96),Z7695,(R Z721 u110 110)⟩,⟨(R u108 Z1846 108),Z5149,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2927 49),Z6043,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3670,Z6965,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3882,(R Z7160 u116 116),(R u1 Z200 1)⟩,⟨Z1083,(R (R Z4788 u86 86) u96 96),Z1083,Z1083⟩,⟨(R Z2214 u44 44),Z5438,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),(R Z6227 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,Z4130,(R (R Z7289 u82 82) u110 110),Z406⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z4907 u26 26),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u49 Z2524 49),Z5616,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R Z6520 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4392 u26 26),(R Z7486 u116 116),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1631 u24 24),Z5044,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2750,Z5782,Z2750,Z2750⟩,⟨Z3530,(R Z6706 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z745 79),Z4584,Z7768,(R u79 Z745 79)⟩,⟨Z1923,Z5189,Z1923,Z1923⟩,⟨Z2976,(R Z6092 u116 116),Z2976,Z2976⟩,⟨Z3722,Z6992,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R Z7006 u116 116),(R u1 Z6 1)⟩,⟨(R u79 Z750 79),Z4630,Z7796,(R u79 Z750 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5314 u86 86),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6100,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z218,Z3895,(R Z7171 u116 116),Z218⟩,⟨Z1094,(R Z4796 u86 86),Z1094,Z1094⟩,⟨(R u108 Z2225 108),(R Z5462 u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3177,(R Z6235 u83 83),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z420 1),Z4140,(R (R Z7295 u83 83) u92 92),(R u1 Z420 1)⟩,⟨Z1401,Z4916,Z1401,Z1401⟩,⟨(R u113 Z2529 113),Z5639,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),Z6530,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4408 u26 26),Z7586,(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5050,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2776 u38 38),Z5787,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3542,Z6886,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3773,(R Z7042 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),Z4698,(R Z7851 u110 110),(R u15 Z768 15)⟩,⟨(R Z2027 u104 104),(R Z5344 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3010 106),Z6146,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z269 u38 38),Z4002,(R Z7196 u82 82),(R Z269 u38 38)⟩,⟨Z1171,Z4828,Z1171,Z1171⟩,⟨(R u108 Z2287 108),(R Z5530 u26 26),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3212,(R Z6288 u83 83),Z3212,Z3212⟩⟩,⟨⟨(R Z480 u26 26),Z4184,(R Z7351 u83 83),(R Z480 u26 26)⟩,⟨Z1481,Z4953,Z1481,Z1481⟩,⟨(R u49 Z2546 49),Z5683,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,Z6563,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z659 79),Z4464,(R Z7641 u92 92),(R u79 Z659 79)⟩,⟨Z1765,(R Z5087 u86 86),Z1765,Z1765⟩,⟨(R u63 Z2824 63),Z5855,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3596,(R Z6909 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,Z7080,(R u65 Z66 65)⟩,⟨(R Z887 u20 20),Z4730,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2083,(R (R Z5371 u86 86) u96 96),Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z6175 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4044,(R (R Z7236 u82 82) u92 92),(R u15 Z309 15)⟩,⟨Z1267,Z4860,Z1267,Z1267⟩,⟨Z2351,(R Z5563 u26 26),Z2351,Z2351⟩,⟨(R u63 Z3239 63),(R Z6340 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4294 u86 86),(R Z7426 u92 92),(R u106 Z500 106)⟩,⟨Z1510,Z4986,Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R Z5726 u96 96),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R Z6615 u110 110),Z3451,Z3451⟩⟩,⟨⟨Z697,(R Z4514 u96 96),(R (R Z7675 u92 92) u116 116),Z697⟩,⟨Z1812,Z5130,Z1812,Z1812⟩,⟨(R u40 Z2873 40),Z5915,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3644,Z6935,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3863,(R Z7124 u110 110),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1048,(R Z4757 u96 96),Z1048,Z1048⟩,⟨(R u106 Z2172 106),(R Z5408 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3124,(R Z6209 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z353,Z4092,(R Z7263 u82 82),Z353⟩,⟨(R Z1339 u82 82),Z4894,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2454,(R Z5598 u96 96),Z2454,Z2454⟩,⟨(R u127 Z3259 127),(R Z6470 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4350,Z7451,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5017,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2712 49),Z5764,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3496,(R (R Z6690 u110 110) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z728 15),(R Z4548 u96 96),(R Z7708 u110 110),(R u15 Z728 15)⟩,⟨Z1885,Z5156,Z1885,Z1885⟩,⟨(R u113 Z2943 113),Z6058,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3694,(R Z6973 u92 92),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3747,(R Z7013 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),Z4640,(R (R Z7812 u110 110) u116 116),(R u79 Z754 79)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5328 u26 26) u86 86),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2995,(R Z6108 u83 83),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z227 65),Z3958,(R (R Z7177 u82 82) u83 83),(R u65 Z227 65)⟩,⟨(R Z1100 u24 24),Z4808,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5472,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3194,(R (R Z6248 u83 83) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z437 65),(R Z4148 u96 96),(R Z7305 u83 83),(R u65 Z437 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z4920,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2533 113),Z5648,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),Z6538,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4416 u26 26),(R Z7609 u116 116),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5054,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2781,Z5825,Z2781,Z2781⟩,⟨Z3559,Z6893,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R Z7047 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z791 79),Z4708,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z2036 40),(R Z5350 u86 86),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z3024 63),(R Z6156 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z273 u38 38),Z4012,(R Z7201 u82 82),(R Z273 u38 38)⟩,⟨(R u88 Z1218 88),Z4839,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2300,(R (R Z5538 u26 26) u96 96),Z2300,Z2300⟩,⟨Z3221,Z6299,Z3221,Z3221⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4258 u26 26) u86 86),(R Z7368 u83 83),(R (R Z484 u26 26) u42 42)⟩,⟨Z1493,Z4964,Z1493,Z1493⟩,⟨(R u49 Z2550 49),Z5702,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,Z6568,Z3392,Z3392⟩⟩,⟨⟨Z678,(R Z4472 u96 96),(R (R Z7648 u92 92) u110 110),Z678⟩,⟨Z1785,(R Z5109 u26 26),Z1785,Z1785⟩,⟨(R u127 Z2840 127),Z5864,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,(R Z6915 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3842,(R Z7108 u92 92),(R u1 Z100 1)⟩,⟨Z935,(R Z4737 u26 26),Z935,Z935⟩,⟨(R Z2107 u42 42),(R Z5377 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3075,(R (R Z6186 u82 82) u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z318 15),Z4052,(R (R Z7245 u82 82) u116 116),(R u15 Z318 15)⟩,⟨Z1283,Z4865,Z1283,Z1283⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5574 u26 26),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3247 63),Z6428,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4302 u86 86),(R Z7432 u92 92),(R u106 Z504 106)⟩,⟨Z1520,Z4992,Z1520,Z1520⟩,⟨Z2658,(R Z5738 u96 96),Z2658,Z2658⟩,⟨Z3458,(R Z6620 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z708,(R Z4524 u96 96),(R (R Z7684 u92 92) u110 110),Z708⟩,⟨Z1817,Z5137,Z1817,Z1817⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z5943 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3651,Z6940,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3873,(R Z7134 u116 116),(R u84 (R u68 Z183 68) 84)⟩,⟨(R Z1070 u86 86),Z4764,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2182 106),(R Z5413 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3139 63),(R (R Z6218 u82 82) u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u68 Z380 68),Z4112,(R (R Z7269 u82 82) u116 116),(R u68 Z380 68)⟩,⟨Z1344,Z4898,Z1344,Z1344⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5605 u96 96),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3264,(R (R Z6482 u92 92) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z565,Z4362,Z7462,Z565⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5030,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2732 113),Z5774,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3506,(R Z6696 u110 110),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z732 15),Z4560,(R Z7730 u116 116),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),Z5169,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2953 113),Z6071,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3701,(R Z6980 u92 92),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7026,(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z4674,Z7817,(R u15 Z760 15)⟩,⟨(R u40 Z1980 40),(R (R Z5334 u26 26) u86 86),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3002,Z6126,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),Z3978,(R (R (R Z7185 u82 82) u83 83) u116 116),(R u65 Z238 65)⟩,⟨Z1142,(R Z4816 u26 26),Z1142,Z1142⟩,⟨(R u108 Z2278 108),Z5506,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3198,(R Z6256 u83 83),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z447 65),Z4168,(R (R Z7333 u83 83) u92 92),(R u65 Z447 65)⟩,⟨Z1465,(R (R Z4941 u86 86) u96 96),Z1465,Z1465⟩,⟨(R u113 Z2537 113),(R Z5658 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z6548,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z634 15),(R Z4426 u96 96),(R Z7629 u110 110),(R u15 Z634 15)⟩,⟨(R Z1735 u38 38),(R (R Z5077 u86 86) u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u102 Z2791 102),Z5830,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3575,Z6899,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R Z7052 u82 82),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4714,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z2040 40),(R Z5355 u86 86),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3045 127),Z6163,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z284,Z4028,(R Z7226 u82 82),Z284⟩,⟨Z1247,Z4848,Z1247,Z1247⟩,⟨Z2318,(R Z5543 u26 26),Z2318,Z2318⟩,⟨(R Z3228 u110 110),Z6307,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4263 u86 86),(R Z7397 u83 83),(R u106 Z489 106)⟩,⟨Z1497,(R Z4971 u26 26),Z1497,Z1497⟩,⟨(R u113 Z2575 113),Z5706,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,(R Z6588 u110 110),Z3412,Z3412⟩⟩,⟨⟨Z689,Z4494,(R (R Z7657 u92 92) u116 116),Z689⟩,⟨Z1789,(R Z5114 u26 26),Z1789,Z1789⟩,⟨(R u127 Z2849 127),Z5868,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3620,(R Z6921 u83 83),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R (R Z7114 u92 92) u110 110),(R u1 Z104 1)⟩,⟨Z943,Z4743,Z943,Z943⟩,⟨(R u106 Z2115 106),(R Z5381 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3089,(R Z6194 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z334 79),(R Z4068 u26 26),(R Z7249 u82 82),(R u79 Z334 79)⟩,⟨Z1320,Z4878,Z1320,Z1320⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5581 u26 26),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6440 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4312 u86 86),(R Z7440 u110 110),(R u15 Z518 15)⟩,⟨Z1545,(R Z5006 u96 96),Z1545,Z1545⟩,⟨(R Z2669 u20 20),(R Z5747 u96 96),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3464,(R Z6659 u110 110),Z3464,Z3464⟩⟩,⟨⟨Z718,(R Z4536 u96 96),Z7688,Z718⟩,⟨(R u40 Z1824 40),(R Z5145 u96 96),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2920 49),(R Z6036 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3665,Z6945,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3879,Z7144,(R u84 (R u68 Z187 68) 84)⟩,⟨Z1075,(R Z4784 u86 86),Z1075,Z1075⟩,⟨(R Z2210 u44 44),(R Z5417 u86 86),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z6223 u82 82) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4120,(R Z7281 u82 82),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1361,Z4902,Z1361,Z1361⟩,⟨(R u49 Z2514 49),Z5613,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),Z6494,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4378 u26 26) u96 96),Z7478,(R Z588 u44 44)⟩,⟨(R Z1628 u24 24),Z5035,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2743 113),Z5779,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R Z6702 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z742 79),Z4578,(R (R Z7763 u110 110) u116 116),(R u79 Z742 79)⟩,⟨(R u102 Z1901 102),Z5185,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2961,(R Z6088 u110 110),Z2961,Z2961⟩,⟨Z3716,(R Z6989 u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R Z7035 u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),Z4684,(R Z7841 u116 116),(R u15 Z764 15)⟩,⟨Z2016,(R (R Z5339 u26 26) u86 86),Z2016,Z2016⟩,⟨Z3006,Z6132,Z3006,Z3006⟩⟩,⟨⟨Z250,Z3990,(R Z7191 u82 82),Z250⟩,⟨Z1155,(R Z4823 u26 26),Z1155,Z1155⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5517 u26 26),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3202,(R Z6272 u83 83),Z3202,Z3202⟩⟩,⟨⟨Z455,Z4174,(R (R (R Z7339 u83 83) u92 92) u110 110),Z455⟩,⟨Z1471,(R Z4948 u86 86),Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R Z5662 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z6558 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z648 79),Z4454,(R Z7633 u92 92),(R u79 Z648 79)⟩,⟨(R u102 Z1750 102),(R Z5083 u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2806,Z5835,Z2806,Z2806⟩,⟨Z3591,(R (R Z6905 u82 82) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R Z7070 u92 92),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4720,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2050 40),(R (R Z5363 u86 86) u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3056 127),Z6168,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4036,(R (R Z7230 u82 82) u92 92),(R Z294 u86 86)⟩,⟨(R Z1260 u26 26),(R Z4855 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2343 u110 110),(R Z5548 u26 26),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3234 63),(R Z6335 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z496,(R Z4274 u86 86),Z7422,Z496⟩,⟨Z1503,(R Z4977 u26 26),Z1503,Z1503⟩,⟨(R u49 Z2598 49),(R Z5713 u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,Z6596,Z3420,Z3420⟩⟩,⟨⟨Z693,Z4506,(R (R Z7663 u92 92) u110 110),Z693⟩,⟨Z1799,Z5124,Z1799,Z1799⟩,⟨Z2859,Z5872,Z2859,Z2859⟩,⟨Z3637,(R Z6930 u83 83),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,Z7118,(R u65 Z127 65)⟩,⟨Z1027,Z4750,Z1027,Z1027⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5396 u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z3096 u44 44),(R Z6199 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4078 u96 96),(R Z7257 u82 82),(R u79 Z343 79)⟩,⟨(R (R Z1335 u82 82) u92 92),Z4882,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5585 u26 26),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6454 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4328 u96 96),Z7444,(R u79 Z543 79)⟩,⟨(R Z1551 u86 86),(R Z5011 u96 96),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2701 49),(R Z5751 u96 96),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3489,Z6667,Z3489,Z3489⟩⟩,⟨⟨(R Z722 u110 110),(R Z4542 u96 96),Z7696,(R Z722 u110 110)⟩,⟨(R u68 Z1848 68),Z5152,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2929 49),Z6050,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3689,(R Z6968 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3883,Z7162,(R u1 Z201 1)⟩,⟨Z1084,(R Z4789 u86 86),Z1084,Z1084⟩,⟨(R u108 Z2217 108),Z5439,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3164 127),(R Z6228 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4132,(R (R Z7290 u82 82) u116 116),(R u1 Z408 1)⟩,⟨(R (R Z1389 u83 83) u92 92),Z4908,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u113 Z2525 113),Z5626,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z6522 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u68 Z593 68),(R Z4400 u26 26),(R Z7487 u116 116),(R u68 Z593 68)⟩,⟨Z1659,Z5046,Z1659,Z1659⟩,⟨Z2753,Z5783,Z2753,Z2753⟩,⟨Z3531,(R Z6707 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z746 79),Z4586,Z7770,(R u79 Z746 79)⟩,⟨(R u102 Z1956 102),Z5190,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2986 u42 42),Z6094,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3724,Z6995,Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34176 ok34176)
