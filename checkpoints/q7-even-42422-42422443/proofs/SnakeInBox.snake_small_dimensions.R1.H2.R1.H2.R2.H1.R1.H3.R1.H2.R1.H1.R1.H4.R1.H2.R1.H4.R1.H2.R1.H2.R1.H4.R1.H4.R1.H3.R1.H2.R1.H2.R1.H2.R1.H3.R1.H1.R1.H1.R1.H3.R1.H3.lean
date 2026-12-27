import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s29238 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 4362346521) (lf 8265105201110486532124) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 115461539381304) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 103365233573926) (lf 16040943823) (lf 16040943823))) (node (node (lf 92918464454789) (lf 1135014318145765392) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728186064937) (lf 138552290541646) (lf 57728186064937) (lf 57728186064937)) (node (lf 14564237461) (lf 7748263089678137262088) (lf 14564237461) (lf 14564237461)) (node (lf 2056315) (lf 103366038880306) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 878304193596047406) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 9127583752) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810589) (lf 127552476479496) (lf 1810589) (lf 1810589)) (node (lf 8657838145) (lf 945866980207509578) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698127515) (lf 8855220860888101011472) (lf 14698127515) (lf 14698127515)) (node (lf 16980091067) (lf 1004418176631062564) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 107762072190996) (lf 7047274567) (lf 7047274567)) (lf 3326251))) (node (node (node (lf 1204363) (lf 3260771) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 7084333443002902364200) (lf 1351843) (lf 1351843)) (node (lf 15906463941) (lf 909834889686761540) (lf 15906463941) (lf 15906463941)) (node (lf 132507192107241) (lf 8707709972986590625834) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476885643) (lf 13087506460) (lf 11476885643) (lf 11476885643)) (node (lf 90068884532267569981440010) (lf 8265105211006091182126) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9076798002144061571270) (lf 7453223270889304653832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 945864778902454328) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 927848738507571264) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 909832137485139980) (lf 65424767508519) (lf 65424767508519)) (node (lf 12987084341976450662432) (lf 90169349013516) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3293443) (lf 15838642284) (lf 3293443) (lf 3293443))) (node (node (lf 85835946946058649289785356) (lf 1134999473395925016) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96716463925156082222497824) (lf 105014769352746) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16175145191) (lf 93469494558756) (lf 16175145191) (lf 16175145191)) (lf 3178809))) (node (node (node (lf 4630814725) (lf 3539313) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 102266258800686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339945998) (lf 13557555274) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 458800) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 878297596123529256) (lf 1140973579) (lf 1140973579)) (node (lf 91277957943850287122137102) (lf 8855419057754612645974) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357961290) (lf 6567806576947399835656) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104127525053) (lf 129754989428796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3691192343) (lf 1135026963804553306) (lf 3691192343) (lf 3691192343)) (node (lf 1405158271937331240) (lf 1004400583371014164) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1925349) (lf 8707709956493916209164) (lf 1925349) (lf 1925349)) (lf 3178773)) (node (node (lf 8117414157133615939732) (lf 963870381587218456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 12818251824) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 1044925280483213348) (lf 16040943819) (lf 16040943819)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 105565599039546) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430134419) (lf 15570108511) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 972886377069330480) (lf 2023655) (lf 2023655))) (node (node (lf 9346855575561) (lf 12885426211) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695688721) (lf 105012487651336) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725987057693) (lf 891787497708126216) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 13154287684) (lf 2056439) (lf 2056439))) (node (node (lf 31338296188937) (lf 92368640737296) (lf 31338296188937) (lf 31338296188937)) (node (lf 102816351084699) (lf 860280998322323492) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 990868891620835340) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 1826977) (lf 92369446043676) (lf 1826977) (lf 1826977)) (node (lf 5973270597) (lf 105015306289202) (lf 5973270597) (lf 5973270597)) (node (lf 16980484331) (lf 120957285662756) (lf 16980484331) (lf 16980484331)) (lf 3490127)))) (node (node (node (node (lf 155659) (lf 3293533) (lf 155659) (lf 155659)) (node (lf 6510092321) (lf 9298239962830412316700) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 129757338239032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 108862791794726) (lf 16040714415) (lf 16040714415))) (node (node (lf 92368171745412) (lf 105564055535640) (lf 92368171745412) (lf 92368171745412)) (node (lf 128104447402149) (lf 123159932829786) (lf 128104447402149) (lf 128104447402149)) (node (lf 118761350267028) (lf 6051198663690790535176) (lf 118761350267028) (lf 118761350267028)) (node (lf 8389615675) (lf 118759201898546) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 1008913530592428078) (lf 5570207763) (lf 5570207763)) (node (lf 12685041813) (lf 1062972116733624328) (lf 12685041813) (lf 12685041813)) (node (lf 794719) (lf 8707836055084459556872) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 120960372670546) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111115) (lf 963856087935844376) (lf 14698111115) (lf 14698111115)) (node (lf 16980091037) (lf 1004423674189283364) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 118757188632596) (lf 16577798375) (lf 16577798375)) (lf 3522863))) (node (node (node (lf 1597587) (lf 3260777) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 7600878305864728363048) (lf 1351717) (lf 1351717)) (node (lf 15906463885) (lf 13154115652) (lf 15906463885) (lf 15906463885)) (node (lf 140753663541484) (lf 118758665027626) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 15944059559947) (lf 981874339434151964) (lf 15944059559947) (lf 15944059559947)) (node (lf 837765199679471754) (lf 9298023804341949300790) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798001593970114710) (lf 8117306057544056471560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 14496235576) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1243006692703223812) (lf 1080971125838446656) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104730988573316399126) (lf 14966423564) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9445746397716005191840) (lf 738667312487628812) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3383707)) (node (node (lf 86322065875085) (lf 12885426200) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624304800) (lf 882810541734133802) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241449) (lf 891802890870849572) (lf 15638241449) (lf 15638241449)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 127005338443943) (lf 119858445107246) (lf 127005338443943) (lf 127005338443943)) (node (lf 999912930287337614) (lf 122609103437898) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1675407238955417700) (lf 990895278289027120) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5301985295) (lf 927848736896958504) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971407) (lf 8855446081551400173658) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139091) (lf 909801896485978120) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548160517701820) (lf 8707836083671761879100) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14429642899) (lf 1135030262339436640) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 1004410478975811604) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 7748542315054057996300) (lf 1925351) (lf 1925351)) (lf 3375385)) (node (node (lf 270363) (lf 1080969471201902616) (lf 270363) (lf 270363)) (node (lf 1613957) (lf 111063492804656) (lf 1613957) (lf 1613957)) (node (lf 15772246187) (lf 8707709969688055742500) (lf 15772246187) (lf 15772246187)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 107212047581200) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 131953878499386) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605361377491) (lf 15839518828) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 108859436351536) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 13825761358) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 62126769446929) (lf 1004400582565707784) (lf 62126769446929) (lf 62126769446929)) (node (lf 1567320846489067548) (lf 103363220307976) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2023663) (lf 118760544075846) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252196339615170568) (lf 8855193839290336739344) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227824150620029082) (lf 122606552809508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 90169885884436) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 1826971) (lf 100066027552796) (lf 1826971) (lf 1826971)) (node (lf 5973270537) (lf 1004411580500721714) (lf 5973270537) (lf 5973270537)) (node (lf 16980484325) (lf 8707836070477622345764) (lf 16980484325) (lf 16980484325)) (lf 3277139)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 105564391079976) (lf 12953329809) (lf 12953329809)) (node (lf 15772377291) (lf 1004411581171810364) (lf 15772377291) (lf 15772377291)) (node (lf 62129722695729) (lf 127554489745446) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885787659) (lf 117660831105048) (lf 2885787659) (lf 2885787659)) (node (lf 127554691580068) (lf 138553498501216) (lf 127554691580068) (lf 127554691580068)) (node (lf 48934106587207) (lf 81372987424776) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599003) (lf 12616958008) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013707411) (lf 927848737836482614) (lf 12013707411) (lf 12013707411)) (node (lf 12617924772) (lf 860277698176778252) (lf 12617924772) (lf 12617924772)) (node (lf 1843423) (lf 7453151215494289850380) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 120960775323736) (lf 17248952545) (lf 17248952545))) (node (node (lf 15944730714125) (lf 1134992876326060056) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 122606553301028) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 9933062164) (lf 16040911015) (lf 16040911015)) (lf 3195187))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 8855301938875533361192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906611341) (lf 1062972120760156228) (lf 15906611341) (lf 15906611341)) (node (lf 7986913395) (lf 11409457194) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321394720907) (lf 1080953531236483100) (lf 86321394720907) (lf 86321394720907)) (node (lf 8633913991695749628042) (lf 8855446061760190873654) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973401625) (lf 747672308155727880) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 950328) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537312403) (lf 1135020368882270286) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161190) (lf 105012756643852) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876645) (lf 9395634188) (lf 876645) (lf 876645)) (lf 3260685)) (node (node (lf 88521223348365) (lf 15033171992) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 11409285162) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 990882084149395492) (lf 7315742795) (lf 7315742795)) (lf 3326269))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 14966997074) (lf 1728595) (lf 1728595)) (node (lf 1675407238955417700) (lf 13153894448) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13892722831) (lf 1135014319756378152) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260750) (lf 860268901815189512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191345281055680184474) (lf 990866690986606600) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 8707908141265799938108) (lf 1007735) (lf 1007735))) (node (node (lf 963870385950048390) (lf 756683904919994384) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 12819005460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 118756651761676) (lf 1990891) (lf 1990891)) (lf 3522841)) (node (node (lf 221199) (lf 1008923970718318616) (lf 221199) (lf 221199)) (node (lf 6912925767) (lf 1826864) (lf 6912925767) (lf 6912925767)) (node (lf 68727060930661) (lf 7969885242734605287460) (lf 68727060930661) (lf 68727060930661)) (lf 3457353))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 119859653066816) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832836819) (lf 1062972121699680338) (lf 14832836819) (lf 14832836819)) (node (lf 16577798361) (lf 14764703792) (lf 16577798361) (lf 16577798361))) (node (node (lf 79724190736521) (lf 15033720928) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920813158002606098) (lf 1004406080123928584) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980353243) (lf 7969876220142187741192) (lf 16980353243) (lf 16980353243)) (node (lf 1958079) (lf 13288505414) (lf 1958079) (lf 1958079))) (node (node (lf 1946378259) (lf 105562780467216) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026781) (lf 891817740586237988) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 81367618945044) (lf 6778560549) (lf 6778560549)) (lf 3162407)) (node (node (lf 1826959) (lf 117658213859356) (lf 1826959) (lf 1826959)) (node (lf 7046995977) (lf 972882534818578482) (lf 7046995977) (lf 7046995977)) (node (lf 7584211023) (lf 91263223595046) (lf 7584211023) (lf 7584211023)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 123156577386536) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 1044940129527726140) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577312605488510992432) (lf 882798990016774186) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403029131) (lf 131954482479128) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 9297996778346138517550) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 6125057697579801018376) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 972885277557686328) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 1080963977066709046) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 105012756152332) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 8559955859918876213260) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 127558113624156) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 927833887449874456) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 1004411579695415334) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 7969741127546529169444) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 1026913085091496068) (lf 9298122875837170237480) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129757137682572) (lf 13288333382) (lf 129757137682572) (lf 129757137682572)) (node (lf 8255332435) (lf 11945787440) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731940485) (lf 11274616867) (lf 9731940485) (lf 9731940485)) (node (lf 61026184060967) (lf 8265105228598277226574) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101272279) (lf 91268592222216) (lf 15101272279) (lf 15101272279)) (node (lf 139105067049149) (lf 115461338054716) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1220741) (lf 1008926174237950042) (lf 1220741) (lf 1220741)) (node (lf 35737953558569) (lf 1004393986301149204) (lf 35737953558569) (lf 35737953558569)) (node (lf 942183) (lf 990868890009927692) (lf 942183) (lf 942183)) (lf 3440913)) (node (node (lf 121506572181645) (lf 864786790262095896) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 1062954526829281322) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 882795691481956388) (lf 16040960235) (lf 16040960235)) (lf 3440961))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 119858981978166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12470512451469747699730) (lf 14765514844) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986798679) (lf 1044942872669356080) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892706439) (lf 13087653934) (lf 13892706439) (lf 13892706439)) (node (lf 26941189333009) (lf 747672311309844488) (lf 26941189333009) (lf 26941189333009)) (node (lf 1810525) (lf 97865662087176) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 118760409858116) (lf 2105591) (lf 2105591))) (node (node (lf 31338296188949) (lf 1080943082922508304) (lf 31338296188949) (lf 31338296188949)) (node (lf 138001394393267) (lf 1062972117538930708) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 9396191244) (lf 1990819) (lf 1990819)) (lf 3522845)) (node (node (lf 1319067) (lf 1080983764853276696) (lf 1319067) (lf 1319067)) (node (lf 963883583311200390) (lf 127556167467056) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639378441399517284) (lf 8117477209723059650596) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293515))) (node (node (node (lf 2751602697) (lf 927848735286345744) (lf 2751602697) (lf 2751602697)) (node (lf 31338833158153) (lf 117661569302606) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832787605) (lf 129757338304620) (lf 14832787605) (lf 14832787605)) (node (lf 17181884632) (lf 1062970465587003440) (lf 17181884632) (lf 17181884632))) (node (node (lf 79724123619464) (lf 16107044931) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308953267) (lf 1004411577682149384) (lf 16308953267) (lf 16308953267)) (node (lf 16980386013) (lf 909801899304763400) (lf 16980386013) (lf 16980386013)) (node (lf 8658067553) (lf 127556905664586) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107389979) (lf 123154966773776) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656265465884) (lf 12819136548) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15906676933) (lf 846758097833099284) (lf 15906676933) (lf 15906676933)) (lf 3326247)) (node (node (lf 2214830097) (lf 138548935098396) (lf 2214830097) (lf 2214830097)) (node (lf 1477237857080344584) (lf 122608700391480) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16175194347) (lf 1044926379994775590) (lf 16175194347) (lf 16175194347)) (lf 3359067))))) (node (node (node (node (node (lf 548869) (lf 3178845) (lf 548869) (lf 548869)) (node (lf 6509830169) (lf 9298122869240100470812) (lf 6509830169) (lf 6509830169)) (node (lf 12175256455500754599946) (lf 122609640030264) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 8117414160427787976742) (lf 16040943791) (lf 16040943791))) (node (node (lf 756683911430455428) (lf 107213658325016) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128457) (lf 123159664394326) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832672917) (lf 7969624018563054534664) (lf 14832672917) (lf 14832672917)) (node (lf 8389615731) (lf 107764085456946) (lf 8389615731) (lf 8389615731))) (node (node (lf 1543675923) (lf 878307492130979886) (lf 1543675923) (lf 1543675923)) (node (lf 133603213598867) (lf 14966390792) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353181) (lf 129751499767816) (lf 16980353181) (lf 16980353181)) (node (lf 2105597) (lf 990902976481296458) (lf 2105597) (lf 2105597))) (node (node (lf 12550627475) (lf 8855301925681393827856) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 972882533879054372) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 108861583835156) (lf 7047274535) (lf 7047274535)) (lf 3359023))) (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 8264925063722461151272) (lf 1368227) (lf 1368227)) (node (lf 13624713357) (lf 1004413780731969604) (lf 13624713357) (lf 13624713357)) (node (lf 141303419347177) (lf 107763548586026) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624500363) (lf 878297595318222876) (lf 13624500363) (lf 13624500363)) (node (lf 102816082649227) (lf 8265123225404600696878) (lf 102816082649227) (lf 102816082649227)) (node (lf 8191327264458147414166) (lf 90169080578056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732084845) (lf 108859436351544) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944596496403) (lf 1008911880586788928) (lf 15944596496403) (lf 15944596496403)) (node (lf 93694038668630720082395158) (lf 1004413776973873164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 141302345474265) (lf 7748371178268217606156) (lf 141302345474265) (lf 141302345474265)) (lf 3318163)) (node (node (lf 85837127663781805736280084) (lf 11677319192) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 860285396771553322) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404841) (lf 801730896981262372) (lf 132506789404841) (lf 132506789404841)) (lf 3211577))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 105564793733166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339913230) (lf 13556768842) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 118753161838640) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 878301994170105896) (lf 1140973575) (lf 1140973575)) (node (lf 91277957943849737030778894) (lf 9298140915524447191126) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104576584825608357357961242) (lf 74770549178376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606910172) (lf 12617416764) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838675991) (lf 1135026965952036954) (lf 5838675991) (lf 5838675991)) (node (lf 1405154423445192728) (lf 105013293023252) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1990885) (lf 107761535320076) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 8117414157133615939724) (lf 1008906378532012056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 105015977410608) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 1062939679261130788) (lf 16040943787) (lf 16040943787)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 113262180548666) (lf 22542605918217) (lf 22542605918217)) (node (lf 16309248211) (lf 15571083368) (lf 16309248211) (lf 16309248211)) (node (lf 2023639) (lf 990900775847247920) (lf 2023639) (lf 2023639))) (node (node (lf 26939175854093) (lf 12886237248) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416572945) (lf 122604673695752) (lf 35737416572945) (lf 35737416572945)) (node (lf 1567320846489067610) (lf 9127264264) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056431) (lf 7969939303522319876164) (lf 2056431) (lf 2056431))) (node (node (lf 48932092846089) (lf 6420223621556246741008) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001260109995) (lf 105014366699556) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 1044912087149379596) (lf 7047258181) (lf 7047258181)) (lf 3522847)) (node (node (lf 1269911) (lf 7600815248872875294748) (lf 1269911) (lf 1269911)) (node (lf 7047012421) (lf 860290894866645042) (lf 7047012421) (lf 7047012421)) (node (lf 139104396091621) (lf 127554355527716) (lf 139104396091621) (lf 139104396091621)) (lf 3539279)))) (node (node (node (node (lf 286739) (lf 3342685) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 95668786282536) (lf 10805813393) (lf 10805813393)) (node (lf 14698537163) (lf 12818743352) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 115459861659686) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 92368641532038) (lf 107215269134360) (lf 92368641532038) (lf 92368641532038)) (node (lf 128104447402121) (lf 131956025983066) (lf 128104447402121) (lf 128104447402121)) (node (lf 120960373522580) (lf 666607514862911496) (lf 120960373522580) (lf 120960373522580)) (node (lf 8255135803) (lf 120958225186866) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 1080971124630487086) (lf 5570453523) (lf 5570453523)) (node (lf 12013838485) (lf 105012488208392) (lf 12013838485) (lf 12013838485)) (node (lf 778331) (lf 990866692597579784) (lf 778331) (lf 778331)) (node (lf 2105585) (lf 127557442535506) (lf 2105585) (lf 2105585))) (node (node (lf 14698373275) (lf 981870486713761816) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730652) (lf 1062954526426628132) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257863) (lf 120956211920916) (lf 15638257863) (lf 15638257863)) (lf 3211569))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315073083908046852) (lf 8855256902879259574312) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15906611397) (lf 14966882372) (lf 15906611397) (lf 15906611397)) (node (lf 140753663541480) (lf 120957688315946) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887580933094851559428) (lf 981891931620196380) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1053944579064422562) (lf 8265069186607118663734) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1777753) (lf 8560027915313891016712) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 14764703800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1243008891726479364) (lf 981897981551394894) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 100617327796375) (lf 945860934504169484) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564941984) (lf 91268860657676) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211529)) (node (node (lf 121506572230805) (lf 13825064984) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441922748) (lf 1004410480452206634) (lf 140750441922748) (lf 140750441922748)) (node (lf 16175145129) (lf 11006246948) (lf 16175145129) (lf 16175145129)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3309941) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 123156980039726) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071978770998050958) (lf 14093533247) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1675407238955417700) (lf 1062952873400696880) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9731956875) (lf 963877533915988008) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 9298239996915272777818) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139083) (lf 9127198728) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060608667254972) (lf 972880881390387260) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 12282159239) (lf 1135030264486920288) (lf 12282159239) (lf 12282159239)) (node (lf 33539064422427) (lf 891817739512496148) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990887) (lf 8117477196528920117260) (lf 1990887) (lf 1990887)) (lf 3424537)) (node (node (lf 270359) (lf 963883575726948376) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 516144) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 107763145932836) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128487) (lf 138550948364346) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410953375891) (lf 1564788) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 13556596784) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035244966473436872716) (lf 13826023502) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 11215908654132681310224) (lf 105012487716872) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101305051) (lf 7969840191345168711688) (lf 15101305051) (lf 15101305051)) (node (lf 2023647) (lf 120959567364166) (lf 2023647) (lf 2023647))) (node (node (lf 84628054252200188107210760) (lf 95667175669776) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150619963546) (lf 860290893927120932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 8707601874500905631764) (lf 7315693605) (lf 7315693605)) (lf 3260709)) (node (node (lf 1237135) (lf 102265050841116) (lf 1237135) (lf 1237135)) (node (lf 7047012361) (lf 12819251250) (lf 7047012361) (lf 7047012361)) (node (lf 1135039063399416036) (lf 8707854084876131860516) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293523)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 113260972589096) (lf 15100813457) (lf 15100813457)) (node (lf 14698504331) (lf 12617244732) (lf 14698504331) (lf 14698504331)) (node (lf 70926084186161) (lf 129753513033766) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5033271307) (lf 123156241842200) (lf 5033271307) (lf 5033271307)) (node (lf 1044928033423917192) (lf 138554572243056) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 103366625961301253300994070) (lf 7969660047360073564168) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980598971) (lf 972880879511109688) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 963877534855512118) (lf 14161191059) (lf 14161191059)) (node (lf 12617924756) (lf 1004392886252634124) (lf 12617924756) (lf 12617924756)) (node (lf 1827035) (lf 81373255860236) (lf 1827035) (lf 1827035)) (node (lf 17248952513) (lf 127557845188696) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129237069845) (lf 11274616856) (lf 51129237069845) (lf 51129237069845)) (node (lf 516143) (lf 122606686961702) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 747687701855387684) (lf 16577781959) (lf 16577781959)) (lf 3277107))) (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069256880132) (lf 8265069178910537269288) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129757137682628) (lf 107764958265412) (lf 129757137682628) (lf 129757137682628)) (node (lf 8255348851) (lf 8117540263416377835562) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731940491) (lf 1080971123422527516) (lf 9731940491) (lf 9731940491)) (node (lf 1433647) (lf 8265105220901695832128) (lf 1433647) (lf 1433647)) (node (lf 6510288921) (lf 747672308692598792) (lf 6510288921) (lf 6510288921)) (node (lf 114852675792889672121417788) (lf 107764756545596) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1220755) (lf 981902379597906006) (lf 1220755) (lf 1220755)) (node (lf 1107989974220161174) (lf 122604942688268) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942181) (lf 97865930522636) (lf 942181) (lf 942181)) (lf 3293453)) (node (node (lf 121506840682645) (lf 16107044888) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 945860936517435434) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 1044925280483147812) (lf 7315742763) (lf 7315742763)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 105565330604086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 63228026216531) (lf 14497079384) (lf 63228026216531) (lf 63228026216531)) (node (lf 204517485224036) (lf 945863679390810160) (lf 204517485224036) (lf 204517485224036))) (node (node (lf 11745222795) (lf 11677319203) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664227982) (lf 1004384089891045384) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675162) (lf 1044909887320358920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 108864805060676) (lf 974959) (lf 974959))) (node (node (lf 31337759301653) (lf 9663873040) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558541550600218) (lf 9932890132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 120955675049996) (lf 1925315) (lf 1925315)) (lf 3375389)) (node (node (lf 188431) (lf 1080981565829988376) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 115461539381296) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 8707755005684329529380) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162443))) (node (node (node (lf 1122313) (lf 878297594512916496) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 123158187999296) (lf 31339370061861) (lf 31339370061861)) (node (lf 14564352197) (lf 115461539659858) (lf 14564352197) (lf 14564352197)) (node (lf 17248887001) (lf 15570108464) (lf 17248887001) (lf 17248887001))) (node (node (lf 88520417976457) (lf 15033983072) (lf 88520417976457) (lf 88520417976457)) (node (lf 11289920815357025861650) (lf 882810539452432392) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832853149) (lf 108860778528776) (lf 14832853149) (lf 14832853149)) (node (lf 9445859000902036996286) (lf 115462277578826) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946378251) (lf 113259361976336) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311931) (lf 1004411579561197604) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906709733) (lf 9932505108) (lf 15906709733) (lf 15906709733)) (lf 3211559)) (node (node (lf 8191210140627507527822) (lf 119857237147676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047159817) (lf 122607492825138) (lf 7047159817) (lf 7047159817)) (node (lf 7584210991) (lf 882796790993518630) (lf 7584210991) (lf 7584210991)) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 131952670539816) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 1062954528037240892) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323242032) (lf 11408900138) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11476770955) (lf 10469269532) (lf 11476770955) (lf 11476770955)) (node (lf 10994520702000933650442) (lf 7600923345159537033262) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 135804250415303) (lf 738665108900970504) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 990899676335603768) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 1080971125167358006) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 860290892316508172) (lf 31339772796967) (lf 31339772796967)) (node (lf 12986944728738600517664) (lf 738667307924226060) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227907) (lf 129757136912476) (lf 3227907) (lf 3227907))) (node (node (lf 51129237020685) (lf 963862685005709336) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 12819152934) (lf 1564847) (lf 1564847)) (node (lf 7584161893) (lf 8560036937906308562980) (lf 7584161893) (lf 7584161893)) (lf 3424567))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 8855446054063609479208) (lf 1368103) (lf 1368103)) (node (lf 129757137633420) (lf 14966898758) (lf 129757137633420) (lf 129757137633420)) (node (lf 7718199347) (lf 103358120001584) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279629) (lf 11275624488) (lf 10537279629) (lf 10537279629)) (node (lf 25841409253391) (lf 8265123242996786741326) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843417) (lf 8117315064743311228936) (lf 1843417) (lf 1843417)) (node (lf 141304224653533) (lf 118759872987196) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237015) (lf 1008926176385433690) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 860280997248581652) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 76973599031308) (lf 942187) (lf 942187)) (lf 3457297)) (node (node (lf 121508719730829) (lf 963865983540641816) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 105014769909802) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 891802890870915108) (lf 16846266603) (lf 16846266603)) (lf 3473729))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512453668770955282) (lf 14764728412) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986798647) (lf 1062957271447273520) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892968591) (lf 12215148598) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688745) (lf 1004393985495842824) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057755) (lf 8117369107938839773192) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 120959433146436) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 1134986279256260624) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399583387) (lf 105013293514772) (lf 103916399583387) (lf 103916399583387)) (node (lf 8929278100447367282850) (lf 8117513225325939146764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 1319063) (lf 1135026961187029016) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 129755190755376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441600868452) (lf 8707773020082839044132) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3359055))) (node (node (node (lf 2751668233) (lf 963877532305375248) (lf 2751668233) (lf 2751668233)) (node (lf 57728185999397) (lf 119860592590926) (lf 57728185999397) (lf 57728185999397)) (node (lf 14161584277) (lf 5460866824533992112136) (lf 14161584277) (lf 14161584277)) (node (lf 16510681304) (lf 120954064437296) (lf 16510681304) (lf 16510681304))) (node (node (lf 87970662170764) (lf 16107724912) (lf 87970662170764) (lf 87970662170764)) (node (lf 12550824083) (lf 909832137216704520) (lf 12550824083) (lf 12550824083)) (node (lf 15101304989) (lf 115457848393736) (lf 15101304989) (lf 15101304989)) (node (lf 8658067521) (lf 129755928952906) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 131951059927056) (lf 10537361555) (lf 10537361555)) (node (lf 12953559227) (lf 11006631972) (lf 12953559227) (lf 12953559227)) (node (lf 15906676901) (lf 9932570644) (lf 15906676901) (lf 15906676901)) (lf 3162411)) (node (node (lf 4362346525) (lf 8855256896282189807644) (lf 4362346525) (lf 4362346525)) (node (lf 1477237858288320520) (lf 122608834625592) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16175194343) (lf 882796790993584166) (lf 16175194343) (lf 16175194343)) (lf 3391835))))) (node (node (node (node (node (lf 90119) (lf 3244381) (lf 90119) (lf 90119)) (node (lf 4362346513) (lf 8855419025868775440412) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 120959097602104) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 8707709970787567370278) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174032212100) (lf 1335320) (lf 79174032212100) (lf 79174032212100)) (node (lf 57728185999369) (lf 131955757547606) (lf 57728185999369) (lf 57728185999369)) (node (lf 120960776290500) (lf 8117197971152999383048) (lf 120960776290500) (lf 120960776290500)) (node (lf 8389615723) (lf 108863597101106) (lf 8389615723) (lf 8389615723))) (node (node (lf 1812111379) (lf 927848737299611694) (lf 1812111379) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 1004418174752014344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353181) (lf 9127755784) (lf 16980353181) (lf 16980353181)) (node (lf 17249050865) (lf 1044946172009840714) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 10469212184) (lf 14698111123) (lf 14698111123)) (node (lf 12953559197) (lf 1004421475165995044) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 111060607123476) (lf 6912794663) (lf 6912794663)) (lf 3457327))) (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 8855220874082240544808) (lf 1400995) (lf 1400995)) (node (lf 15906611403) (lf 13153894463) (lf 15906611403) (lf 15906611403)) (node (lf 1153054011731837160) (lf 108863060230186) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7453250302387237781643) (lf 878301993364799516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167055019) (lf 8855446057362144362542) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798002144061571222) (lf 7748371176069194350600) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727731888189) (lf 13556596792) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 15944596496389) (lf 1008913531800387648) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 12818939916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1153045214564942040) (lf 8117306059743079727116) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3350935)) (node (node (lf 85837127663781805736280076) (lf 12214255640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288176160) (lf 105014769418282) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15638257833) (lf 90163711967268) (lf 15638257833) (lf 15638257833)) (lf 3277113))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 113261375242286) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813078204559) (lf 14966931530) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 127550328602672) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 878304193193394216) (lf 3154255887) (lf 3154255887)) (node (lf 96218744414351) (lf 8855446079352376918102) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 882780298319101960) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910140) (lf 8117513251714218213436) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5838921751) (lf 1080987066810892384) (lf 5838921751) (lf 5838921751)) (node (lf 1405158271937216536) (lf 860290892853379092) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1876163) (lf 108861046964236) (lf 1876163) (lf 1876163)) (lf 3293461)) (node (node (lf 8117414155484147122316) (lf 963875879145439256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459221259480481796) (lf 107764957872176) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 103365099356196) (lf 16846250187) (lf 16846250187)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 117660227125306) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698569875) (lf 15839256684) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 1044943972181000240) (lf 2023607) (lf 2023607))) (node (node (lf 26939175837705) (lf 12885450816) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446953) (lf 860285394489851912) (lf 62126769446953) (lf 62126769446953)) (node (lf 1567305453124927516) (lf 972852292208754696) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2056415) (lf 972885279436898372) (lf 2056415) (lf 2056415))) (node (node (lf 84628054144109948558278664) (lf 6715371526736136437776) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 7010609527555859234970) (lf 122606552743972) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258149) (lf 738671705970737172) (lf 7047258149) (lf 7047258149)) (lf 3178789)) (node (node (lf 1269903) (lf 7895963154052764991516) (lf 1269903) (lf 1269903)) (node (lf 4765294601) (lf 882810542271004722) (lf 4765294601) (lf 4765294601)) (node (lf 16175177957) (lf 129753378816036) (lf 16175177957) (lf 16175177957)) (lf 3162451)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 100066832859176) (lf 12953329821) (lf 12953329821)) (node (lf 15772278987) (lf 14966227000) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 118758396592166) (lf 1974385) (lf 1974385))) (node (node (lf 92368641532036) (lf 113262784528408) (lf 92368641532036) (lf 92368641532036)) (node (lf 128104447385737) (lf 138553095848026) (lf 128104447385737) (lf 128104447385737)) (node (lf 120960776175764) (lf 6936642379230459625480) (lf 120960776175764) (lf 120960776175764)) (node (lf 16980599027) (lf 127555295051826) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 1135014320159031342) (lf 10134659219) (lf 10134659219)) (node (lf 12684927125) (lf 122604674252808) (lf 12684927125) (lf 12684927125)) (node (lf 778327) (lf 6051198665889813790732) (lf 778327) (lf 778327)) (node (lf 2105569) (lf 129756465823826) (lf 2105569) (lf 2105569))) (node (node (lf 8043618171440365453450) (lf 1008892084880637976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 1062972118612672548) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 127553281785876) (lf 15638257831) (lf 15638257831)) (lf 3244337))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 1315106069458231330) (lf 7600923341861002149928) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 14832672909) (lf 1004418178778546244) (lf 14832672909) (lf 14832672909)) (node (lf 140753663525096) (lf 127554758180906) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1206973497100812292) (lf 1008895937198424092) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1053937981793255562) (lf 8265105215404137693238) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6510288983) (lf 8707601867903835865096) (lf 6510288983) (lf 6510288983)) (node (lf 68727329235005) (lf 15570108472) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1243008891927830532) (lf 1008919579315667022) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 135801968418983) (lf 1062954524816015372) (lf 135801968418983) (lf 135801968418983)) (node (lf 1153045214564909216) (lf 765688910251900940) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293449)) (node (node (lf 103914386186381) (lf 14362001432) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151776) (lf 891817740988891178) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1080992019110461608) (lf 945846087204601892) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506491))) (node (node (node (lf 11074117765) (lf 3342709) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 131953073193006) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998018190) (lf 14094426194) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 204517485224050) (lf 103361878130736) (lf 204517485224050) (lf 204517485224050))) (node (node (lf 9731956871) (lf 1008913530189774888) (lf 9731956871) (lf 9731956871)) (node (lf 855780147877691534) (lf 9298240000213807661152) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410684874907) (lf 945830694041813000) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 8560280145480326545468) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 1135039060579942512) (lf 14429642887) (lf 14429642887)) (node (lf 94902964506261946789871642) (lf 1004411578487455764) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892547) (lf 909804098328018956) (lf 1892547) (lf 1892547)) (lf 3473689)) (node (node (lf 270351) (lf 1008919572671741976) (lf 270351) (lf 270351)) (node (lf 5839118407) (lf 1564720) (lf 5839118407) (lf 5839118407)) (node (lf 1941613) (lf 7969876235535350530084) (lf 1941613) (lf 1941613)) (lf 3375433))) (node (node (node (lf 13355901063) (lf 878294295977984016) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 113262583201856) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092909203) (lf 950367) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 14093533232) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035244966473436872712) (lf 14362894422) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 11216124835161333628944) (lf 122604673761288) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 123709890977949) (lf 7305793433487435923464) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 127556637229126) (lf 2023615) (lf 2023615))) (node (node (lf 84628054252200188107194376) (lf 100065222246416) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 882810541331480612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 91269397528596) (lf 7852564549) (lf 7852564549)) (lf 3309861)) (node (node (lf 1826967) (lf 105563585773596) (lf 1826967) (lf 1826967)) (node (lf 7047159877) (lf 11946156082) (lf 7047159877) (lf 7047159877)) (node (lf 1957999) (lf 8707908128071660404772) (lf 1957999) (lf 1957999)) (lf 3342675)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 117659019165736) (lf 15101075617) (lf 15101075617)) (node (lf 15772246155) (lf 945860937725395004) (lf 15772246155) (lf 15772246155)) (node (lf 13577380161132323242088) (lf 11141021734) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 123158389325848) (lf 5033517067) (lf 5033517067)) (node (lf 127554691580040) (lf 7600878309163263246382) (lf 127554691580040) (lf 127554691580040)) (node (lf 103367511432038939215151126) (lf 8117233999950018412552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 891820483057057848) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 981891933365026870) (lf 12013723795) (lf 12013723795)) (node (lf 11946721428) (lf 860280996711710732) (lf 11946721428) (lf 11946721428)) (node (lf 1827031) (lf 7748299120674179547148) (lf 1827031) (lf 1827031)) (node (lf 17248821441) (lf 129756868477016) (lf 17248821441) (lf 17248821441))) (node (node (lf 51129237069837) (lf 783718697226534936) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581247) (lf 122606687027238) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 7453232293481722200100) (lf 16577781927) (lf 16577781927)) (lf 3309875))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 11342749829) (lf 9298086847040151207976) (lf 11342749829) (lf 11342749829)) (node (lf 120959836651660) (lf 122608700784708) (lf 120959836651660) (lf 120959836651660)) (node (lf 7852679251) (lf 8560280135584721895466) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 1134996726765027356) (lf 10537246859) (lf 10537246859)) (node (lf 26941189349415) (lf 8855446067257749012544) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101272279) (lf 7231871349203642138632) (lf 15101272279) (lf 15101272279)) (node (lf 139105067180253) (lf 108864268189756) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537312389) (lf 1008923977362178134) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974220062870) (lf 860277698713649172) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 827459) (lf 9395699724) (lf 827459) (lf 827459)) (lf 3326221)) (node (node (lf 103914654638221) (lf 16912449560) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 990896932791222314) (lf 581699) (lf 581699)) (node (lf 8255266859) (lf 90167738499108) (lf 8255266859) (lf 8255266859)) (lf 3375425))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 113261912113206) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12470512453668972421186) (lf 14496292952) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 972885277557686320) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 11678277678) (lf 13892706443) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 860277697908342792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029609626) (lf 1062924286098276360) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 111063828348996) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48929945346069) (lf 783705503086870544) (lf 48929945346069) (lf 48929945346069)) (node (lf 94905178124557991190806554) (lf 14966489108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925283) (lf 127552744914956) (lf 1925283) (lf 1925283)) (lf 3391773)) (node (node (lf 516119) (lf 1135024762163740696) (lf 516119) (lf 516119)) (node (lf 118211393151111) (lf 122609640030256) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639371844329750628) (lf 111061680865316) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 878301992559493136) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 131954281152576) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564352149) (lf 122609640308818) (lf 14564352149) (lf 14564352149)) (node (lf 140753999036632) (lf 15838576688) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 720655664502898824) (lf 16107044899) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550856883) (lf 1004410478170505224) (lf 12550856883) (lf 12550856883)) (node (lf 16980353243) (lf 111059801817096) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 118760812511306) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 117657408552976) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 909832139095752740) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 972858889278455828) (lf 15638241477) (lf 15638241477)) (lf 3227943)) (node (node (lf 1318945) (lf 123155772080156) (lf 1318945) (lf 1318945)) (node (lf 1477237858288320580) (lf 105015977410616) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 7449927727) (lf 11140464678) (lf 7449927727) (lf 7449927727)) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 138549740404776) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 105015977869372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209264) (lf 882798990016839722) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13624254603) (lf 10940022812) (lf 13624254603) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 8265006131814288850990) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311441649815) (lf 738665109437841416) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 909835981346619448) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 963877535123947578) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508531) (lf 882810539720867852) (lf 65424767508531) (lf 65424767508531)) (node (lf 106390194929471084095537184) (lf 738667308461096972) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260675) (lf 14764900444) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569877) (lf 1008898681950502936) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 1004418176765280294) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 8707610890496253411364) (lf 7584161833) (lf 7584161833)) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 9298167911833444024360) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 1004418178912763974) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 107756703383600) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 11274838056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122169894) (lf 9298140911126400680014) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794139) (lf 8560036922513145774088) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 120958896275516) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910035) (lf 1080983768276009050) (lf 1677910035) (lf 1677910035)) (node (lf 31339772715033) (lf 1004396185324437524) (lf 31339772715033) (lf 31339772715033)) (node (lf 106994141370981130044981282) (lf 103363488743436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490065)) (node (node (lf 6936696433977169445004) (lf 1008901980485435416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 122606955954218) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 11006312484) (lf 15906726091) (lf 15906726091)) (lf 3506497))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 14967079004) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 107759924707376) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 13087719478) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737416622097) (lf 860280996443275272) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332555816989) (lf 846751500763332616) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 127556503011396) (lf 2105567) (lf 2105567))) (node (node (lf 48929945329673) (lf 85771570872336) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001394393259) (lf 122605479559188) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 945832895347048460) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 1319055) (lf 1080987063388209176) (lf 1319055) (lf 1319055)) (node (lf 1035945575395639430) (lf 12818743344) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091627) (lf 115459727441956) (lf 139104396091627) (lf 139104396091627)) (lf 3440975))) (node (node (node (lf 79790579942186610048679940) (lf 981891930814890000) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 123159127523406) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832836805) (lf 6051162634893771505672) (lf 14832836805) (lf 14832836805)) (node (lf 140753999036632) (lf 129750157590576) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 87970662170760) (lf 16913031292) (lf 87970662170760) (lf 87970662170760)) (node (lf 16308986035) (lf 1004413776705437704) (lf 16308986035) (lf 16308986035)) (node (lf 16980386013) (lf 118756383326216) (lf 16980386013) (lf 16980386013)) (node (lf 8657969249) (lf 13556940874) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361547) (lf 138548129792016) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472891) (lf 14966620196) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369543845) (lf 103364025614356) (lf 15369543845) (lf 15369543845)) (lf 3195179)) (node (node (lf 6509830173) (lf 8265006121918684200988) (lf 6509830173) (lf 6509830173)) (node (lf 1477237858288304136) (lf 1564728) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 16175194319) (lf 11140530214) (lf 16175194319) (lf 16175194319)) (lf 3473755))))) (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 6509830161) (lf 8855446047466539712540) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 129755190755384) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 107763280150566) (lf 16040911023) (lf 16040911023))) (node (node (lf 756683911430455428) (lf 1597464) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92919941079177) (lf 138552827412566) (lf 92919941079177) (lf 92919941079177)) (node (lf 120960776290452) (lf 630578722407284744) (lf 120960776290452) (lf 120960776290452)) (node (lf 8389615707) (lf 115460666966066) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 981891932828155950) (lf 3422724115) (lf 3422724115)) (node (lf 12685041829) (lf 1062954524547579912) (lf 12685041829) (lf 12685041829)) (node (lf 1826911) (lf 8117540244724680163336) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 118761349382226) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627467) (lf 864776894657298456) (lf 12550627467) (lf 12550627467)) (node (lf 16980123837) (lf 990896932388569124) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 115458653700116) (lf 16040927463) (lf 16040927463)) (lf 3506479))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 7084369471799921393704) (lf 1466531) (lf 1466531)) (node (lf 14832722061) (lf 13154902084) (lf 14832722061) (lf 14832722061)) (node (lf 132507124990184) (lf 111062083518506) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1155085) (lf 927848736091652124) (lf 1155085) (lf 1155085)) (node (lf 129205167022219) (lf 9297996782744185028662) (lf 129205167022219) (lf 129205167022219)) (node (lf 9076798002144061472918) (lf 7969732104954111623176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889558109) (lf 14093533240) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1243008891927830546) (lf 1080969474624847936) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 93696104730989123407757334) (lf 9396019212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1013431976714764448) (lf 8560027917512914272268) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3449251)) (node (node (lf 85837127663781805736230924) (lf 12482723864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268019740704) (lf 860290894329774122) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175145189) (lf 882795691481890852) (lf 16175145189) (lf 16175145189)) (lf 3326265))) (node (node (node (lf 11074084997) (lf 3228021) (lf 11074084997) (lf 11074084997)) (node (lf 96218610196615) (lf 117659421818926) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978770998051014) (lf 1062972121162809418) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1126035163082014898) (lf 12616958000) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5301739535) (lf 878307491728326696) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971431) (lf 9298167937122211463254) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 891787497708060680) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 8117540273311982485564) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12282159251) (lf 1080987068958376032) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 882810540257738772) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 111060070252556) (lf 1876131) (lf 1876131)) (lf 3326229)) (node (node (lf 8117414157133615890572) (lf 1008911876090232856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1876165) (lf 122608700391472) (lf 1876165) (lf 1876165)) (node (lf 16846250155) (lf 7969840206738331500580) (lf 16846250155) (lf 16846250155)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 123158389325859) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061863) (lf 123157785346106) (lf 31339370061863) (lf 31339370061863)) (node (lf 16309182611) (lf 15838576735) (lf 16309182611) (lf 16309182611)) (node (lf 16577880279) (lf 1062958370958917680) (lf 16577880279) (lf 16577880279))) (node (node (lf 26940249612301) (lf 13087801408) (lf 26940249612301) (lf 26940249612301)) (node (lf 62125695639569) (lf 801715506838388744) (lf 62125695639569) (lf 62125695639569)) (node (lf 1567320846287716380) (lf 1044909887320424456) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056383) (lf 115462009143366) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107210772) (lf 7084306408210998558736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029098) (lf 105014366765092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 7453223277486374420500) (lf 7852630117) (lf 7852630117)) (lf 3195173)) (node (node (lf 1564827) (lf 95667980976156) (lf 1564827) (lf 1564827)) (node (lf 7047159879) (lf 1004410480989077554) (lf 7047159879) (lf 7047159879)) (node (lf 16980517101) (lf 11006804004) (lf 16980517101) (lf 16980517101)) (lf 3227987)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 102265856147496) (lf 15100813469) (lf 15100813469)) (node (lf 13893197963) (lf 882810542942093372) (lf 13893197963) (lf 13893197963)) (node (lf 62129856913457) (lf 120957419880486) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1138699) (lf 117658683621400) (lf 1138699) (lf 1138699)) (node (lf 92919873962120) (lf 131956428636256) (lf 92919873962120) (lf 92919873962120)) (node (lf 1761367) (lf 7453151213295266594824) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 11946328114) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 878304194132918326) (lf 10403094675) (lf 10403094675)) (node (lf 103366039732372) (lf 860268902083624972) (lf 103366039732372) (lf 103366039732372)) (node (lf 778319) (lf 7231790286609372577804) (lf 778319) (lf 778319)) (node (lf 2105537) (lf 14093811794) (lf 2105537) (lf 2105537))) (node (node (lf 1286173) (lf 1080949679992307736) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 105014367256612) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 129752305074196) (lf 16040911047) (lf 16040911047)) (lf 3162419))) (node (node (node (lf 872488965) (lf 3260781) (lf 872488965) (lf 872488965)) (node (lf 10773348921001831055364) (lf 8265006128515753967656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906414733) (lf 1062957277017636932) (lf 15906414733) (lf 15906414733)) (node (lf 1990771) (lf 129753781469226) (lf 1990771) (lf 1990771))) (node (node (lf 1206980094170578948) (lf 1008913529384468508) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1053944578863022218) (lf 8855419040162426601526) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53332287348761) (lf 6272640657369000624136) (lf 53332287348761) (lf 53332287348761)) (node (lf 68726792364093) (lf 15838576696) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537312403) (lf 1080977173353726030) (lf 10537312403) (lf 10537312403)) (node (lf 855784546461073558) (lf 1062972117002059788) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 843877) (lf 882782497342357516) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 121508719730843) (lf 14630469656) (lf 121508719730843) (lf 121508719730843)) (node (lf 140750441922720) (lf 12819185706) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925227) (lf 972867685371478052) (lf 1925227) (lf 1925227)) (lf 3522875))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 138550143057966) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 14093639762) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 204517015437412) (lf 891820483057057840) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 11745239183) (lf 1080971124227833896) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260774) (lf 860264503768612872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675210) (lf 972852292208689160) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 990895279899902012) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 702640708586242064) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 1004413777510744084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892515) (lf 115458116829196) (lf 1892515) (lf 1892515)) (lf 3490073)) (node (node (lf 221207) (lf 1080977167783411736) (lf 221207) (lf 221207)) (node (lf 5302181895) (lf 778288) (lf 5302181895) (lf 5302181895)) (node (lf 68727060930667) (lf 108862657576996) (lf 68727060930667) (lf 68727060930667)) (lf 3424585))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 117660629778496) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056095482002) (lf 1826932) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 14496235568) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035244966473436856328) (lf 14631329882) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1466419) (lf 860290892048072712) (lf 1466419) (lf 1466419)) (node (lf 1810651) (lf 107761266884616) (lf 1810651) (lf 1810651)) (node (lf 1958111) (lf 129755660517446) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 102264245534736) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1004410480049553444) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 93468420816916) (lf 7852564517) (lf 7852564517)) (lf 3326245)) (node (node (lf 1564815) (lf 113260167282716) (lf 1564815) (lf 1564815)) (node (lf 5973254153) (lf 945860937054306354) (lf 5973254153) (lf 5973254153)) (node (lf 7584211051) (lf 1062939679798427684) (lf 7584211051) (lf 7584211051)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 1008911880453062800) (lf 119858042454056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314800843) (lf 990896933999181884) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991999184944) (lf 8117540261217354580006) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9597722763) (lf 131952334995480) (lf 9597722763) (lf 9597722763)) (node (lf 127554691563656) (lf 8264961095818015064110) (lf 127554691563656) (lf 127554691563656)) (node (lf 103367511432038939215052822) (lf 8707529810309797806088) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 13153894456) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 1008913531129298998) (lf 14161207443) (lf 14161207443)) (node (lf 12617810068) (lf 105012756086796) (lf 12617810068) (lf 12617810068)) (node (lf 1827023) (lf 8117234002149041668108) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 14496464984) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521685) (lf 864783491727163416) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564859) (lf 1004410480183771174) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 91270471270436) (lf 15503777959) (lf 15503777959)) (lf 3326259))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 15369314469) (lf 8265105207707556298792) (lf 15369314469) (lf 15369314469)) (node (lf 129755929673868) (lf 13289119814) (lf 129755929673868) (lf 129755929673868)) (node (lf 7852679219) (lf 882803388063301680) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720901) (lf 1135014318951071772) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189349391) (lf 9298239982621621616704) (lf 26941189349391) (lf 26941189349391)) (node (lf 1777879) (lf 7305658325498614562824) (lf 1777879) (lf 1777879)) (node (lf 139105067180221) (lf 8707755018878469062716) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1286293) (lf 1080981571400237142) (lf 1286293) (lf 1286293)) (node (lf 9076653868811560468630) (lf 1004392886789505044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 945832893065134092) (lf 876647) (lf 876647)) (lf 3375377)) (node (node (lf 103914386137229) (lf 819750793317302296) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 1044940128319766570) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 97867541135396) (lf 7181262891) (lf 7181262891)) (lf 3408193))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 117659958689846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12470404365078690807826) (lf 14967046232) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896983) (lf 990899676335603760) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222791) (lf 11677491246) (lf 11745222791) (lf 11745222791)) (node (lf 35737416622121) (lf 1004392885984198664) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956382669815962) (lf 74774575710216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 115461874925636) (lf 2105595) (lf 2105595))) (node (node (lf 31337759301641) (lf 864770297587499024) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916399648939) (lf 1004418175557320724) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 129751768203276) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 86441664369572614215221262) (lf 1008926169741606936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 120959097602096) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639378441600868458) (lf 7748542328248197529636) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3260747))) (node (node (node (lf 1677860873) (lf 878307490117713936) (lf 1677860873) (lf 1677860873)) (node (lf 57727649128485) (lf 138551351017536) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832787653) (lf 129755190820972) (lf 14832787653) (lf 14832787653)) (node (lf 17181884648) (lf 950320) (lf 17181884648) (lf 17181884648))) (node (node (lf 720655664502898824) (lf 16107462768) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12282388627) (lf 891817738707189768) (lf 12282388627) (lf 12282388627)) (node (lf 1843421) (lf 8117477194329896861704) (lf 1843421) (lf 1843421)) (node (lf 8658067569) (lf 120959835799626) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 119856431841296) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 1004413778584485924) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241445) (lf 97866467393556) (lf 15638241445) (lf 15638241445)) (lf 3260711)) (node (node (lf 2214830105) (lf 131951865233436) (lf 2214830105) (lf 2214830105)) (node (lf 1477229060987322376) (lf 107764957872184) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 7449731119) (lf 972868784883105830) (lf 7449731119) (lf 7449731119)) (lf 3539287)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 6715398561528040243240) (lf 417827) (lf 417827)) (node (lf 14832722117) (lf 1004411581708681284) (lf 14832722117) (lf 14832722117)) (node (lf 13577380161132188991536) (lf 11408965674) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 11476787339) (lf 10469531676) (lf 11476787339) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 8855301942174068244526) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 118211661586583) (lf 7305649318299359805448) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 13288128568) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 1008908582051905594) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1004410478438940684) (lf 31339772698647) (lf 31339772698647)) (node (lf 12987084341976450695200) (lf 7453223273088327909388) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 15570206824) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569869) (lf 1080956277062172696) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222010417) (lf 122606687518758) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282160193960349040680) (lf 765702099828031524) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3506545) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952419553314) (lf 100067235512366) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12322920488879339946054) (lf 122608835002438) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880243) (lf 108856349229104) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 9298167932724164952142) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398278219) (lf 765686706665242632) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224522429) (lf 127555966140476) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1677910023) (lf 1080983770423492698) (lf 1677910023) (lf 1677910023)) (node (lf 35737953443865) (lf 105013292957716) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 7969840193544191967244) (lf 1892581) (lf 1892581)) (lf 3522833)) (node (node (lf 8117288054694580748428) (lf 1080959575597105176) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 105015306240048) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 972867685371543588) (lf 15906726059) (lf 15906726059)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 138550679928886) (lf 26940786663461) (lf 26940786663461)) (node (lf 16309215443) (lf 15570821224) (lf 16309215443) (lf 16309215443)) (node (lf 2023667) (lf 13288128560) (lf 2023667) (lf 2023667))) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 1004396184519131144) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725718605853) (lf 882780298319167496) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 129755526299716) (lf 2105535) (lf 2105535))) (node (node (lf 48932092846101) (lf 7084252365015470014480) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001394393243) (lf 1004393987374891044) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315726437) (lf 8560280119092047478796) (lf 7315726437) (lf 7315726437)) (lf 3473695)) (node (node (lf 1564833) (lf 1135030259721961496) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 14966226992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177963) (lf 118758262374436) (lf 16175177963) (lf 16175177963)) (lf 3457359))) (node (node (node (lf 92918464454791) (lf 1080971122617221136) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061833) (lf 131955220676686) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832836757) (lf 76974940848136) (lf 14832836757) (lf 14832836757)) (node (lf 17181769944) (lf 11945836594) (lf 17181769944) (lf 17181769944))) (node (node (lf 87970662154376) (lf 878301994572759086) (lf 87970662154376) (lf 87970662154376)) (node (lf 16308920467) (lf 12818907144) (lf 16308920467) (lf 16308920467)) (node (lf 2072797) (lf 120955406614536) (lf 2072797) (lf 2072797)) (node (lf 8657969217) (lf 8117513259410799607882) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 7084333429808762830864) (lf 12550643867) (lf 12550643867)) (node (lf 12685107357) (lf 945860936114782244) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 7969840197942238478356) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 2214797329) (lf 9298086840443081441308) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 1826872) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 1044926379994841126) (lf 16175194287) (lf 16175194287)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p29238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143424b443f8a1e10fa221c50f0885100e1db8402880f0edc2034401876e100222dc3b908b51476284851c8a37142428d4ff784123fda7f9c2891fe53fb61cb8fec9e97144c7a543af842a0eba7eec2231fb93f961128fe492430e5c4905011840e3eb27c1c7011f053f062db8fc0a01f08447d84fa18c8a3e827b0c3b31ec13d962b58f649eff0e3c7bf44638a26118a7a6c39b1e990b3e1cd82ce85ab0e6c16a444f8a2e113a154c22505510ab611282ac8557089415544cf8a26133a20ec3bf0839112628b8448888f145c223444d8a2e1132198c39906610cd61cc8334866f0e6419b436d872e0db21b3c39706cd0d961cb836484b3088c12c42558446095212dc22304b50abe11282ae88df0f0423742538446094a1eec3bd07b912a628a84a8894f145425344a58a2a1292197c399065d0cce1cc8332860b089c18242b1844a0ac21efc3bd07bd0f6e1de83da87af0ef41eb43d9877a0f62250c5150941128e28a84a287570e541d543a9872a0ea2294c5110a51135e28984d689a7144c26944d18a26134226ac51309a9149e28885268a4b1444292452b8a2214aa800c3bd200140362bd8f9a9f9f08947e74f5b8a2a3d6a7b3c3991ecd402e2ff862aa013059c803c8130e9721443a5475d8eba075a3fac8190fe91e6e428879aa00b193c3e4884aa00708341d645e38e8a212a2eec5dd0bc6156a165c6f3059607ca800c06f0b2e0f7a7ffc2270d261a341824ffd81ae034c0154ffb802e151411c4ff98a9a007c12b4ff78a121c0428e4ff58736033c7a64ff3844216347cf800f04b13fc60ba81a29fdf07f440d81a30eb31f043ac4fe784123f9a7f6c69306cd148628485209fd717ec2fc855a9f6f15f47db4fe98db21b843614fe78a121c0428e8f8707493f961df85c90ab50da61cb83688f031ecc3c04fe3802e007c0414fe19fb63f727efc30500560a8c0c3836a9fbb018c12c4fdb8b2a164437942f1843e0bc2490c69306d11cb6406872c911b2324446833f12413f6602280889faf0cd40a580889fab0ef42c583da9fa7088c2c6825485830314160436b872e0daa7e8c3970d260daa7e7c5c901460aba169c39b05a53f361ca820d07510a6e10e809105353f2e1678fc98c0e180c2ad4fc7843a024414f43af8e2a0eba6b8cd71198605747214fc58dc21b5c33e4f39876e16dc79c8fc09f8700ec1e24fc1843a025414f43c58ad20f123e4c80d0f913efe084803d1eba3ef67a981288e8b20343a24fbb8ade3ee63f288531086193a3a3c7b30e8d3ede02a82389e57165c7954fb58ae616347ca4fb38e2a14aa7d8c0cf01f53ebe37d83a29f5b142437e851e9f5708441d64f3f8ace3cfa7d4c56b0b6608740488f65053a3e9e3bd87649f4b18dc083812905e23e8e07f874092ff3e5438186f28f1f084c7c9452d8e2a14b2394c095053903fe429878e81f303fc0ee80f88e4f0b6c172897e8a5b144410a852c839b14243f787f10e521c9c40787dd0a3e07342214fa1823a11ba192c39106493e7e2bb82389f070e347c14f9d8aee3e6e02682389f131454799802b02f607ca7c2c38d0dfa3e147c487b50f0721843c14f9983be07bc07b4f9790221d5642d87549e8b3d143ed4f958d1e1a342ad4f93819e03f27c8c5c10c1508e6110823884af088c12b4f2b84463caa7c7c3950e1e0eba7c6c395075d3e2e0bb84c49f1317cc11e82c08897145c06d844a88c71a5423184d29f0f1ef440bc819102d3e161c883391f0708241d34f81809604340154f7f8d1605e41a84f7d872e1a6c2fc86f2838f08541d741c5838a07640e34f778a7a3ddc2ec42318aca08c2395c76710aa1caa33fc5ff0c5119ee33f86d90cf53dee41687689ef31aa42ec4f779056214c40e4f758c2217527b9c6a90ca108b610c822c9ecb08647b24f7187660f127b7c5b30ba93db605e81a9036207ca416c84f10593dae0da80f301793da635586508e3f1c7c42486509ecf19bc0a783328467086411947d38fa6214c3e14f65807208ca7b1c019002202127b0c56d007e0f127afc10902553d762b782329eb719bc0a784a49eb307f40eb851d0eb621844074f57877218d4084845a9eab04ac7a9c76b0e8720d43a14f518bfa18a27a7c1dd03b60b4c37483349e9b17fc1694f4b8d22134a046c09b0179022e046800f011518b6288852c8bb719c433986f28baf176c29885d68c4f189c36d862c821f16c42ec410d821e04340f94f498f1e214c421444b8c12112a168c39b05a13d1e4d589a30d97145c304844e8d931b2436b86ca8ef3145c22547258e4a1de27a2c861106d3d0e42987d29e8310bc6f2477b90a61dea79dc5b31e753cfe35585d88f4f1c943d348278f420d0a3f4c71f0fd11c6638c88268f271c7c3c94f3d8faa213c3f347738ee621543c84f3b9056176279cc4050e461dfa79bc30b1ae51f6642a8772859b0e6c16647238e461f623bec77310aa1df23b8c8530ee13cd640a873b907a1cea799c149029a00aa798c14b028e00aa1d6c39507593cbe06282dd01d93cb631485730c553cae0378258874b0e341d24f2980fe0204015487f8446007c2a6825a845f0864117487790fe24a443b82e1120521fe794890b05ba21fa794c2df05d221ca793c06700d607ca792cf251e4e00bc0198d0c9e4f3c94644803918f53c960188037007a31f2791c2090745) (ReplayFast.packedGroup 6 0x26c84fc5bf055940d61c1909e90bb082481a468b8d1605e43d483528827104c0c5885d06d5438e06381f9210e03ae79a80ea82ab081c28480ed0e6e1cec390881502aa1482870c0430179437e22e84a4a1bb016412150c78c12431a86dc07702d543662e382aea1af1a1c35947578eae068a86ac0450109434e22090d18fbe2052098c17b026206fa867c14f094d3f5e28e8fd70d614336237848aa197091c83550538df2414a864cffd05a513461e083bf09a1431e06d82d2864b1974192507588963f3c80a44138826062426a47dda0ea1f72862c1450cba3eba80cd01901d91eb67c686d90db642fa3acc75903491d5e3ab87aca187012c05e50c1871e1ea4390835102760bbc19950bd848a0b3c16686e9217942fe12282d3217b07ac19a50bb8b2e01bc1ee501581b640523bfc7350f950036006877ea12f0e5c84b50b99fae147285bc1e501f942d63a587b9074d42ce2e48778a1631144244504d8d224132815c2092055217615682a90b922172857c7f110250e961d281a50eae1ef2856c80f0a413e260bd817d1e5104fe05b8f88827b04fc09e82f10f261c72855c299214b05d485250a982f605f401550a784760a52852c3752105428e0a0816aa1431cec3af509f82fe3f4284ec521200e05b2419c7351065426e33386f2a13317dc22050978d2e0da431fc63f0de54256106871307590afe2fb82bea1271ef440b8520a12300ec057508f80ca0212846c17506e20692845c3770df60e92844c3750be9421e27090858df2147a841c68906a542062df82aaa0ff1c4c315507d874a1acc41a87b6a0f70ff483cc7d1102941de1458c7ea0eb1fc424b507380ee03b230fc0bf03a2187a810d0210c3541c61038077096641be290900702d53f7e37e8fdf202141b638384fd0a5541ae16682d30c060aba834c76f0f9503be03b84b301de419e79a8520a0cb032422150638d3a135a415c4ad079a197432dc145092d17d63448175071e138437c81fd0a12203c40887a90eaa20d41a983510346069435986b11ed602442d98637020e1754415877b01fe207414e82f10cb617d4410506185d240aa813c5f1204d417e063844307d6187282ec2a5059d416e34b818306060db242ec18b09a91d663ac885ca0b3084c06880fca0af05e43458352a0ab0ab41b650539fbe147a828c58d04ad413e03c80ec81ef079407b44c582ee137c34384c4a09b102c26a504b8ad63d947bd85d8a06307f481850498176082c81d5047881e0292822c40b0895410e0689041817603ea81fc18b0d3a135230fc35305320b4230cc61f0d9e186281ec6ff074940ee06880faa0731cf43de5037819e0b4281ac701074940ce2f486c2a0634044817cf97034940b60679016a0571c041d290299f0e147a813c0c70881409641d861ca04717c41e6844290831efc420452b842614aa810d01b0a41407e3a787bca03b0f341fd501b902e20fa80cc7db0e6d405e2ff82d0a02b1824168501381da1cfc30e4fe18fd21f1a7efc6b31faf20d440843af872a0eba3c0c7810ec53f2e06280ec9f7f08347c64fb580be01840f94fb3801a1d827d7c1d70da91cfe39f88409f4b17f42264f8b808602f400c8082909f1a1c4274f85818e03b27bccda70ada36d27b9c6f909c214727b6c5ff059d1ebe3d7881a9ed71ac42b386b29ebb089c7ef42cb87360b2a7acc04b1ed93d3e2848f589e730e647eb4f2f87363f2a791c2231fc1219610f8fa490c70b947c248618ace3dca42fc5671ef1216e04a8f3885830e4c160472785ce1c9a42cc5111f6521561118fb490a70e347d7485184323efa1e2c3b307891ca62db8728909f142c7c5484983be3d3a0e3c711038d20f601e8f5c84630864118481980863daa406c7030d8d08ae10c822a874f0e341d342bf87260afa14fc21d053d0a8610e82a0853b087414e4409876e10223ffc2051e5d147e284851e864f0e4419342438436090a11fc21b047d090610d8240880b0edc202432987220ca2191c39106450d3e1c7834e85870e4c16142bd87260af2179c21f05e51f061c68f2287470e341d143a1871a0e8222cc3b908b111561dc845488af0ee422b44c58a161312220c50f0881130628584c08eb71f043ad47bf8f821efa3d7c7c10f5d1e7e3e0879e8f131f043c447518f821d4239fc7c10e7d075e40c81d68eaf20643ab47e190321f823d9c8190ffd1cf640c873c8e9f20643a747b18f661ec23b7c7b30edd1cd63d987348f2f1ecc3cb400d901a0032404c80d10111cce40687328fd720343f5483b907a20ea3efc83d0fbd1f4641e87d08f0b20f43c247f190a21fc23e7c8510f9d20d642d88588ff7216c3fd47ab90b61eaa410c86110411c8643087208ff321843fc47ef90c21fba3edc8610fb51ea643087a88f3321843cc4825906a2122403c835100d1e9641a87a4900b213c40247d5909e1f523c6c84f0f191cbe427872e8f4721543d1478b90aa1e2a40ec85310391c5e42987168fcb214c3f246d590ca1b52411c8630da9208642f86d48a7b208429e481f903e14f240ec81d0a791d8e412853c8ec3208c29e41d78ec2075a3afc75f03ad1d6e3b181d68e431d6c0eb400d8e42003238ec71d00191c6e38d800c8e2f1c5c0064355871e0d521a6c38f06990d461c7835086a70e3c1a944c38a16130a24ac50d0929124e2868492892f)) (q (ReplayFast.packedGroup 6 0x7bc40e84210856000c56a85350aca2e6c1cc839b10fe088c0f38afb2266018c024825d045e1d943b68f430e662b3c052802b175e02448a58c41230e16dc0899189080d2bee0018ad50a6a15941cb839b15fe09f48c2822f0eda1ccc2c080ad15f6023c8ce4afb8a6a2e6c8be8bad07d62b7240ec81d184d2bde8998ae0903b14d45cd917d07c630da001c0030aff2b540208c2715aa00e42178b2480072e6c29a8ad50aca15fc899825d045a000c5e6457f95aa00cc29a8b9b22fa15fa001cad50072010429a8769105a20740018afb1659207656a85350aca30bc7ba85b30b623082001c423000515fe5858af68007319400185b11881000e3b4882d0eca2e6c29a8ad5006615fc00185650432207431b8f7518ed2bee2af85b30b622bea585c3eb15fd2c1e2178c648a6b14d462f4afb962a463c5904af380c6435256ac53516f2317c5cd919b22fa2bfc568c3eb186d218e0648862959f45e45cd49b985c20ba44dc453597360e641cd8fd305122de456a8b9b07320e6c7e9825d05160a248be8b4b161615c42b7822b0eda14d45a38ad116b62d0a29acb9b15aa0e641cd8fd3161615bc605856b0ae214d4144828b169608642c6825b00ae45f43b2876d16e231cc5798b070e2e10bc2108acf01262bea585c39917360e6c7e9828905162b545a5825d161608ba5a5c03d23162b42585cb4b17360e641cd8fd305162fbc5854c73820e04248d18ae497df2e6c8be91a717362b545a5876d18160e641cd8fd30512462c8be8b71984e2d6e3a28b7108e62d6c639815b021204a25a5cad507322e6c1cd8fd304ba0a248d2918b045e2b548d2876d0f922fbc5cd917d1ec20f945a54bef8ed6209461386df0dda2fbc23e867897df0e645cd839b1fa62b541448bef062a45742434bef87322e6c1cd858d04b6006c1cb84ab0c9e18bc1828bee95ab0e645cd839b1fa60a2c57f91a915aa15bc1cc8b9b07363f4c12e8033045e2b5401991a1235215bc3b687c91ee2309a8d0cb9b22fa12045b891a497071aa48bb4b71986e0fa46294ad597360e641cd8fd305160a248be8b7115aa46845b6848107d22e0a8d4cb9b07320e6c7e98289171e0e645cd839b1fa6077c14591a903de46bc2168423085e03f41cc839b0b1a096c00c800f1fa60a2c05e81b723562b845eb8bc917b62f0c01991b38d5e45da8d7cbdd07322e6c1cd8fd3051607bc0ef80f52357302c1cc91ab235e0b744a991b1867625b28d7c3990736268c8d6c33b147d46ae1cd8395148625c417085ab14e946a661991a9234b46945cd51a9973645f48d3c3e5186d46961cc839b1fa60a2c57f51a3a2ba31ca8d0c3e515a9467e31a864e98432ea48c78c20a33b16fc15847818b6e1e047e05179872e0e641cd82ab22f20aa28cdc2872265466650582dd1421465e1cb8399232b04441825193904a193a8c8c09b0561160604880ac8aff45f41cc839b0afe160412d806315ed463e1cb839b17e3172405182b097df18dc31a8bf108e62fba8c6c5b70809462e01980311669462662c84bf1899461e62c819b16a146160728bcca307096c2a58304a30315bc117517f8a1e03240eb517d87320e6c8bdc59700de096a8bcc5490032096a8bbc56b046645d67bd810ea2e701042b88f710f961dbc1195171812645928b7c49922db01941ee516b812a16dc203516983760e2a8b3c7c91ee145963b68733015d458e38f876aa2c30e244f6515f86ea29828aec3970732456e08e86450609456641685d8a2af08ac8aad149015920de41b861ca2a70e544d45145872e0e6c8a25151872e0e6c840514f8676453609485e30c9d157e2af8f74a29702440574fc78b663f1a8a4c72f0ed1451e89c822ea28b026c15451438ece1c643b4882d0aca18442ea85378a6e167a8a0c03d02523d4c117513f8b160f7289ec63b0216116289dc2332273193c89bc8250ed544d631b864ea2670e641cd806304a544c61c78689104144be1128223059d190e38585ab0c4918fe321863e8d671a24359512d85fe0c52895c03d045544a6388852aa24f17cc170861ca24b084c388862ca1a71d040945099819242623f9c207018e434c29047df8176082c0e146cf818e1fcc3f787df101e110c36791128e571cac117512383161a7426951218e0619e27ebc6f91fad447e3868678a13b080c03b909ca23b032c066802a841f1c341075039a0720e9a88dc1750d120d4242cc21510b1446637c84db0a3d083e1078528a22f1c04889511583f2203c40a87210e7606440745113840e1482888c65d028a0c9a887c37514d1443627081a49ccb39941f28e58a21709e46d95109a212442c6e082751c89442e141827d1b4944266618ce704ee3272883cf3100560bdc199510586f641aa7c0c09b044a3e02881c2111f1d40be0fe817709ba3d1e817851c839b3d1c4d68985134a26cc4da85f1079a20ac27081cc951b440c54684dd13f1440e26d84e113e544060a784a8a0df080c83750ff89b6264287ec68720a543ee101816a823705040a18a56822f046c08b81f2a1f316741fd50f78092022287ac01100320222879c2111ccf1c4c7c64cd599aa0f9473350f1870e0eaa877c17f06fe06f2876c39702fe07ca875c077214543a612282d4a1670ab430090b2a1cf02ec07c50478c12036c22647b781aa411a192c14506491eae3d587b6a1cb) (ReplayFast.packedGroup 6 0xf48124bbd977a31227d3c63705e12c460848b109eab0b9c0764b89807a3d541174b139626066c5c44b75897e2dd429a483d843220f47d3872896bf145428b8b5ea33706dc861519780c60a1c8c8c0470111463e168825aa31744dc1175189807a04a28c3c27b045d2e5628a851717f640045ca518581360ab2414c06321ed167e32788290b3d2b2e0f881e101f928265658a08a307042c31d8762a2ff067c0574bbd98e62ef2565cacb09ba2b328bec0390aca09dc11742f382160bca8b4c77f015d459e2df82ae96bf2d7c8008b72a143082438083a71f0e3fda833d0a101d91c8e063820720ce03b2005c4bf076e14d43eb87230fd21d84005845a8e3b0edc598810b0e39453e2df85eaa20309ec1184b31897e2cc287fcb3b074541f628281c0a04b18d46108f5e8e3b1fa438e4fbd8dba1bac33b4fa38ada2bba7d0c541055d3dd62d884bf08013da628a851717dd1c7e38f87c698ef02bc3988743025931ce28985171883028c2e4841c968b00fc5a28f609867006405e4c2f8a2a144c6004c27825230862f18650971f0ccc19a82f9049b09342ad49d7971e30844eb84e113b5308626e84df13bd2d165a287ca857f032415f4c1d9802122a60acc15074d306e80d861c8e371cbc38d4c15a04a1eea607c0630111301e15a8240905320944144c0187823e825f7c06507b12ee62f585bd08692ece37d868720f92ebe111822105212eb61c08920971f262c87f898c97171c2c33e4b87820e18dc0948fa305e503de0ec80f696ff01741204b758a76116a5b8c12b0e861cc23cac7eb0f292db61ab82ae8ba71a4426745378a6e174a5b5c09301592d2e0498b4a96c312f422a4b4b8b6210125a3c7ed168b1d1c0944b439f7a3d9258ec66f22012b5612f822e936f1f643b3457f8eda1f24297c0410ae23dc211fc23f16f215c456a423f96f2140c0018be5163a2d1c8a2803d020e2ea45a1852f0afe08fa3b9c56f0c6e08bc17880ff0ec914be5a58002847f26dc3b2822f0a6614bc1788773047d26de3b880ff136d2d0e2818be500060c6c5fb4b3b8e421ed21d2c1fb07492cc60858b30966b15c40208232966318ec22d46d5a2fe1b52596c31b06852cae412882e8ec70bcc3cb876296370ddc5354b1982561d0c3e38f70962b16cc2ec4b11897e116a587c107007e04a47d182f09617162c8b749b7847e14e629c82f08a0721fc2818b8f10fe140c5b68baf162226dc8cb8b3522ba2dfc31a8ad1962a193a4dbd15d16fe18d42a88ad116c226dc5c58b0b086210a45c38b75012a16dc25f845b1e7a101a585d15d16fe18d40008aefa00a3dc24dbc55115a22d842d9915d16fe18d44db8b3506122dac3558651108e20b479f49b7a2ba2dfc31a8b71109619443508397072a1aac3548b6b22d22e1a325c8430c95140e281830b175e457418389b715de2fdc5a18c0116322fd2577c9b7060e140c1858baf22ba2bbc58e8c0f228a2c2c5d44aef95de2c3c5a2914516762c1c59f4aef8dbe173437386c515de2cac58c8b1a96570e548a28b2b174e2e84355839f14ed2cae0848635007e000c1cd839516322f0c15a8b21229e290a590c399073628fa58ccb21162b2dc44254aef965630548a28bd3160e2eca4dbc307166230746059145136e2eea281c87f0a062eb24dbcb0717b9140e5f78503165a301c1838c1b228a2ee45838bda8a072ebc28189b716312b763b88240936f0c1c58d9151162a2c1c58b4503a2a2457436f86ed201a0c2c183850316762ecc5d2803f021226dc094815b184e2b724dbc7430f8e3d82281c003072e0e6c1ca89b717ea2f0415a8a431482122c1b98371149e140c4f349b7a01a30845a28c15007e18d40848bc3168a000c1cc839b056a30bc577815b22a6453c4db4c2f8dbe1bb46134c21a01a1b7c3768b07167e2f4c01f863502123084613c28d0ced308659f839915c2056c8a9914f13492fbe617915117520c1c6078b0b17ed2c1e001839b072a2c1a5d7c87f00060e6c1ca8baf0ada159c5b68c2f060e45445e28c0f17ee2c1c5d44baf90fe30cc2b48bad80060e6c1ca8b8f18ee0c1c8a88c1d18162f745838bba90ff21fc2b8856f18652b5640e8ad500052d6e042828e90ff2d6c6138003008221fa5cdc1ef03be03ea5adcc2716b620725b8c7c91ec12076020881c96b7000c12f8bc09697097c5e24b258b6617641ba8fc0964318d47b44b0b80060e6c1ca8bc5160f0ad4572c39f14852b5612f826117812b461cb839b232121fe130881d845e459c3b6457f856a2f122afc5b310bd14d604984bf080d000e43f855f00062b5429a8565173645f41cc839b103a30dc6328beb045a1db4399857f15a22bfc031825b0a96465c57283e3184d2b96217842b164a461c8a5481d903a2b4629a8b9b22fa2b4240ec00317360e5c1cc839b15ca2fac57f881d175d2b960018b9b072e0e641cd85490aa2096c00d8063060a2b9257dc0210609207615880630042460a2afc87f103a463c5d785b30abd2bde1168acf9ef6175240ecc410b62157e29a8ad50aca08b43b4882d1eea2f32001cad50a6a1594001881d0abe108c216887f045e1da44168acf1882316408786a918d52b3e40e8b070abf157c43fc53515aa2e6c12e827704fa2bda2afc53510fe000c56a8565045e1da44168bcd0abe16cc2d88baf231e310243fcc65164a))) (q (q (ReplayFast.packedGroup 6 0x487690e89e0a21f495c50d897b05b22932195c32b1436443c4bd527b87b6035c166527983063ca293bc357062949d637186ef0db61ba47918063220d2c3e18d8637161d49ce75786111d5949c60358258a4df49bc673826b196549be14182691bfd49b64cf8a31067628aa91bc5410a7e403c91b80fa939f274c1e689cea4d7050c92d525d81324972934c061095113d627a86c2a4cf062c1b6524380de095a90cc0d324851276036849d07b936ee3088ede8c27363c3088d8c835706ac90c86131b7549961bd838714d22a4c27085f50a3936ee6ce92650db636ec917808a9b77286c9328a7505ae29343048a7506de1b6c374920b0cf229fc6f689b3067e48c46dd8a8f079a12e45425265a4ca16a414b52658db6286c9328a75245e25ec4d980751945499650d89b3067e01ec64e5231840212cc918526380c6018419b4c33801e30ca930c0f90846112292fc0b9005549760d680bca4af495c16d82e712d5496e259906ea4b31df4120525792c20b84505524f87c2373a90dc2092461184e90c86db0c2648bc6ce921aa49b254c924c2e1134548ee51f82e112d9486e04592491b7a328c13f807712c140064b0807b12a5184e6ce86129ba726a416f89a29b870f3453647cd879a407424b87ef0f99367636d86e90b5219da309d2190356184c9234cada49e284a309c6e90db619e491e832b0c260c24656924524aa36f2656c6e30db61ba4198833323ea093c0f181db06da3f6490d81b7071611fc36146138dd21b6c33b8679247a18241b7853f24ae491465686131ba6370c1728a6d200235a43048a6d249a16640ac84ab096e12ec5378d9d14e540066dd83cd096e29ba6e1c6e9247a182436d867906de32b491d8dc31ad1374e7ea83d7093a093c19a4dc39422080437486db0cee48f43048a130c26166433c815b095612dc25d8a151432367680e8d6ba0f21482656cdc31ad6056c656925905ca099c5368d9d096e40046e98a6ea4b3284c25b8bef1ba6285292bc4ab028249546e1861324760b94926906f097629ca91dc4ab1422080425d923aa4ab0cec19e8a10a4a71e3c52d5251842618b2925d24b1bc5493e1e68a14a49b01ec508524b8c223792924c95305ce264a923c99305ca26a2922ca5305ca2832921c09b059940268048520a4830f3424b523f93520ba44a9523da47a0b7c1728a0aa47b284416d8a42a47748c450c521ba43648e60f580f4a46f034430552359fee48ce7c387c0a4631c0484987c0a45f08447c6522d949e0b844be522b804202f2914c4ff0d85489e91382e105be25c2913ca4305d225aa912c2e912f937be08b846e835706ac90c86db07561b8c6e286c51bde29dc1cf8dbca447053c910c2450669487e3998b6aa43b0b9c4ae521b8a8214fc37880f701ea46bc067860a9f5728644c984af142937be3558de69bdb01947ea4deb943a06cc1728fab14ed0cae195897105ca25826e4c4b313250cae17382e9142105fe0bf83688597023c05641b3943a0b9c4be41aba41a48646f685a9241a372490c8dc31bde0e7c36d83ab0dc61b1437786e914ea29dc50886ad062e0c4413f82db04ce37ac6568a431b3a3c8c17a832b14c20dd44f681b303560b2a90cc5772415374e1e68dd2a42f033c166521584220232909c815107618526e4ced10aee3722908c2dd1499483e3748676a41b1664905c6e90db619da904c0cf240f082c07e520581261c72901c9e705be27b2900c20b037947fe03283daa3eb150429f91f4a3fb04ac00480aea3f7082c07a51f9820e3e9a8fbca1d13c20ddc508510f85c629d2801ca9314d2443c1b9900314e947d6163825723e7006415651f18dc60d9c1b482c723df028415651ed8dc61b6c362510f93ee443c54951838772460a38ec21f0e392bde2b58af6968700e45a14781876e1e02077c1ff01dd47262b0864ea38712cc8e45143807e3dc2899c277228543f626d90fca13b12cc84e510d83fa4432875c1ff21d5104e34e84129e4744cc79151b78b0e470a8dad1b7236903ae10380eaa34313748d051eb807208ba8f4c03d045d479e01d8f70821f15a40875161870e4582819c4ff206541861039060a37b052c8de511b86ea446a845c1fb2115421e0fe9086a09b13d48264fc387663f0a394c21d0e51071e1ca81c68f831c043e051cd808e47327d2c0d11f49479671682b51c21478e0ec81e501f5478616c88baa3bf238c16b88baa3bb184450d51db812216cc14e51d9a0d60aa28ebc40f01aa11228c3c5630082461a867c66f219d475610c87170eca08aa596c2611659474e14785770529474604d809705a1473e28f90d1088547361468f9ea397012404251c980f60cf487d51c783c6076c0df51c58b8210728e1c5b90ae6156a8e0c58f07b546fe03481f2a37b092c19a510b84fe0a148854ced99da46f48db83eb1db946f68da8cee99db46f48da8ceca37b46dc76951bb87c6373a8dccef107c63c7a8dbc3f107ca3bb28dacd0107c633ca8d7c51701a207ca448c20102cd223e44788910ab5253e0fd82050402253a3f3c8050fcd417e2f880c70f7a1eec39e87e11076417c07651ab8c02156a075c2e1018a03ac8084715818e17c42214215842a1c5429451a981360aba8d3c6db0dc61b0a8d2c7030ce9468e10980faa34305dc8d041a383fa068a8d0c1fd034942360fd908ca33b) (ReplayFast.packedGroup 6 0x29e622f8a17894a12840a683da935f0f041de84a08fbb089c1e086450ab511a695986030c0e182400286db0bda1ba43d68469136229f452d88f322063e3c4bc81db03ba0eac063910510922a0c25887dc9093117c2544469a5661eb436d86030c0e182400285ed22063e3c0fa81db03ba08341d5910506de21244d589a5257a254c4c280c708d226b425687dc88d31bf436d85ed0dd212a42538469095626bc33b85210fe640bc2cc881307fe029c07290330f9e17341fe83c3086d212636d83ab1f1e08340fa91030dfa14242f684b30a42204c407874b0fe21f6c960811b258601dc50b8165070e0dec9628a791502212453152c58722204c3f885091056031c88a89f0a58725cc4b6882b12e94b067c781db0dd212dc25352bf8782117c2ad48498cba44c23d6c7ad048a2122882c3db0032091c88252bd910a221c2ad48e991d223ac2ad48f391e223cc2ad52bb85f20cca95cc04301114abe32e81450dc61ba43f8879b255d4ade2b5822ea56b031c3ee52b38bfe001430385ad24154ac61128223242d4abe24a832508a20bbc32352ad86f6283a955c87110de156a8d3c4ff234d4aa61bd83aaa5374a6c50c528ba51625e23c0cdcf04be3822161c78105854a169428a18a54f027c15652a5949e287416b8a76a5473c4c76c83e31dd14a860a091c2a53f03243eec1450fb94a76344834ea17342e435947dd879a19743ee529b94960b5c5395299828212cc94bc6f920dd484675692111d3d4a560848b88a5270ddc4fa4e1189ee44a2135c26b1c214a464c982d7134538466f1825f1c211e2e3c5876684d709dc1358d96a51f0b7453b528d93460b744d4528b94e60b74525471b8e3602ba944c357055546668cc928912e20b5c4b5528992c246668cc82e305b2290a84ac2f51ecd001600285a724150e161c29094a50f38c415a8e14a50b25e416c8a4aa507254c16c89a2a5033c7c13b8de69fdf3fbc28f451d9f2e147293fc37b24fb0c1418a527598fe35541f88d42a4bf0194224525792f20b8452550418416410292ac1d909a51f763ee8442a37746ec6f15247841646ba922c4e106ee48d291ec203206514ae8d184310a5548de12282909c4b38941f18e22a37346e477051bba376372a919c14120dd48461f18e96800b00142b9920aa3ef0bd45d64283a3ee0a0c13b8ca2a3ef378c13a8d00a0531c0481487c0a3eb1bf429051f1a44e25ec8f6d21114e90906120923d14ea0b5c52651cf8af615cc14b51a19352268c16f89b28e571cac03e514980823dc2876c10d02a1435e05c8f30a0671bf49098520a0631c0492d5003823207ca7d4c0d11f513f7e37e925a800b151c6ce80049f53026404e91af093a1122777c2b51c3d3b465398eb785be292a3bec2b505ce1df43944e21829e0cd2702c4b90cf937ae020822e95bb2b743b24d41803602125bfca6d05d225ca2fac2e914da17d45374a1794aa295c2fac3cd0e291576114829688d7340c76f83e51ddd0f4e79a80e885cf16145bf41b39d2e338c1f28e9e82df0fa4776416d94a60ba44b6400582da05bc0028211246d06ae0fd837710a500160d5800504ea09cc0b7816d036629d416b8a4d019e468c54789b30e02150436d86e924b648c409d814106de29748f6900305ea47c419b41b384ea09dc172923d019e468c53986fd248e080c173400582de05b40d58241019e001450d86110366468c50c8073248e284410486fd05cf12cc29088130f9e45cc1fe41b3a346286450882090dfa1b8c36d86e901ea076c10589930966148440787a903660dbc9189255248a0ccc17a9033071506ce4f086db05ce47b40d942e78dd24954922833323da0bbc17a8a1d2236283a120d23d143500166a0816d02de06ac50d800506de033c07d8a110426264c50c8e2f246247d492a8849248900163048a1b0566037c2ae846b142e00e411787650eda1dc439980ad000a03e42fa83d305ce090476885851bda3ada6a0c16d02de037c0d5855d0882355a50bcd410beb47b48fb4441807211042c0446b819e082c07d4441a29208ba1e9ce2123ea38120e5c1770eb2435a0b9c6db245d05be0d5816f02da097c1398545016602e492b92751bf905be0b681ab14361b6c917816f0db605c627b852a82df284437f80a7143208240b7817113c237ac2fa88110eaa4234507838123d905c691e80cf0a8a14fc37886ef041602c405b81cb23da06b41c181f324e241aa0b7d23d0c12284c50c8a1104121bfc45e80a7043215142ae86e30bda287405d89e123ee138484381a7101e204401e87db0eaa08bc8d0910d0eca285c0e8816f02e205cc8e784410e2e0ffc02b83d309ae285423580b324bd37ae37186db09b21b0a2fac51f210e13648d38a1c85cf184476041cb8de21bbc79890ed03e641ac0bd824f005506ce4f08a111bd647dc919908682db06ac0b6832b04321b6c1d583af1f1a2a3c10689f706de23e41bd838714d22a4c2fa908682db3f7c88782b306561b6c1739031243a0eac1d78f8d12f207d41b7837b070e25bc0d981750d1213848439053101e20443d48755214a3ea4886416982da072c0b4503186561b6c7df4fdf86561b6c1d583af1f1a08341b7910f05660cac1bd8387143648744b08a19141e06cc270908702ea1a2440790311fbe1ea47d490a4834f13848438f97034d495e139827519c5)) (q (ReplayFast.packedGroup 6 0x156c8818a75149a0e4c36d85ed0dd214242598701251a297419d8679096e2a1432e92af10461ee440987c11fee0dbc3528a7d15254a3647d88f70c0a18042ad86db0dd219e433b86e30dd20be4198864705124a0e23a8314a3db440c53a86db200e29fc064850f04020e4c2f686e909661c049308521150a203c25b87db20ca0f2c25390cf094204ec0f58a5d08ba1c8419d8a8b206205dc039920713ed181e341816d0db6181a341c0f5136605b436d897b03fe47b47c783af041a2a3c1d584b30d061be41c38a92a4c30f349308520a4cb161c2d65261a1a24192523ca6f142a0b5c523525b94164a7c509522d948629b4537929f14a548a651f8a0d05b225b2901c42f0c4d47be1118221051d477e8f7855b23be23528f7c8d905ae22fa8f0c54b0aa2182a2e7c2dd11b10ee600285f90bf64aac0b685cf0771460e4ba8a1505b2291a1dcc5fb0bf205b400292ab07723faa898c1db09493d2e1e083bd163a23b2768cf9b0472011c07c4dd386660cc40a5825691f30d9c8f7836891eb061c15646a38dc61b6c35148e183d603f2098c0bb0a0203e407d91e3026206fc022911c8ec307ac07d46a38bce48a2342d28d12a51a0e1b788f511f249944fb463988be12922e8c1d90759173e46c82d9117d0ee68f088d482e74a0c4c940f582da03d40b98dd282e3078c7a540f587721b6c0b880f4876748b453643258972433a07ac16d02e6183412080f50772082c36d86e9026e19dc2c380bb0a02410c09881bf0c1605f407b85530aaa3ca20d3c5530c1503d60b681731da212cc0b6817324061b6c2f686e90cf219dc25b85990d9e48f42e680f5234e1a1207ac2030dfa148440787a910261f3c2f686e90db605b40b986770b3248f428485cf0ba20c9407a812102b6049496083fd07f6496c1d98f7107a20e4419d865d0f92238441086830ec103d60b681730bda1ba436d86770b3248f410186fd0a42203c3d488130fe21d2c0a185090772059403980f524b60e4419d865d105629b4410849701a21a8c1e583e524c23b8207ac60d048218e4959833103b607ac14480f50622029c1b781a6864b17b437486db02da05cc33b8599247a17442e782030dfa148440787a910261e6c3f881430a12402409092c124b6197419291112262125424b821f0b0a460a960c60d048218e4198828906294ace31c83329493292416f8a70a4b728fc16f8a52a47716e42f5522d85be2912906c501038946ae1118227066142b62e191848c730bbc17a911b0c7129f637186db0ec713fc36346cf948e0b7c537468594ee0b7c527463994c20b7c520417382e60ee230ac2df13cd181e9178240877305b41dc8a7d24750ee60b686db244e49345bf90ad02863e3c0fa83af24ae12cc37e8521102a20ec40787a910261fc4284820d0d9e0eac2f683910cba208424a84970c720e1c30383b902160f44905922d043e166434486850c2a17443b14a7d82da1b6c913924d1f1e07d41d7925709661bf4290880f0f52083436783ab03b61ba453e8332a15b291c170897494fb0bbc303d227070e0dec916911b0c0d29e630291aa8d9f279c170895c8c0f29041aac2e112dd05b600286e90c12181c2ff92b302da23dc47d8fc90d9e29e454289b314fa17fc8818a750402182453f8701095e148440987f106aa20ac52e500782e22a3a367c5ff02da00144d985ff0dd21b3c53eca8f14cb12ec88f46cf8bfe25ec0ff88f711f63f243048a7f0c0e17b453c8a85095e050c06383cd0d9e110c24b87db0d9a42b23cfc2fd06d11c6e4fb83771525124e803816482db05b425d86e9223d11a619d8a5e82db4acc30186070c120014374846902da29cc47989b1092612c44748a8289271bfc303860311e6483454181430402181c30188f30c1229f437485f514b60cec32e92410fee1e7c3df8751064a0e8c44882ef06de0c06090831282db180c3038609000a1ba40b684b3095a124c4d6416d88d24acc002816d0c1226a4180820923ea204c3f886030c0e1c6c4d6882b13551c6e374849391d24af2180c6070dd2180c95e85f5134905b60b692b1019e1bf423492b30c06181c30480050dd2080c8fa88130e961fc4180814109261c6c19d921b24b622441b780730242481c9068313255e0bf44f8837114c94836304860714f31ba4474c4b714f11c6e002860908d205b4959830114da080c8fa88130fe220ac5bf8a6e892723a42ad882b07820ef447684b709410c0610191f5101e1f6c3d488130fe21f3c95880cf0c121ba438d8fc906020d5452a8b7f0236295c1e690232482124c0e886d108a24b049038073241a4072960c6e30dd227a432382ef05fa29441b8835096ff1b6c37488e5896e19e21aac6e90be90c0640787db0f52204c3f88a6d14a609149119217066a0cc4537829902760bbc1809023248229840e886d106a91c6e01288dd048a41ac17a8330879f0f041de88ed163a23720b6c46902da12cc91f416d88d248fc30483cf05d211a410491f510261fc437486072566001430192c10bea4b0c0b6833b096e3aa22fac24525890f3e234860916fe1bf428492b30bda1ba447088e512e2081c06391130fe6204c40788150e961f6c39d85f50e2a0f3c91f807701d2024c911816d072205043908165020a445401b871aa58f091414a52c585f20cc2960d2ab05d2441647188e70ab5) (ReplayFast.packedGroup 6 0x231e46788c105be231a558cccb1ce60fc47284a7d91c2291c07e91af216d27f64fe8cd3198e0f8c66249fd9cca0fac1f88e4e93f7372450c49c993f627f44e48ca293fb09b413c8d9693f737f46de826319c527261308cb8931f333c72a83e51cc126361639006927b089c80140f781ee469a492c09122ad247e1f28e5e91eb38f471f83e51985224e66a8e5a9117394472f83e31ce5186e4c6861a90931bf460d4841844208d4015461ba50a27f20bfc9fb13ed05f61048201112503de07b80cf0dc61b6c0be920b051605fc012906b034f0e043b1417f8db6482c0be86e90cf203dc1459217239a020403f80cf256217a43508fc902fe069c05184ff086a120423980f51a6236ac7388e771ae639b42b7819b23390ee681e87bb1076186a0bfc081019e4ac437886e30dde1ba405980f31e520ee408b864682fb03dc06792b10bd2179c83686db245e173437185ed0dd2481c07c80fd148e10bc2148431016602e40fa84d502fa166433c817f09560dbc1c0906b048e0a240d3884901ea2102424c88b125248f449248418c2e251c459893f09ba3f9a0d3c6e30dd23f2401583b90c8e044c896417d8c1205fc1c0906b23be33b207bc8410bce082c1c480bb0a0a1f7c821817d02f603dc0d392c31e51210647a8841109203e247ac5b90bce21042f486e925561d8449088f523c24b0c96e48f59082478c3b085e7255616e407c85e920da1b6c91785cd0de217b437488f5209a46bc0fa893d0b3219e4255898f044e0c441b7891f1112249c91e8922923f17b407a891f0c2e22c47f3498f8db61ba433c86050bd216e42ad84b70c0a020403f83dd23ae443417f8f28927b21043b085b90bce4aac2f486e912424b4a458c8b109ba24f2420cfed108221268e6920a90833fb411085e7255610c421480a70bd21b6c91785b90b9a1bc437186e9148e238426a892114fa182c2ad80d1089246bc424817f03ea16641b783070cf2191c2558499139241b42f6902115621c048198521131e204c817884095632ac430b89dca04303d472048498dd216e42f392ab0bd22384490842901a2112442482949fdb179c21485b90db61ba47f6807f01e240842c3860b0cf2112425b83dca0433fb403f85e7255602e405986e9175e441c9694fed8bce02e405984290b72460c30580d108920a3c111928c9e9f1bfc1d3461b8dfe186a558d1c313ba0cec96649dd95620cec4ee4d79a1263e0a48fc8ad123e25141b8861691eb0e0447a8d79044e29e24e4c5990b9a1b6c2f686e90cf212ac7a792851fda40cc4e44fed8bda12ac2cc85cd247a29d27a7d06d14e535e61c082fd11e92b0637e9020955f082442ec7010a423e1c42e4a6794ce27d24ecc15d1af121065608aaf13b20cec95746178dfe185c420903c93f70dc4534498f931e0cec4fd4a6786e2299a424d291109242ea5c7c0b321ad24868d58b8e849b46ac0a78e212576093247acfed11ea2482424c2230b223d3c305806f10914b8e1b889a6931b4a1410081fb1319130e343817709be130a970d0870f5e429296fc05d04854b768db92d2a5b704dc0e252d9826e483296bc4f70871257e10081f712bd4b561048520a5a70a5c14880631e9d400e801802a87a70f4c28f52d19dc23bc41f28d0490470bd44118368937f0bf418749b98fba0c524acc043010920f615a883c92ab25644dc895705be25524acc9c912b20b744df448989de11bc244522999fa48a475452cf85f2191a179c63705e50cde3b08336a173138485c52cd85be2a5a801c6f10dde04548015279830e49e281dc21320754b2e37f83a29ad735ac1fd52c9844e046479452c38a9e155430552ab877a4aaa191c14106454b0676086111d7d4ace68086111a054aae1df81a7019b03442244071819a01c294dc2b505cd4a460358f4e88c31184252528d877a1ba41478e3300de3d3a942c20903fa080c4c34e33a37a441a70bce33056a385a92dccfd1db20f94774523999fa3c4c1f58ee8a45b33f476c83f11e2548a60ad8d88a43b163c1eb51ed83b648e28efc06f238121263748848a38727748e189c6909312a442483c114f1470e16f89bc91c3076c47049fd938e07dc4fe51838b0e1644149510d8dc61ba42ab864708ce00aa0d3c54d034d3d3e37886e30dde1b6c7a751058132025c0f950cb809e02f285bc06907b5401e2e182ac9e9f3f6c12d4dc3860e0db253ec5870b220a52523c1d9216d291617a8bad1047078c19947c185fa499a3b0c1db0ec11e6626e81771e9d1476270851d22191a9600c80d720d50d360fe817523ea1ebc1a646078112010c07d45fb809a02321dcc5590aae0bfc17e90cb005505fe37186db0d8a10c4363417386fe0bf40bf416da43a27da07ac0f502da16ac905416d81ea05b436d817307723844917929a877305cc0b686db0d4a03d42fd85fd0bf205b400286db0bda1ba410184b3245e0ee44748a4707ae1e6403d87c1067e181c91647c182863a7c8188dc28f3328445058a130e024982352d291245e26a2341cddf04be38321dcd1df220905ce0b68173250a0ebc8cc417381ea0ee40b681730bf617f42f686e90d0648a40a088e90966460c92d865d23860cf43a487990fde0c9c415823d14891a0e0b680f5077217ec374860785f2374a07ac16d01ea293400286db13661a0c30391ed200e23ec47b86050c02)))) (q (q (q (ReplayFast.packedGroup 6 0x6920e5c4df0395428e19d90a2a69321343b7822ca2ff024c8bf509b8a2a426a820c0cf208144a606791a30e2244a42188628a29b18d4084914ca5f7011497d534785ca4b729a2c39102821d6a9a1c1e306d10e9637d817709be0e9280cc20505d2031c80c8714a6831c3c1d5533f8e260eaa3cfc6970f3d4cf61bd83a8a67716447e9862aa673199433e53378966148260dc2e10be61bf460d9112a16b05a410090b48c77042c31d53358aca08b2999c10b0ee508f616b823ca66316942d4855aa1db43b40f9532f886a4a4421d532da19e3fb4710532b8cca0cca90fc2f7065d454607280ac97ef00dc0cc80ae97cb15ac5679002978b487c3b64afba2a21bc436f932b0c522f145fb8afb07320b7c5d4ca5d067626ca57dc003072e0e641cd83951486294c5d4831b05560aa45f2855115f545465e2915117524cae1cc839b072a290c51f8bf70676268a5d4c003056a2ea294fc70b0c5137c62fb929e847b0ce411e8df0a65301447cf421d843a024438b427d843609f2993c5150a2e0622414c28b1051462e2b7918b0ca1496631a845a853b496414e4add95ba08ba7ebc4e103fa3f5a7c3d1131f0e4aea992c1db1f194c8e33184a09e8f07f47a341898b160f5a0c2c18903093f860218fe08eb31d64358532184220ea298fc4f70a4f084c293513183161a741b44ab58b1645b24eec9dd156906160c2802aa0c71b6c33c47078c5a198c89844f98e0e13e234cc18b20c5174e27885d28d2b1a5434c855aa63b17f43bc531b8ade1ab432853198ada479a98bc0d108994c563bc80d101094c4e02680bca6230114847530f8e1a14923f5c7eb10951026287850b012a16dc204530d8c6a4c243f2884323914bf620092fd260d19d638586630ce9111622290b68807143c2858402837306e4861530b820e0c6c7d353098a16143431a84548fcf142c2868635260e1f9c22a53078a1614249834fe1813a00aa1e2c50b0a1a18d47f083c4a60f1aa42714fe19fc21152982c097013a1de2200c50f0a1616c4200530384f647a2201c093080546461469190a603066c27252ff88064bf67a18802a5f7044c015463b8c760bc297cc709075542be2d8840695ab15c456a4497a3ea42bc24b506189c20ddc8305029841240a297bc3990cca1bca193c6550dd20c9c11d82d2a35f17fc849449f893e46ba978c06f25e14bd61c486c8a5e7169c2d0855a800b00147964f279e4e096a978c59707b5129e33584a6a5df0d7486c52e98bfe3d3497482cea27715bc89d475782ea1d5c85252ed8032034c12c8f4ca5d70f3455e49ff879a27fa31ec6410c7a1bca974c0d3055d4b9e1718205209d4b96385867ea5bb1bfc6bcc2091af1449e330865f0ab51cfe37f87ff0e7e449a875c205067642d487552d38e1e3efa2eec70b0bba197c33b52cd8796125a81cc2052071404e10280c70dfe17c480944f989f21492961c663096e19d281cd03901d94aee1748f4ea55f17f4955c7110c55436e0ff90daa03f407c7a751138dfa444a20cc419089d28c638186c2944b127c03683dc92d3198c253496392c628944b482dd14614a462de841ca51b164c379528587ca39724b1d28505d20b7c4b1528594420b844b3521da1760b4c304921ca4d344bc0158ffd00c60b4a55bcab71b19490e2ab8559225a00aa1dcc5f10771488e2a590b6a42714fc2a485eaa3c3021c02f80650899477e2f892b4a3870f740348778a34f0194043519d8b7617aa8c6c2e50be218728c1c4ff0d91455e36b86e10ced43c637186d70c51435e2d385a11f291f8615f90990fc21e1a316c70d0c59424e2d590698e1618aa096c1092281049e0968001024d2b362c585ac959309d48014ab79b020f8c6c14a078dfa1be455b490395922b3426f8a0685b70b6c48150658b3a18624afc56f2339199e0ff895e8c73199c31c504d8e1243c2821c669257517d633485f4a067199491147c18d2e1f02810c5f720c9400e2b591ea82e71a5c0b94e218cde38827f6c597248504f60a0813c9f6701949344849909247d27d8c47f062903de07b91a69ef33ce419a80430ec103de07b920b125318844944eeda0d23d92249c20309253996009801b0111398600f80889cb7011c51745878b0e15d42d64a2b94563b4c1f38edc94570fb41f08eec84d709ac5154e4f81420d8408c818c9c8b005400e80889c7f019487b4e3d80ca47026ffcfcf086937267ef903114610e860b5901f074137060318dc8900b078c26947c589c620143e24d9b9f6237226c9c19b025600240554aa5807e01046b44a2f8af608e2515cdab1ce609946fa4a279e163b9c1f58cfa8b23164412a42db85b60b5c1728aa49207240c517499f933e265c16f8994943f289c50f82df1455147e37e92130a3d09c66618e4504e237c2659c5870aee16b2533ca6714e532ae03d816a993b02548c64c9982fe29d213ec05d1f65098e131827d195632641378c9c84fb09f413d8261197909f66598ce684c7098c142826d04f2366a131c2631b2609c46e0426384fa098c6ff4dc98b22095a659c265196536967bc856f0ae2397266accd304f6326a328c6350ca1247e728891f19952a766f88cc304c6369251dccb1193609846614a2399960fbc72849298b0e15cc2d642db956a0b6c54e490394760b7c51148c7918e335449482db1205335617282d71215) (ReplayFast.packedGroup 6 0x1e0e1bf82ad06c90af69d3833f06760af49c08783018e2444464824505ea37423c1c783274e21ce19d88dc90d71a4c1c084ff10191e0e9d3833b067e0af400b8f7905ea3744122886d181e238215ed3a90cca1e0c52282bc8f0702fc0128553077a0efc06280c7120a3de417a898c857b4ea433280bf0f060af4385937d10d603249bd88c890d71c2c9bd88c0857b4ea405f80250aa60ef41df82bd110221cc7bc82f510d626360f1844f12631b8c82a4881a752199496f886b14ca2422435c665019229944964783804a243444080c91ef20bd449881e310d6374215ed3a9004a1e0c15e890b1ef20bd406481e31ba224bc435d0390dc626341b647838cca02fc1ce8485077a0efc43b887310d63f9c064836f10f24ddc41142bda752236406482df0be60f041df8699090a3de417a81e31ba208ec96f892b09b63fdc7f3880f06de1e0c1b2829905794ea647f80c5019221d496f89108ea7199419a41a18e421d4c0d053a791ce4be61bd934086fb239c1be92f8923b0efc1e0891c8dab0e4c36a53a58dc21b1a9d1c0f70c514e8607b935ca73f01dc43a539d870e1b1a804c203201140e61de83bf20714e6e3f288430ca14e661c78393120122460a18890a72f033c9a652618bee49829cac5570a8a154c2a688f2926714342858932a5bf0ef41df80cc9fe30bd418949af86ea3fc2465c3bd0782232c58e88c28dab17dc36a488f9b9a121644784ab0909225638086fb1295223e44a84ad112a26bc447503981a2113a44ac4f7135e225449a50218df640e2772c3cd20413b8e37f82df0c39147e2f8851e935f12ac4d7488f8aae15142a9854d111d3a6601c9350911f12cc447489589622252730c6650cf1247648e869912651eae3d5911a9bd715c46f547978ada18dc31d8797109a193a72ad1391bd5374633283309b9b37446e692df051a39526e8d2df002e39826e6cdcd25be007c00b83bd0112097474c93931ba13a6696f8017003e022472a828b04ba373401285531cde38346ef805d0b0a15c40208add05660ad41568e289cab0ef41dd92a29b9b0eec6e68ee507820eec77186350ade3a64327884d0ede395411653938ae2207272ac2731ca94e1637c8798a68721c447d82e905c20f3c46c451d8df2147296fc3bb077a496a935c36f073e4d04473512991960f34464506f85ea0cc419786e12685413e37086d70cf13d562c292de90d7136427084db10d53d2e47580c911b10f3e1e78943a206239a45bc5ff225122ae4558943116d23be07b9036879f239c1e792d311410f4e0ff80751ea90f3e4739385272221c40fc93810aae15142a9854d11d623f428780c7079e1eb446e83af11e6421c40d83d3268a221a1e9c3bf078205dc0ba88ef0d32237a1e7c87111fa13642ab85450aa615341e983cf272622fc9c088eb018e07e484388150e76413a1e7c871117e3fec9c088eb018e143c0fc85570a8a154c2a680e5075e23cc37c90871026206c3a58fe3257a0f3c13984ef11de05dc9a288dd24d63d2a64fc4af20dd0f3e1de8c9f079a4a841e743d3917e4e0447580c711fa07e42ab85450aa615341d788f30df20f4c03a8886a7270ebc4795391a09a239a43ec37b267d21ae43584d110f94e1647392d327094e3e25b89ae9287250c4a5538d928e137449f538b8b5a33b2242c3bb078212124a1c4dd12854e262f88ac0915722ac26f84e1127522ae45784db115526be33189aea70f0bd41885385804a0eec00b83bf017a10d2276c4ed09a14e0e33184b9135d1ace1ba86b28ba70efc1e085d2a70318241de83bf01b6113a9bfc1e303b607029bec3bd077e17f4227537b8b5619da9bcc5fd088d13460c084d08b9f173c43853778dc6113a9bac20906e643f2365c0db0d9549b6332833303b63e3a0bdc17b025e07026e4d277062d181e303926d1b924bc47959373a12a41d29b8c9ed05c62572936d0bb218e2fba4d0c4b31341470686391c105a51aee35d86b50de5434621287789ef30bd49954dc98c0e019486391c105a6033c04546078c0e022a2c9c3350b2619bc8b64b3b89c207f48294a9f8e0619da510c5930cc645b21aec5c706ba0ac250fcb3b25951a7e264869e933f14ec22a46079ed201941de8fd90c0e1c2c9b9862b0c5237b4068931d0b7a4ae4722919125e603ec0ef863f0629181e032899f01a209041088606933f01949b88fed079637b454f8bef0112011c25c84ab00e6440c16d826b133e080c7bc8a1f0282372419d926d144228b48fa90d120414dc69b8910304814dc603283bd0e164dcc31586290b1637b48b680d1263a16f49b853738bfa38f29b8c70b257239143b080fb25e6260c0ef864121354dbe2dc85bb0de5385e2708e16a6db03d49ae536b9f92156c2df82d0a6d31b5c32353678cca44829b2c42509194d8e2dc85bf206d4d860a4898288c3198c230467d8dd21b6c33e441b81aa106a6ddcdbb1db94d7e2068778953f164c33183de9307198c25249818b7e4d7a393c72713020b6416b8982930326041718a9e84730a1c11c4489891212329afd1670556027c169441b88361de29aec0cf05a54d6e042804705214c76068931ca6b316fc8d450f9a3ea204c3e790f8a003400403c807713254d5e2d39126a6ab09647e9806705a14d4e031828b01114d4631a913aa69f1d14093534d848a0b4a9a5c17506ea)) (q (ReplayFast.packedGroup 6 0x59e0128263090a4b72014c4d109d900961de82630cb217dc44782bd04c6121400f80250aa60eec2a683bd077e0f042d5891b02ce3a549c784bb126e251c0a283cd125e4e04485825b1bf6174c24584d900521a64156893f1c3a0ad415890a111664b4c47342b1857a246c1c88263090a0ad415d90a1270a0df44a640298ba6059c2fb826307760af400f854d0b560ef474a938f126e0f34497938104b637ec4858557005200942a9830505620c5470e9191056a23d22e9c5f70b56223c25d894702ce098c1dd847f026e3a6c459938d09c2174c4a641678bee16ac15e891b111e098c24283bd077e0f049c784bb126e251c44c865d028a080c30f8e9d1d463a8432d86350ada1fdc3f7864f0ea2203c42181670a361f94588461f857a17dc2d5891b271e24dc0a2888f113212ec4a38263090a0f9494b9031272225322fbc4d1003e005c04484ed84c6338a268c78504c60eec1f28e9686971c046bc42bd89a20af4467889904c6007c2a283bb0a9a005c1de80890b5a01ec2768cde857b13441a583bd07822c7415e861f0ea63fe49c085f68c3f07ac9be83bd07822c742fbcfe304c60ef43af85f7110621b4894861e8bef098c1de82e310f621a42fb88788ebf3f8c3af42bd89a2007c00b80890f1203e41de83bb04c623d43a98ff9205a17fc11d932b1f4a1c2c33283c1163a0e642a28f9b057a1e8c3798b950fc70f9457647a386c64d643144789802e007c04488e08bef01ec2fb478584c60ef474f46598776484230fc07719c1134626888fa8bef0f3467044ed99c20f8c67344d18b56098c1dd83bd24210d2e332834b0f3223ea1a5c8e70e1e0f3c7fc82bfa64a1d4a15ec26307760ef474a8cdf1b7209d48944263910e0af432c8545077615341de938b057a196426882630e1a22dc9178ff911ce1e1427642bd8cb20af42fb88fa857b098c32c84d104263e4c131910311ce196496f83bb077a0af448282df123d0af613184d125be0af488188e72706143c100838d11be23647a588ed05be050c81187e30f121efc3ad834b057d17de1dd83bd0ff5134613184d1220621cc47344d18bee18342428263057a15142a683190cca440c4738201067e134446685ad1196231454f867723ea234436d880f06e61a2481c87a90fb6217444688c70c3e408a268c5f704c6440c47382010cb20ef433282bd07764e544278a9f258e1e8c268926b13f9213e13185f7057a440c47382010b321e8e30680250aa60abc85e87a28bef098c2fb86652206239c427833f128e1e64466484f84060ef42fb831904c60af424280250aa6239c19f8701109e233c4658fa5111a498446082af2059213e10186650f320ef41e08b1d126e1c0424280250aa60efc15790bd12164984066892e8f331c2c9bd45f78cb20eec1de879911ce0cec2fb84ec8ff716ac6764799a206098a3c2c8e10ea51346242885d05be240448686890dfe121442e82df0c22414c9ba90b909b2241c26888a28cb3005c00f808904c6440c473820106760af40128553055e19643c287990b320a2c90b87a3890a155c2a285530a9a23cc47d88d90e0217cc290901b1dc51e660128553055e005c00f80892206239c24285570a8a15343cc88df11e6237447d88fd217a0dcc42e82df11b11e6654f866511b91e1600b801f011216ac385920f2125196613185cf842612ec31644ed86760cfc46143b18e1e0eac183926c84c7007c2a2854d002e02141d884ed1ff23fec45f833f067a239c2e785ad04c5173e1dd83bd0e163e340ed875310ea23fc16c891e89db0ec400f8017010a0ef49c083cf073a0cec19f888d119621b41e6807719e50ec615e83b1079e0cec46e8025048a1d4c0f5906a87631964276801f002e02142e78025057a154c15885ab04ba0ec49a183bb078233346628cd7193636943c1c6351ca90ec62d583b107760ef41df83c105121d4c6e881db06163e3c43b8cbf198e33346628cc919ae32c464586350ada00fc04a85b704fb1614084827c8b9f13b4332801f002e02141dd83bd13fa173c33b870f11cd1d9e3d187668ebf0eec1de891e8ebb1b8c363465980ee21c21a5c34b207913b643888d903fe0af427688e711ba050400f854d04b600a42ab8305002e021403b870f004a154c15893990cb23efc46f80c507760ef445081750eba2b6465b8cb50e420f8c39b8cbd01da16ac17088fa8ebb031415a831b15ce419a32cccc1063632ba276c2bd27320cec487939f10ea23fc9d484ed0ffd17de67685ab123513b610084850e6e1cec40a9117122e4e0c489850d02861c840bc8175122a13b445242c39e6a1ffa15ed3a70676237433282bd274e0cfc1c683c1077e1a641de8f7905ea291409d81e303d6374445f82450586220444a8659089e1e0c2fb46599ef2078c17a80250aa624c22fbc485125624b43cc88a6858719949d3833f057a22fc53282f51ba209143328a45077a0f0458e8201077e1a641a38485112a0b0c483893b24c22472161c665148a225417a8dd1048a08ec7bc81e302760f041df8699077a2c744998201071a0d1c46489351212219c4a585f70d0e1e0c45788ab02ee0ddc390875d0ebe1b5442b87fb0f0a195c32c8f6b0586213a3c1c0250aa61e0a464c665148a22547bc813b071a12143cc82f51ba209147bc81e3004a154c156836506fe2282440c66514c9) (ReplayFast.packedGroup 6 0x5644a1830d07ca2bc20f6c571103a064c12e827904e608a45718159008a303c492419382b2250c3f1893d181a11d46018635122647345b4415992861364245821f12962ffc4a4803f03da1bac6178333077e05645f98b9f0636064c7b88571239a2e420c9c1070a2a144c3e1877101fe3d54178825d0c5e3994237415983da1bac6178333077e24f428a85130ada3d843e3882502b20404237862f0c9d05667b087c7104a1f2c3a3856d007e12ac37781f10a22141c2898517168a04ac0a981590336064c0ce864f0ca60b4c31986310d4e1aa428e81cb15461b5455d4949985e2d745a0856d129245244a6d1cd166d252e10f84d90916250c4a583e515a5252e3f18c2f1296041c1f28ae89297252c4a6496382b62c324a6cae917e6056c5a2494b8fb21e4631b87908fb30f9458647918ada2b4210fc1ed0dd613642458c2f0666250c1da85130a2e2fe45a48c3517ce087c083863712961e4457a805b02b62e1c09483470e821d1438b884b011e218461892911846024c04a8b1f26b22eaa3c8c10717f2250c1df8b970b0a017418d8fa70f221f641218267178d252e5a48947007a47345b74947928e00fc01a8ad2928f2d240188af492874c9c4a18b73183e136461f856d128e122c5a68c2f1ec22fa44a4c7c70c6e464a4a3c56d127a4c9c23a8c3d128e3dc43e38825061a19443568c10928f4c9c01a91cd15f1250e9938c1f0ae220749938bfb09b207b428a86eb0a260974130827917322be41df806306663f6460e4941863618ea492cb6517260984492493f817647c249ec6dd0dd619e249dc58d0b5924e628a851713fe280a49bcb5f15ae0f945b74935a64e0f945b9493387ca2b6a498cc2b07ca2c0a497c19b131524b625f8c44925700e489d49259b4a2d9440e8bc6924342bc0049258923b31a41da82190dba1b9426c86c30a2a144c28b856b123a12042398b5d16722d5c35485850c6a24849758ac292432d5c25f8b4f18e6248459e491d8dba1b9426c86c318de1aa448e8c56924316cc7bb491d8a22145448e8ac70966275248ec5110a2e12b448dc3cd157d245e2b19142922b2c4c59b49138ada40148a449118dba07847c6490f8c6a18dc6168c2f17cd2436374906292171be48384485a46e09142fa8235046e1d4445088d4875b121441183330dae0eb2484c5df0bca156a483c51301ee1c0c34886c30de624162f0886f8bd2230a2a2d35b01150b660ad914c81073ee489e40798212116200ac54510de097403c83c10a8a21bc16c801504ba00741108223010628ea2a2c8bb003a08842a249018cc619e247fd16b1e863cea47ec5730bd501b603691be91f71c249ce48ed841602ec28088c7037d23ae05185c9055923a606c802a91cf0dfc7f8417188ba437c2788170810f019404348df81ca00cc5e28ac891bb13ac25a852903b6437a46cc58f2519005e00b936a91ab005c86448d1802e4d5a467c01725f5233600b93309197005c7f04695802e1a520c2c0170309232600b9268827f005c09f48c7802e42a2462c01721ad177600b85dc9187005c89348c1802e4bca45fc017127922de00b8b8e916b005c490424d802e0932420c017108122ce00b92789163005c7c448af802e38ca456c017259122ae00b8a788263005c09848a9802e46da453c0172239229600b91069147005c7c048a1802e3f2244cc0171fd5225600b8f5c9123005c7974855802e2152447c01712fd223600b8f94910f005c7984883802e3cca43dc0171e5100ae00b802a8ab7005c2ad4879a3c6029243bc1430e02327a2ebc6a90bad21d62af8b2b10c121ce31b913a8a9b153445a894109ba25221d0c2010741127e24f8fd490e3439c12e8e4490db1b8c3154869844e219e111832e8cb707f432d451d83fa147200fc2e9003d21762f98ee290af0344868484f84064cda1d2c377074913d634884f4905708247c347fb80822b523fbc2e920251e8e06392e68bef197c2fb44ed8e1a13b2230c4b708c11e2638092d48f0b1594981475f840a4aea3a8c147243d1c1e25c87068c031c04503441b8c02106a393c01705660f047fe46d3806e364a34cc1fd1fdd196e37c90b88ab31564886413d843e04f232cc0391249187e25692608bef152c47445d3896648f22e8c5f12479155e32f911e8aa703443bc454f844e0884188454d8a9e13842a6454f9152136c456454d89be24e20bec17d1246080c4444547844e088c6e84545844600545ad43ad83b60eb203cc07911750f0646a83c1256221ba1e0c5451176088c06f822107820a3a2a2c8d5044608947b685470a9e097411082230b5a09aa27bc8b11289007e10286ff003d13b627b84bb0a4913460f582d4890b1b8436c837b0ba20da21e7c3cd0fb61fbc22186d324810f0600a801d01090b0e1619116877f16341458fdc877b126485d436586d20d942e39184877712dc4b4437d895e2242158c5710ac636ca043c049010d098e92d82b104c60f8467942bd802e1a5c34d92f2856333bc131c3e907de3b4a12dcd3d1d7a066c6be41678e4e258a014c15b02be333a012c6ff1829007e82f92ba802f005c2428dcd0aae15142a9854d097623ca00bc0171286007c46c802505be059a00fc017004a1bf4131848527020f3c475816725aa4d1c07a8813117e4d743f8824511ba20ac9c788ec802f007c00b80850051))) (q (q (ReplayFast.packedGroup 6 0x365a4ffd0f7003a04c404549fd97e2448c62049d39b2235646f38f2113fa3c3a4e7c37313d5272e2588ac69387171420e49c1873e2aa247fc5670d5223fa4dec093033600dc63b49bb806e219618d886492431a5426a42bd872e0af436a427d876a09f23a0c109033600dc0f687410255218e01b9024847b271c4e1899d047a26f21fcc92107f21f4440a8521095a272c43189d287f30fe41fe89cf095a272c431c9bb1336271443189c09243207c83d884e903f12c42598aa1155a28dc11e8ab28fab2a4425989b48a0f024c283453d8ace16c41db84bf0c6a207c29e87d50fd2248213ec6350ace024c01b85b104f927f60848b42931b37840cd8d20931703ec8f1811f114d25fe07d842d0166121c08b802a92c7061c4a6c183005524ce2ba894b009224ca4a5c5fd24c925260179150928f3a5c0af8d80928728ac951493d911638f455849399ea210a498e493789660d2a49ac20300f643e241bc3cf106d24ce98b91e0875b0bd41bd83ac92633f942df8436925f15e400b42d58e4e0b52496c06b00ce07ca03cc63500f1249601b819b1ebd1e8607f87a0835306a40f9491d9ece45ea48dc5fd0ef2112c9534915814207ca489c6650ced244634483751fad21562b98855233905662b5822c80db056403648d982b22362487c15926dd1aee0ac86ba9147056487645db82b2176a447c159220918f60ac863c8fc7056479347d982b24bda31fc1590c7d1e660ac88a2822f056408b477f82b2425a3a3c1591f691bce0ac8f588ddf05647ed46eb82b23c8a372c159111d1b760ac8f7c821b056408646d582b21bca0f9c15903e50a0e885828319a904c610581308caf056431e8dee8c77230c33c45118012000405641e986ae0bd48c741598a2224f40f4815918ba2d5401f8c6f0ada11c462885b38c6a2bba288c5111279147631a827c8a2f1dfc7b0445388a6195c24a451580c60a2c828451386ee40a20f4c15918ba30ac2158c2b0a2631bc6348c570ace07a428a8c508a2730ac0ac847d18b907a66158c6f0c6a056462e81e91ed230ec248848316aa042428984588a2b056423b8c5c8a23056423f8c5c8a0f3d9401c915483e3152c2a185ac83d31b74375867902b2317423e81e915ea07c4586856f0a0e056462e8471160a18d4327884d0ede37ac1398ae283d307c4283815918ba1b74375803304f2144423e84710cee4c9c0f4856f228e243c31a83e5187914462888c5683e314540f88ad70a222e1228ac1f115ae056462e847d16de145449a8c628a2b0fc45b745138c6a3ee2288c3f307d2318c9938c3a83e307c4283caed02b2317436e86eb127a11f433b8bf9264e0f945fd41f182b2317436e86eb0a2624f423e847108fe251c33b932703e209fc5ef850704fe2f1c13f856d05b22f520f8c93d0dd61b7433b93270a22056462e847f08fa251c23881f10a2a145c4cd899903d20f345a68c3d183e15b48a6451182b2317449e847f08fa144c0ad85111f79144e49e8b0d02b231742388b050c6a11f457a856d08fe251c57741f18dba1bac33c8fbd03e2056462e847d264e24c457c41f19f7a056462e81f1127a11f423f8511a64e141e5a683e5169107c60ad8fbd051207c437782d312221bac3cc8acb12aa2f421e4c637063647e47a491c885e31e7c2ad421f8bbe18a20f4cb0d186a0f9461f41e1a69e212a0accfbd09b207840f48513127a056424082f1079210bc21081bf0a0e087c31d8c45165212fc497421f843e2c0a283c93d02b212045aa43c9843e24f40ac84810792141c2888b088a0f0bc449e81590902087c1e485b30a0e147436a863b16a91b561788635043e2bf4639887515bd18ee0ad8bfe8b6730344b18b5c8a232d640ad8c0887931b7437284d90d860f24283cc6f0d5231a21e4c15909b207a449e848103c2144428989d7037e108c178892d13b50bc649e815908e6314210fc93d02b211cc1e4821f239a2e0210fc3c9043e0bc428e8506879324f40ac83c926a611cc24093270b662fec61f8b4d187a2e6401e821f04c2462a2d9c15907924d4c31d86d50e8e087c2d982f08e8f00f449e815908e6300c63a8b9d18e215bc13086a9045e1dac41286528dab24f40ac84730b9a0bc4628463b927a05641e4935308e612045ab863b123916ce28e81590dba1b9426c85cd0d861b546248bbd084616cc8258b328dab042428885170c6a257c43088430fca496422c84dd1235147649e81590dba1b9426c85cd0d86120499385150a26145c25f8abd15860f3461f8b4d0c6a2c443f588608a0f1b7437284d905e21734361821f239a24f40ac8481264e13640f081e916e62ddc21181bf122a24e2178c507043e1474178463b843e14740ac893d0902253228ec159127a12045aa8159085e108428e819b12be31ba28ecb33164618d42b7939b1621141e10f893d02b2120463c8b590c6a47345c6856f12be19440cd8843165e1f942118b11188d087e10f82f1a39a2df210fc21f127a0564240842f084631bc31a86a916b2311c7dd8b10843f24f40ac848116522d54637803726a107b67a187e516e905660ac8c2a832700cc13c918a82b307b45be91cd12861f640f68159032608ec49b805105123e7a0c9c943126607b44a1819307ca2b5a0c9c193127a056423a8943043e1ab42b6830b07ca2c1457486510636210c07f863a843f) (ReplayFast.packedGroup 6 0x57c4e945119e1a3b9c7058f0f1de639b42b385b10a0e01742c2826717ca0b8456e44919aa2057c24840af851a097421581951052002c0908ded0aea115405784870b4a26e2057c42b085e11cc24880af131a066c78e88511e1112466908d5910a2353a22ac421085610bc0af849108e611546908d591a9e00f49a84455884210ac2178455015f00dc28891fd015e1d0c049876b04561922288c7310e661d0c3b6812b045604246ee44919aa23c4477a8ddf08c700dc0cd809308af45941154455806e2634091819b1dee383c77583b7012601748ea432185be185a18fc6af0d5a3c8215cc0f50c5109f62ba89890b59020e87b8829003600640058121009211f42398439010615242a58589083a3ce4891927c832b065441491cd0fa1086e30083f8832b0654211841f239a002c7588dbd007a06ac3b687450e6634d48fe819b1d5506568e681951d62002c6de803d03561db43998ea5043610bc7558d350126066c057421b83561da44168eaf0ade16c42ec86a91d5506ae2b791e8832b3ac4414800b1bda10ac23b842d1bfa3a9469a8e9f1d5e09f475340e7812616c42b3851c810743dc00e8019083e108421185750b5a1c2c31491c51132118c8f1808a8017002c758800b103e06ac145828d04ba37b40418ea51af637f474f8dbd0902120c23d821b0b0a15bc7548eab1d4e124431a84bf0a7a115475787ed085e1dbc8f58d348107097421184211a6a35ec6fe8e9f1b7a3abc01c9003090211ec02e85850ade2b743b28ea91d4e0ad43f284910c6a387c22a84bd1881002e04185110016217c0d5825d1bda039c7908ef1090612040ac87651e3a1e0478b8491097e115a073c0830a22002c42f847b090606ac12e856f045a15bc3b5882501ce467c78640e78ed220b43b588250ade16c42ec86a90ade467c78440838a22002c42f847b0906120440f81ab051609746f6842f0b6e020c7738e991a89020e2b780e71aa2353c6a984910c6a12fc04140e78ade00e4049822f0eca1db43b587711e861ccc412840313a202bc07180e71d323c246258e0b032a0b9c7aa892b0ca60ae4190831f0c661a9c7d745b78f023c7478b8d591de212fc2488039133d144600585110ade217c23d8483035609742db8421045a1dac412864f0ca618d478486a91e1916de2db856f1de63bec31a913902b116de2178d471d323bca288cded1de2002c42f847b0906207c0d5828b04ba1444790856b1dfa108c6ac8e15007201742c28add05660ad44fe8e308a23108477e400b83560a346f381ab051a217c2418de11bda06ac1468dcf03560a3442f847b1bba06ac146885f0902377c31a81ab051a002c2db881f0516097424886490a22379443a88611b42210c62087e516c1144631a8d951a3e376c43088431096211c3b887e50e6620b417384590a22175a324c4211ba916de2118dd48017217c23d8483090206ac145828d1bda002c6f38de11b9e10bc6ee85b71bd2366410d85850a7916de31a84bf092211543f2884310c23d02005c1ab051a002c69040839f721152005c85f140211ec241848103560a2c146825d1bda37846e78ddd1b2e002c4f184911bbd002e2c284bf0c6a002c2d785b71bbe18d4248808308aa1fb43f2872510860b9c32482b30d5a36846db92891b8928060d5828d1bcd1446170851093ff400c7bd85d6939b1aa48c5485f83560a3412e885f1399267e4f1822f0eca3d0c3f2899f0a69278e25f85310a6614d479e845488af3d0c3f290af0012115a4e6c9cd1ad1217e6f68d8308ee11440d5828d04ba217c21784231ad21e046c58d8f1b0a15bc35491750459217e0d5828d1ad211dc228881f03560a2c12e8d6d0f02362c689805d0b0a15bc01c822f15ba24ac439876b0ed20acc15a853b1aee20944168d6f0ca6217c3568d8f13c635f24e6c9cd1b21279618a8227115a21ec08a81f292ff03cc05980f100fe0a2c2ba8049044a451443d897f23b222cc0f9811513ca4d742ac88a093cb45148c290ad0b8e176a4f1c5bf2511274601c8b6a88cb21ec2329122939b15bc6c386352692193a4cec6ed0dbe19e24cdc663142d207e0d5828d04ba37b46d58e5f1ae6120423d8e6f1cee39b42b784910c6a193c421884d0fca1dbc22c8001045d1a0e07b838a843f17e410f4527a13e0ab48038549253e16b20d5d0f700c601846f6808b035635cc6b68fb71ad2097c6c183bb195906ae7db90f709061204293847b00c6207c6ef8f171e223c1c341899b0d421ab40d5499b8ade462c32880010072210c6a887e50846496425f8ef4903f120c240852721ee007409885752206207c4c4c70b0cf21ba410f88c2903f186c6f690f700c225a4031875300be161c2ba859900e60f0c2d685890cf21bd41fc881f04791f466de8e4104be37f2341c6831cdd161e7a6858705a51eee293808a8f033c3c23d8d90835727fc6f690f700c225a4031859900e60f0c04581ab1cde3ba434187810f760f3451947bb9bda3ba487b80631cde1a0c2cc807307860ff41e687d1146a278c40a90868f03279451b8a3907fa41e484341aba1ee018c6f681ab096212b44e6899d079a1e0472f41aba1ee018c02f85991312274451b8a01158e2ae48818ab30df60cfc0d587bb107646345628f4d15420b5c7204989896626244cd89d509c2280c88189c4940740a4815826704e6)) (q (ReplayFast.packedGroup 6 0x296a1d0d0a1074226c230bc6230ae63fd42c686168d3b04d440f436585ea0d9226ac69d09a9262e3b0898a8b0f2bd431543df8e8e161a141c2832211006600c83de89ab135423884d695eb17f449e4af191860af251cce5f1ca20f84737472b80661caa0dbc1b7061228e2577c96307150b6601882d895db373c6ef83e919451b7611285a70b4219c42ed86dd0b8e0aaa574d24f1b952b9e1cc855b0cda18fc6e94ae38b8e1b5256fc7050d892b6e64d8da907ca369a179c2f31ca52b666d18dad05e636d240ecdab103a3942554c0f315512b5e38293a295ab223c8cd4ad38c7e2302568c66d06652b2e1eb82629593370c1c54ac791d610d2562c70f1f3e3e341bd83b1002207747f9906a95870abc974858d25d92afe1cd82d3059e176c06992ee957b12cc91441e9862a07a41c54abb889a002a55cc20b071529f62b98a7c955b168415e86e507152aa6078810d10f5282617a838a940b282427084db1409285e467823f022d1a6e34b869b11991b761cb86d50dba285a3cac13300550bce179879522792a8e34b836c9543061c1c54a7d921e17aa09fc0b1027d29e68ad848a948b1a749334187860e0db40c381831081267e00c899e94773d9c85d4a3986da0e2a51bc40f0ef121b636b886c946b1c3c48946bf841606fa35cc6b90d7d1f8e8bc81dd254e15243f14a3380ce096200dc019003501b625c806d07b128ae3328a9e92cb1c0c3ec495192a20cec4b24a178d2e156a00dc00f003519ae84d866b0ab518f631e848a898f131c62046bf8d7e1b52503cce31d5a0fac74f4a03870228069ac80f88cdb19b4334855a93fb0abc2a8830493c7171436a468b8d16203a249c493109d276693b8fce93a735146a183e31aa926064c082ce937b16fc2ad499f804205424c6c35b0142459a4c4c543229e10d41c08fce92ff1adc35e86d48e63016490246038c0622840b982ae8e4b1cc40b1872491ff077c0f780fc916703f40f78a7c915b11f421c48759d663afc1f18eb482573084095436b8a9e22cc1b548659c4a38b2319c42f0852154c319485f918619da41ecfcf10531de4319481f825e229a178c36b0d360bc23f6d1570d4d1eee34986a68133026405e4781a416190a3bfc57b229d1d6626985ea8e6332340af8cea8e4b056c6bf46f599ba2764749432d8476000c31f832d121e156a379c15b13ad1a9e38186c48d0f0a94178c54f046e0bc200dc01b1191192625b90ba838307940ee81c08c674bc467646178a9e033c00b85ff205a291c3bf93588bb307740bd406b813601ac86145d780ca4bc48e0458988461de2035c09b0de606c403587988b0f05440f9455587360b1c2c684d28a7b3ad467483e51d65134e46186e489530124847427d8c4209f220acf63213d10467b190e084fb153c2d185730c461dfc2ad4195822200aa0bbc6a90d5e3932073c1770d0e1d62057c05f24bd029678c80839e361844738400b832a020c073910300fe169405791cd001604840248315062e089c476827d07160d5c17d82fd1166229c01588cd082a029213ec57509fe1c0c44686c2832b002c090808301ce25fc05980f101e6108c03f80af239a012418a8227115a22fc43d8115225a07cc46686e70b95039e04185ab015e4734414800b0aea01247b1808501ce10b421180bd25a6065400d8015127e235435281731141065673a8dab1ce239ac01e91770d5239da073c0831bda012404280610776017c00d8f630b4a16ac057825d239a0654414800b01ce00540908575095210e413e83950e1e03d420885db0d2a270a208c63b0aa2104423784868953039c13e845581ea0b4c8f842db913218a213ece751b5639c46989003033614443b6421b910612a20c2c18509a502be10d85e1015e020a10dc27d084210ac217808304ba47340ca8829001604846f6857505b6086c91d85eb0b7e0b3c8f88e711cd634c422a89bc8437002c090808304fa0b6c00a842b085e473410d86210c460c5418b82fd0c7e0e2c0f381df037d0b6e210842b0aea01242d58395247646742f585510e1e3e3c2ed867903b20214243866309aa006c237427da20610bc041807f239a002c0908049173615d42d2827d0bc20b6c46183f981ee1b9216dc227062909f62ba827d0aaa16ac2f5427da3c610840988315062e0e2c1ab82fb114e0294015421b8b462422041d1cd1052002c090857521ee007400d805f00c2020c2178929011604c488180fb03be086c2ed86710ce61d4c13e85e7057a0e2c18b427da33a3ffc18a421b84fa162489085a12425020e0ca808b220643dc00e81311052017c2c38ded00c20eec8e6800b0b32012403983c3010609f42c48f3901ce1eec89085a1043619e2073c42d083e039a041d1cd0aea43dc00c882900be161c2938195001637b423e84730106108c29e423d8d2a133a10dc6f50436186c1fc815f05b639ba10dc61b047a19e4385821a8b6f1b6437486288a7b14f42db803d0ad608cc3b287710bae39dc70a8ef11c6209cc94d45d7807a15ac1198769105a175c7158b831c4d175e2b58b150d523bdc707883d1ce116de6f08dd51bba36846f384bf11fd14f67098e751e423bec6f2883d1c5d147600d89588a2300dc3a2873323f912460af886481cf11dc23e8491006e14742888dd51bca365c6e78ddd076e039a288c0371d32144228ec1211e2e) (ReplayFast.packedGroup 6 0x2fbc8b686050aa5145e372897f0a9d141e1f68e7284ef09dc6de441d802a0cac88780f513020e5482e8758857f1c3c15f43bf87321994487426b91864482132c9691505098675e8d530332362a128cb35120e08aa044c3bf140a022c044860704a224240248c0f24164d741204251940a099404482510a2a0984338867301ea022c30390f50839094613280890c0e022c5028931242102261288fb704a20124607808900c21d4c71f89092416015c045826504d6037c72093170a2e36ac72f8e751a6237d42b580390cb2161428387e115b9094687a808b04c209945028251008e02240328a090ce614543388cb3083928b659f8791177d10765cd843b086e4c5c36a84cb083909461308a090ce23904377808b0ec243d4502825115d61d4c07b800f008a366c1058998945340547e786ca9413022c3b08e4111161bbc7bc859315de41d497849318ec203d412086ef206e10dc7bc8fce914b199445246ef94121bba2a0c5490a8224c2130c2611c7e242433d45158a9215042d64261921a09841dfd10301150986502808b21ea1d841308a87048209441df935c84c319ec13082b1a322019451c42619c82281433d808b0ec2037c87a8251077e4d7451c80651bda022406890b3008a0ac413086ee84a31d4c7bc851504a240dc7d085ac9377057c4dd4a09961a294c19e89a893330c5c504831486bb1b549ae835c920f00e401e8d0e903b242451c472f8dd21bae37186471155131e21b84c70875145e4cc8a29067628b2056d135015a1cbc42342b1a2e6346c6da8d9f1aca00ec28b858084cb09945028573159a24240458e4521ea49942d68b9b262e198490986bb120e4cba132ca05011643d43b0826501ea440c120935d163e198454f921284cb43d4722808b103a28ac3818a9f22ae198437582b104ca15e42f0885e903b022c881876121ea396c5029213163e09ac3a986ef1c810ac684f920b26b90996045876121ea2c7c72d826b01be0994158881c963f018c7ee825712263de436d9167206d09966978da71c32099432c45438a8617aa132c2651cb12c764f08a19143a196c5074b1b91561132589c8a105a52c1602e8adc95f3233c32342659be609946d34aeb981e3ce2574ce290cb23542543c6071285281616b808a938f1464502406ba2f201aa497cadf125d0af638582bc8f0316ac3c04879819621e200bcadf002d1f8e16287e2926b12cc49a48d5a25e2352126c66f0499224656f889084d32a1c134425f938e097a499c1fd1ee52426499800a88c32ba4484414982921182574c2d700292b7e95880148c4708ec311450d8a1a43123abc3750ead288e5118e6e914b46ac45242e385c60d2a130cdf304c2369a498c551126113be21b841d09de10ea56bd3931db12b4e5748dde95a30ccc8d5888690cf219c5684ac384e6333a559cce304ea36f2556c70b044e1884569427784ee3ab254ed2c50ab5135e26b84771241046608c81f2950f000c136826715c109a60018bc104d22baa468c70b11a219e24e3c00304c2099c5b149399d2e0f8474f425f84be000a496c70b0ced09c693782709107271c2588ab28ceb220c2524337918a2b7a16bc2d71fea17fc38592e5235e18ac19b867491e74bc42c58e2107ad22ee6de91731d2d22de67f815b1b150b5e38582d710e216ac2c68fd30b4e199419b8dd3044618a436ec2f911310b5e87982d710e216ac2d38a1113261b7445d870b0c5203d444c8e410676283417c8dd08dbb21c42d582d7132622dc50590f314221c2c3108337141a0cec5fe8e411d5237f436e8eee916f0b5c57c48718e16482c315466b8cd61b52434c78b04551f0658989a88cb70dd432d45918bfe164212fcbc104be2d9a30bc92d04ad0e861d08e4285af1c2c12e82d70f820cdc31485f90c2e238443490431181185e12e82d70f820cdc38586290cfe39146e082d70cca0cd445b8760866f16842d391030cca1c2c1cc8621121e0cdc07c88e1017621a4556861715cd0cde38586650732243c31085a10b4e43d472288c115e218fc8b39263205a095c95c83368fa312ac8678a828f831c2c48982d68bef36ac8b98e5085af1c2c917825d0bee169c768867505ae26a4529833d0fa117de12e86751609149e47884b311090b5e16b85e715ad0e8667282751b7d0b5e708825d0cea3fd44388b0d073a17dc16b825d0cea2c1458685f71d5219c42d38ed110e23fd454e90f51c8a149c1d084b7150d0e860398bc10b4e1c2c1ce8e3b07422ab434184d90bf217f43108899001610cc3e0841c8ceb1c2c111933b205a17fc972936320163cb45788ac285af0b5c95289e7248a292a2fbca83095619d42d085a70e16097410f89390bee4af425988f292734c747d28f5112720f5421080f91fb24d92582c25d0c4e09ac2bd8ed095072c1454189b08d3b153c34e8316961b0cfc19c89a490e321c40984b0986e22c6a581c6910da92a0e58284b115052a1e584833f161a2a1c258807b160517762ee87ec962726d41b989a6961b4a4c5484a8793e20ddc5434135825e04d40154b039f061ee43a590a10e0242d458190fa961326d41bb8984960b12b425989ac9607050c0ce89f095fb33a475d83e91d692be625584b3224a2862577cfed0b25207e4638aee8ddf28444c9833b141917762ee8661153d188e00186ee874342841d089b10282))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d5e91081eb21d12d562de88fc84c3279c17089f684b7096c130482b93da27d44fb882b12b92d3e4d4834b13612d3607a82cf23e12d264bc8a8f05d229ca5a1c15f02c63242164c2c9254d152e2a586691ba5135636c84d4968300ec8b44b3d9bc23c746a98e991e112ce62f18532966f1de41ed46058ef2112430283dc966b191408e8b3492bf257c7364b358eba22ac3bc4b339cee1ab47384b2f8aca066c94a4acf959e00dc01e8d20959f35a401c8d1284b72b3c12d43d5a646266c1ea8a3696474bc422589c49547224416681e51545004e0098d40960b00e45824b1f8eba113258ecdb12726395a586ce5115ff4e4c6d54ad795ae377a51bc02b0eba28da2c7c58f22d92bde8b1822c8a0f39bc2838e5091971d74465844895df39a49428cd680fb00cc03e4ae7a2f614fe80a853e95c7487406b80db07b1265e448905b141514fe4cb92f10a7e49ea567c19d033e344a54ec89108ce282e39382cc941339c46a980e519fd27ee1128249058e134a4e2d0bb1eb645ea4cbd01525e2224491182cc92cf07940ee81bc92a31c9c1684915a45a24541f683f319dd245676e83ef1a0123a6356918a8c17182c36a475d81aa23a235ad1370a651a7e36d875c8c471b649d2460b8c46182a320c6b50c821a7a479c88d0d8d19ae01d8d2089ab1b8437486ed0cd5062e0c584d48d8b223436248c1813e245245ec01324551ebe3318e04829b05343d7920b2555106e2b082d88033106c00c47af8b5605343d788bd0b420ebc2b986210e220b5c00a85df15e2260457386ee917b0b5c8008ce28f5f053438885ab0c52169c2d087af05ae22f416b8015043e16dc54e47af875e05360a688708cc319845864469936a11a453b45d5930a0cec4f4426984d2254a1dfca7706962a4216dc9b114e60cec52d4269a36225c20a6c14d0e160b5c00a8dd105f223041df85a705b505360a6826907360e542d582d717fa1ebc5e685d515fd1ebe4a889668bf3393472586a91c9105362fc88f30c4216ac16b8015029a19c415e898123321eba479c2d70e1618a42d585f9117b03d43d745f98e1616ac0a68671267e0dec82692d3117a0b5c2fc890f155a23cc9949001132d23ce2d588bd138917e616b86291ea217e407a88f3138a3e7c00884ee938b18344e4825291e7029c7ce89c911e5265e6488cef1a0a1e4466c463d896e18f4866499599a2398c1f28e56931f451457191a8925325c41a5897891e728644b08a1313c2438c50e48d18626045442048bd895622f414a814c917b12ac2d5814c9107220c25984ad1389175603b85d4917315ac567823290630c6c3cb47d18622465418b45d5932e0b744ca44f984e609fc651406987ba0624034935e8947470c0c443a189f20e8425144f9829a17541d0851509f223f21d0c3a10cf51ebe80086ef19850e8616b8015029a1c442ea85730b4224a41d7862d200207741d082d12332330c37783bf15cd1d9e0288a2e8bab175433e814d0e1a18941d78766894705341d7870d14121bbc92884a28bab05341d785d50ecf4c7c1959001199517560a687110c520b5c00a85f911a116be671815d1af516561a28767045d00a66b88aef0051129e2fe82d7260a430a20ec3dd243a47ca1d0c5bf11a109ae80b905084a722e450c88bd13c2287450790891265053633d82530ae605342538b1f121a10741d090370482390c377854704d51076253814d04a624348278b1f0ae6173488192d3209a1c3c9a092130fb20dec5818b1d083a1652253c2d7074305342534253829a16bc1d0910304a63edc2bb85ad0b1a162c543898e84a7053412983a1220605342d78599142239bc543858d0b5a3aa43778575143628643c488151076217450587d111c23de483a43a18b5e05348008ccf221e0cac47992d3209a094c4f08a1d14320e843d789328b5f053430682d7002a400468489fb1f6e3e746788c830ad223442d785d510621f247e149fb829a0b5c8008d09002a18341298ca711a216bc57b48f3a21e0cac56293408b2b390c667826d1bed0e8607a832b25a641349a08f8f13c228741bd81dd141e42ac16840299c8600a46ba42538742094c1d0827f0b291f46754826325e22c8c0c444a7a00233f20a6ca830cc619e4387870b13f605344e48b231f3a15dc2d6858b094e47b4251d0010656330a0a6ca830b1a053425187d126e623ca594cdab199609e47204b238cc6388433c870f0ddd2c7e2b9822504d52c3633183dc960716349aa4aef82c6057c64546539ba63f4a135c51504d623f2326c6a70dc24482299c6530a661932561c2011e9d1e5609c87948b2b333c13c8dae89473cac938896889433d6c79584a10946165493842539586329a0a6d32d04a63fb412a814d094d2a6e2f985d2938715d4566494d819e4a9a1b4c8ab088d0d9e1b3836905462532483c5f31535150e7428e8307c63a32265c43b086e132c4e145118aa2150a044c19b0a2101860459103120e022404580f3257201840218c0f1f1e1d4c3778e4095d700f44e649078116022416b890725712a1e16b936d048106d635f8115062506b60da81ad03e504662818115822a0462504c70d2671278e2588df08f1b1e3417546bf8dda1b7c33b44f3830213cc35f47098e122c0a2e0c5c113c5281607a9037048124c614082731bc5241e07a801b04811aee07a86ba8fc3) (ReplayFast.packedGroup 6 0x485c45086e90dc603dc1af80a316b210da0dbc1b70046018414680271bda05445cd91e30b52440c2d282d712720c8490d836f0e3632642a7811901ee134c1538fd08643082c07d869d06de486a0dbc0232206173c16b8b971c81008e030828d0516173c01381510ec21d4c881859905ae008c2e681b7242e0ee44ee83b914e60ee4252836f13620cec1008aab152e17c419043b988da127c25283b9067612cc2e985d10be62a52252c061023221e41ff885c877308241b789ab16fa0ee224fc9a90966174c2e8890688db0b5c53a836d85ae2ea20dbc02300c205445cd85a90b4a0b5c11289bd0cbe0fe4288402380c20a3414585cf004e37b40a885a90b4a01fc0408023036e10da1afc02b24860bfc57c41b7844a028c2e48fe5098e00ac26588c305fe191a011cb9b0b4a097416b9217086e3e441b6835f0ce6176c0db802309950d7e3b080df12d20d7a1b6c0df0cc619c41afca8314a906de33c85c1119a10ec31f8fb082a3009c6f680610b4a173c145828d02a202cc1af415182a20184040847501e203cc053836d00fe1e6488181b700c209745418ad6836f11d48278663077644840f18b73036e0c420a8c061014e0db412e818d02a212dc4cd415180c201fc0408b7302a106366d28e771b5639443c18e6c82a303cc078810d00c201fc3cc825d1ba205444478aa907822dbc0c6928686db2bec5bc850318d62fac020887286bf03cc07880a7047e279210dc663043506362b7822d02fb1dac412864f226a18d474341198a9e0c5c188811110f5009e01386f1133a4c5c25b8ab4804f0db4030846d01a201fc0138427096e1812013c46d20920db425585cf00c2440c013808100fe16940798119005605f414586971ba20a3412e8599250606342a984330dc6173426784f6831b41242a7811901a2102c24f93170bb612740f9835f0319127e07a8b0c86db018488185a508da009c34b808100fe03cc08c802b0a9e03442e7828d04ba243482793170aa62ad451086790e060db4512849f084e06b4266854d07821e3458e436d844a12940f1836d01760e2c2a7469781e6029c113850310f604669828fa91219009e23680f3014e034408c8061051a034403f846d01e600840538a17010216a40138697262e28842a9806100fe03440798021004e0a340538a170dd61b9c32388888dd70184010802715520c5234bc6e9117e1baa236c0610b5201fc04088850042009c23688ab05fe1562236c0611736034407d820b110a009c2d491030b4a0a3498b8ab514421b9444b846d26c219cc2ed863f0d2e236e1c58310912f154c444c40d11992216030828b0ec21d4c88185cf00fe02040398bd5005623c446d888511ee238c0a0833b1fbd13de44482d717ca13dc44b833b123122261e0892311122a6c49344f78a9e0dbc5f2894509ee48d25efc25d17bd2f962a7836f078217cc1904bdf844a037c52a4bd580c201fc040802323ae28dc5bf8ab495d311fc21d4a5595d2377a3bac58500ba1dd24f1ca6d1486294c4f18a6e947f12c480e485d85ae28fc19d89b3134621744d54a3f94ba295451f885d90ba3d1484c429d8b0a0a725e8c6471199229e04088a710f6026c8d148a3842e228a5e3c08b074123762b984d28a5313ac22e88dd0a521b8492a4bc585120a340a6406b858a01aa5dec50503892bd607a8af497574dc44f04b9d973a2a3a5cfc5050d912e7690d8a7486c310ac2bc83609733033c9ae85590c81299e36c936893fb3264533938913f90ab62e382ac95b303448638b9285e72b649c98e3705e639725cbca731d6e2a3a3c6c8e305be23da3bacc07056a1e343ba46a78a9e46947e289050d4d2e56217842d0d912e4e04d90b29723341478f83eb1de12e3e1f58d44971b008417d9166970f27d455789ec970b293c53b82df15251c6e38d8a748c2b18544f641778d5a05dc73e4b839cf21aac73d4b81a2be29da5bec2d723410a7615a805d0539090e2c18242838714140e148d9a582391a1eec8d907b928b65168bdc940b0b5c50246158c2a27da5bbd27f062d2d1e5a38f5696eb17a41b04a63844601bc01549fd94da27bc1b88a6286c3153c446880c8143028408a836113f92dce059819496df36846cb82b51b5529e653c831289d3066c2744a89951a2a225b5ca1d09c228625b4c0f5269a47c25b3c245218d2ca607a91f107361b52589c50510192ace80b8a33059d261e52789e71482196c52540dd812e03724a7c94f130d24c659484f989f22aca13bcb13126209da589ce731b5609ec720492d918624b23f1ceeb19fe0fac78c46878b4e1a1a301c2250c05190656f8b12890b2b7c24245bb8b7619023d7c70d0f5d1c261ca87088b8707943f142c98b860b225b2c03315e300bc6904195844e06524dec2251379251600a82d71289249e00a82d7124d246600a82d71231225e00a82d7112d23de00a82d711ed285e0138a16906f17c441b4555844615522cfc5610b3d127e24f913e89af1a5426b46878e162bc2249c4b30925180e301900681cf137c07342f18d0e0bc2196c227065914361c8850c8bbb153c2ee436785fa0d9a544ca911512137c4fa436986d2112417f875c96c32094299466d94ee489454944d185f219b419a88a109a12d7e7238d31033e39c25aeca4f12fa0b845494b5b8d3e48ea22bc03908ad2d669098511002d)) (q (ReplayFast.packedGroup 6 0x27d403d89f9096622744f68b870baa0dbc1b9866513d6208c36b869b12250306060801f13ea080c4ae807513ee01ec4fc86f9109e205439d807704c2203c3d488130f9e12cc284802501da0ba44f687ad26821c3c7c789e906de07741c8923305a20a641bd89eb0d120d3c18e88210be2183c4f783fb07960b72076c0c1003e27d4101895d00ea01ec4fc86f9109e205439d807704c2203c3d484b302aa1c8c07689ef03a22d9c80a85d5053227b438792a9075627ac1b790828183257403b801f13ea01ec4fc86f900ea27dc427881510761cec40987cf096627840b6859d07a6186407783fd1f8603045a04075803e27d403d89f90df20b5c4ae82cb02d6278403a84b3109e0554919880f175627a43d482be82ab1be4485909d03a6073c0ea815485970b8c4f88663059616ac25b8b8a8597007c4fa807b13f21be4427880f0f520b5c4ae84b313c20b2c16f42e3803e0b5c4ae89f500f627e437c8203028612bc290880f0f5205ac4f0807505964a5c16fc9ed067a27a415fc3ad13d6009438587d913c22274030934107620afc936836f0506163417785a70d2a3dfc4f942dd96ce28a42ea92a913d905ae012909280f7007c4fa82df05ba278403d82d712ba0b2c4f683950e0a009444e816b13e2198c96188c50da905ae44e807b003e27d416f82dd13c20b5c4ae82cb13da0b8c101816b0e96204c28d84d922c223ec46285dc85c701ec16e89e1004a227419e89e9145623144b2407b85ba278403d801f13ea0b7c3508203004a227c44d89f70dfa24d42ce91f51026205440d874b0f9e1fc441d87bf25420ff40e389e913da19949b391030e1212dc0b689f313e24194424814307a215a42f784531eed0b7e00f84b313e90b7600f89f509660b7482689ec825718dc083812a85bb0b7438182df258627c4171891313d10b8e00f89f50f1221dc40980730f36429c88842df8e060b7400f89f50e020e74012889d0b5216942d5888d13ee20ac42792dd0fb2204c30a89e90f360e6c0678141064e1b9216ec025113a175410ac21512c90b2e19f82e284c3279c1308fca842b1a3434788cd1455071e172833f074d03de03083a0803f03dc4f3801f13e2050c25885cf12ba07fc06280770976071c07687390e961f3c3f88165024219ec88f85990caa0ff424a83c32161071e4f3826105ba071c4f640f7842a0ebc4f6839b004a227407b85d50cca1c342fa86d516ae171c466867681ef007c4f884b1042a03dc4ae83af13da050c01290db0e961ee43af909313ed085607b895d075e27b4100801f13e2050c4f08bab067e12c486d87490e9a1d2c3f7873b0f721e8c1d389ef0d9a4b3482340f7875e27b4100801f13e20b5c4fb80f713c20cfc1728ac30f721d2c0b5c143096232aa07bc3af13da080400f89f1028600949ae8245047627a42ea84b10cba44443ce87f50e9e49040b589ef00e6416200fc4b9003e4c7c4ae401f81ee27dc25c86630e1a009406f80770c5a14b4292870703ba077c4f684d908a21b54174801f0d0213244f789f30ef20ffc26087fd10021cec3df87ff1586279c2ea9033178d007e80c801f07960c942ea40f7913a009425c86630e1a18b4292870703be1b5407b85bb0c5103de15e8fc4804b0b2c4fa920b05da008c012905913dd00961768985059627d410a84b913e2050c255920b0b320b7c4fb80f50bda2274190807b13c216a488189ed0dfe080401285d5106e032407b89e68643050c51f87cd0f9e1b3441c861c85db261416589f5042a12e44f88143095603d44ae807703fe0bb44f780c71f0a0f3c39b42ed930a257403b82cb13ea482c2cc82df13ee18244f3873f075e27b210ad20b0b32261416f89f7059627d4176895d00ee07fc10a860913ce1cfc29689ec842b25744fb80f50bda27bc3fb8f8513da1cf410a883f0c3a13f437b89f885db0b2c98f89f485bf0b2c4fa80f50bda0b5c2fe85ff12ba27bc4f380c7130a01dc0ff8f850e6e1f6c772844313e20f2c25c896903b618b2165c519130a27d417689f705be257425982ca85db27d416b85fd12ba27bc07a84b300ee1c8c37e86f913ee1a8c4fc42df85ae27dc25982030dfa146407a86e30bda1ba48fa8ac1102a173441d861d0b32440c4f68b8706960dbc2ea87ed1046273c4fc42cb8dfa03d42f69113101e20543ed873b1076187416589e70c1227bc39183eb0e290b2e10180c520e50a9e03f8060836f018407c415180c203f208cc7ab2115008e030807f0046002c08c80d1084618145bf85528233054403085cf010216a4011800b01a201fc14691e30ec206dc08c852717bd06de00587b7096e120455a9243062a089c58d415180c202042d4802300160344145807f051a089456c8761023212dc2408ab51636475c921411982322ad4486844c8233052431c88ab146d03de2fa88a080bb0db416f91ac804f15bc57b402380c20a2c146825d004e37b40a8802301ee01747588e411d3e37f46de8d350ade0b7c2c28b0480bb008c030828d0516173c0138ded02a22e6c3b0910304ba037c7588e411d3e37f46de8d351d2e15bc2c287fb0eea017401c876d1c3e2b7439982b3059604640db896911063aa20dbc6710ce6401c1ae40f780460184146828b02a216a412e80df01ee06dc7208dfd1b7a3a5c176878b0ff503de030807f01020b5c56f80cf26ba) (ReplayFast.packedGroup 6 0xcc01e8c90894f129c6f185631b95129e2b285711db907060e0843112cd129628081c0893f151414a4495862a37248ad43018aee0c02229c25d0115112612e80608887091413443dd8bb60e821ecc2870efe01d482691f0870f31fc5c78d54837f071412d801e831b07940ee81be813307ac1998a32812f04dc8618099094e012c04b8c33011a0cbc7b18481031a09ae2d58296831b0534978826b19d9026609b848108fe430c04e84330692025c61984b71ec618141ec809906c633b204cc1371866430c04e84b7012e18141a484bb00960264240847f086600542f089050bd21c0c54f818d10aa182c49d88fb048a228a0c6c015026e120423f90c3013a10cc4828349097612dc02588bd012e02646198a9f0bd217847b1808d08ea0cbc4e4818d06120e1c6e888a2831b0054188880d07e23ffc268910f03190cc64e38902865f00541a4804b061a0c2c09b8099218630cc04b832f08fe120425d84b71ec60cc48ab844321760f746e8870f11450cc609b804b06920cbc25b84bb2186025c619809906160c34994867105124d0419888a288870274219857b201a33b41f8c5ab0ce616944798362865f04dc619804b010a04dc221832f07e22f1448a43f187e204dc1868443046e30cc45e80150096114c5ad8a370891114e19783f1026e430c04e8432889304dc1978c33122a3f5413143f1826e0c2c2218237218611e421883f088873e2c1d043f1813a17ec00a83f11f350cbe1858137218602742178fb70afa11ec00a85fb07e105de2fc81771705052e0a5832e87f71c2c33c43f1921a413c33d85cb11862f421e9c30d07e10d261a4847f13390d261e9834907e321fc5bc434987e2451405383d30a06000c37383970dbe0e6c18686c707f62f046058bf5174a2f8435682b506922a621fdd14500060e5c1cc83fb17ba2efc5d08bc306360d243568aa687f745140018399072a0fec18d8b21056a2eec5d386ad13810fee5f18b0717450fc68a28bb517ae0c346028b07182d0f4e240899c879f0f3c19043d180c205321e7c00304760b34240814c8773008c14743ad807e2c621d3c959071b018c0c34367824e178c89a4173813e05ca164c447059211221b1c6730ce229f21afc8b71d550d7618d9332869f13fc288433d83ee07ec4d4433787220e345294327933e2302192c70f1cc10c8e2a78336838f071c3f643218b560b5c5e3431d9ec22d843e34301851224ea17ec19d024d0bb62b7803304f208ba171c00b121a423c16fc015008a004c58f42dd8046469a166c02301150b2e14091dc810f021c48442bf9ea6049a13ec065096e1f840424261950e466212cc0f504b2443c195826105a207747c7426180c20964195910f01ea098497c898084c3144490989bd0af216fc47e82590656443c07a82c525f220f212cc0f500c203e4214842f04b216fc87288fd019e20a49ae425980c203e480688ff148e484c502826113920962130c0f5140a40dc108861684b3264c03080f51436173405d8429085e10c400f855310b22dac0fb8a131432147c76d83f119fd075634483751675043e049810f106642420e3c54f0e0616942d486c4834f219c12c814c83071b0c0c1868f0d1a23320c3c29100c1060e8ab86c282f700e48b891ea82e74bbc16486d482d71f4418882fb06c6225208fc023008e0a348d340ed89661e2205fc4bb261d01ee07a864323e101d603d89810af601d437186db0ec601ec4c086a5017e0c1c2bd85ff241632cc16680d315be228411a8558817f15ec56f807b1302228403a85ff004a1ba437183070c8e02fc239890c817f1b044c4407b8af601ec0238055017e0c1c1c0814d0efe2a8a05fc07b00a20c4c03d8055008e0534028857b017e0bf4448914f06c6203205fc31305fa224427f914e80f715ec03d86db0dc6069c03a407b8af6265c51788d505a6060c5c681eb175a1dfc05f830d023e01ec233846080f723542bd8997171a060c5178bad0efe168c03d40bf8af6265c2df88d503062eb43bf827d00f7004c14a40258af62b7c806804d00f600949ac85bf01361a4c1c080c127424c4c2188603017d0306123824906ce156a03dc04d201a15ec56f807523a201ec16b9313086202fc1238249118e00ac230812f05fe05cc9ac82d103d6119c08f40bf93022354169837f0bb101ee2bd807523a201348068adf0b9a17ac8ce921316b214448a7842f0b7a4d8c2258431017e07940ee872701ae2244989892102f6061c1438289048a4b4c1b7807b15620e340608a9312f626cc53f8a6914ba2a2c37d82050282143c19d817921fd03061c682e912a625cc4b6897704d225bc0a082010a1e05e450f407b935229dc5308a6d14ea25c45388a5303fe1a242f881790dee43f4286867b14e612e453740758bfe48ea012c8ef085e10c4806802501ea1a7c1c4931324320a1c1448ab0804b01348e882d112a24c4c0ee838902f5007e4c2807513ee007c4fa807b13f21be4101884f10361efc060802513c2071c88189ec804b0304881816b01da01d401289ed0c2a17540b6c665217d05ae07680c1003e27d403d89f90df201d44fb884f10361efc409879b0966080c012816b13da1854965935d06de08ec12289e902820c8c80482ef060103b600f89f500f627e437c807513ee213c40d87bf02d627b40768ac282d7440c06040ed803e))) (q (q (ReplayFast.packedGroup 6 0xfc22cec003118101b6001806c8b13000c46e40a1800602822c2c0030c2d1236001848c8993000c26441158006045209fc003027d15a600186ba835b000c0d643f980060fe228bc0030a2d14960018aac8a27000c4bf43df80060f7a265c0030d711176001875887bb000c48743d38006176a1e7c0030c7d045e0018116875b000c3a3439b80061b92086c00302190e6600186d483e7000c0f9439785d22aba0b7c3f302dd0e5686f845d10090d2627081fd210e3e5c9a5430580ee49244d9430183fe41ca164c20121450aae00f8b0917010a065a1922884e3000c1ee426d89960182133c713058d0986978830119d9097e2708512847f12dc33190de83e31c0c33188e483df198c53241e784ba01840f781e703e232f4133827083e3079c140827083df079c13f827083cf079c138828504da37e20f3ccb119a609bc13841dfa08e23ac16441c3a176052453141bd8bfa11949bc410f83fe407c86d40fd9152482a07dc2891f3900860f88667129d000e0f786df03be000c07e80fb0046043c629802118be0f9c61b92c317dd008601086f103de1622087c02103de077c00180fb085e0d24087825d004211cc23e81bd16f2319462c8c6b16a22bac6264003821e06f4001823b0522043c0de800304760a3c01086f103de12a455d41bd804206f428186be837b043c0de86f103de1b7c0ef839b072a03f42d1410f821e06f65e08bdd037a2f6401086df0dda19e42408b3f0386140c23e847315c22f5c5e9803102b60b642948567097e2f6c2108bc883872f7401086ed0dbe19e42408b3f00062d8c12f856f03561d943b580ff104a467c5e9915d26162efa010c021037b166435f410f800608ec1cd839504c1008637383970de21b7c376839b072a06f4010810f176e4514840862517362ca2087c10f004623fa087c39b000608ec1ca83cf04c100860de83ad15f6000c1cb839907362f0c5d08bf1179242048a282ab05522f6c58b855100420c145df810f06362f02087c39707320e545288a5306e20dcc08741bd875a070c0de81e717b22f0c59f8bc10dce0e5c1ca91cd15c2056c8a987c125c62c4c00f41e783860eb4001839703be079c1cd8395056a08fc5208a4306e20dcc00f907d149d08fe0de83ad0b0a30620dec1c3075a000c11d839703be079c1cd8395047e029c0de801f07a60ad41308a4114860dc460c8569079f16ac8f841c3875a2f341a48003072e077c0f3839b072a0ad45208a43079e0dc41b9801f0386293a1e7c34907360e5460c8569079e47c21e9c525167d0eb635f83d3075a167411f80a70ad2000c11d86f10dbe0e6c1ca82610b470b1c8f8459d8d7e0eb42c2c00304761b9c36f86ed07360e5413091cd178a23fc59443ad87a62cfc2c28afb072e0e548ae8bd317ba04242b68f610f8e20941d68651031e1a841c54585945a2bea1e7c5ab079d15a60118f988ac707940c086568ab31634329454b844622642ff854b0b21155601180cb00c22ebc43d454d804602122a3c42f0389135626a867480f3123c03c452b8b62024c79f883317ed14a60848b4689a3159c2684527833a06646b0452583322f0a25cc4b91ad200c46514523934228f228fc663150514365ba86c88a070a3404344fd8c6a472227bc2792281134e8a080070e5513460838637184d133e3b58825233d132e1a48aa88607151c181417383de05ca20cc669259d06c61a48798835312d429440d581aa1062043c023010d054616b81508097012c05e81b1069206a2246c63d09191326468831686d3089c1b444c78086232a034c58b00d104fe105813e8983089c59a44a386922b52232c58b09450c0e33288ae858f16ac31541f183ee07e40fd895682a305440f88225804619ea0f8c1f1099216fc0a883a1129a03f40ec8225229e4e8412489bd0f3e2802112c1f11406453a0f8c1510b7e15e42bd85e90606288a0a8c2c703e2084c26580cf073608948a785790a561e3c0a888a70a46045c086848a858f41b40f8c465058e03e49ac86930996033c0f880f505a60e6c2ed863288cb0b1c0f885bf0efe0c0e47e829704b10b1e181877f0046132c23282c7030d119626580cf05a60c0c3bf84c7229e14442bc84650982411a232c39b019e133c030824508c9133e112809b09a5119603f8081201e11940b584cf0715119611284d1086a0a8c23292908983132c03080cf00fe02041128ae30bae052451b43038b7e08944378023153d0bce24c8ae283e30bcc2f484cb05e60c0c01282250736033c04d842f09a613dc2188429089613f4260935d03e224f227ec2250b7e230c9ac869309960e6c163897f101913de2df8297051e15cc2aa44d380c203cc43d8aa90862045c245430389960bcc1cd84c7095616fc11285cd201e03e40db861b04ba0c0c151907513fa391c35b86bd0d061b544c088c3050e15e4586430389960bcc2f481b7044a03e443d916700fe02041cd85bf13f613041818b9885e7132c2df88fd229e15e417980cf1ce210c421280f90896175c44542f3a29e15e426c82f309a34d646ff42f3a29e15e490985bf11fa1dfc265822505460d1c558888b00c221ec571916f04ba123c17d82f289974394265914f11d615e421a84cb21021dfc267c47f1b91133601180f8899721ac84044c9a1ca03e2263d04121ca082c2df92a701f5130606786408973) (ReplayFast.packedGroup 6 0xe2b9847901ea0b5c2ef85e72332168446186870a4a260404c9017011640041578ce30022000c7cf88da800b003c002870f0571003e002825d00c21c3c91783ab221e400468184f919c60b2c5628d00800b001412e904d04b1001612e80610e1e03d41e880050c563e3433885a103b60f7427c85251f3e3edc00781a683ff08140ff89a8843f0dbc96c41c58e7a0c020d7c29115e60a5a033c00310e1012e78d86ab1e39000e2d58061009605342c682d7002a2f1c33881c50b4e16ac030804b029a0b5c00a800311320be42a540038b560b5c5e3867100ce169c3858137070a0184025814d0b1a087c12b8fed0ab246642c2800f096e0cb40018f9f062e06bc28e421f8b560184025814d0b1a169c38587d9043e16ac16b8bc70ce2005415e870b0fb204dc030804b029a1634995809905a2171c8d485ec843f0cb487840678b560184025814d0b1a0b5c00a8bc70ce2019c0e2c2550b222c0c9768271057a4362033c5ab05ae076c2d3870b026e0184025814d0b1a005499582f7208622643ec86950a021232025c1370b5601841d086710e163efc02585ab00ce10b419a86ee80cf16ac0308fb70e16019c1e282b908e6158a033c04b0b561c2c7df91c70ea61bba025c5a10e1616ac025806704aa164433f8ab325da0c84215848107a64bbc0e240678e16199403381ad890219e2033c6650e1615d42d582d7002a019c38585ab1f6e17fa033d2e50c521b742ac404b8b421c2c2ba85ab05ae00540c783c5085a013c97285b70c523d4405a821f1f3e15640338fd301ea221c02587dd09d206b40bb414b8496052a1b2d0ef06fe0d92301c151206d0a167398285199509ce139912a8bff0c84338831507ba14922eac5d5119917e65478aaf14e90cd62f683348bdf132c0c145ed8a02471a28ec51d11e9093e2d582cc81bb093c452406780ce03722f4cc7f07d235122f1c37f25b5142e2d582d70a16127a2eecf151bbe3c4467e8f071e2e00cc4e645db95123c422ecd0bb051d175e1c487b48b0f00f42c345c98fd62c422c3c1ab0eda1d143b287e523163d5c26f8f5e8abf085c0f9454789022ba2163c711058d147656d8893132a2bbc8b986a91ca6064c66243c19f6625621d6c01500863d8c92e8819075a147401540698ada3dc200ec01d0aea270c385890d120201a431d415785660f04450403b8076055a297c03b2689141601d911489cb00ec86041d78076075a1c4c03b0e410e0e01d875a825f141409b812f07120c5a097d2f5026e04bc1c48546825f0e2409b84e5025e29e481a838321ca0712272d2f50af604dc27283890c464dfc2f088b48a1f0654568450b80ca0a520c1c703030514262bd8016825f14141c492f5025e009496d412f89ca14141c4869f0c4642fc18b8311025e3ffc40644e5826e13941c48bbc89d336ac6b9895f1ced139609b8389062e40345cf42658956099223cc78d078110261438daa8807286454782e514e510066aa86111aad0f4607a832120fd0f1621783c50e1641a407a8586878b1c2c16b80150b5616841908621085e19c415e83dd26b214941e8809905a215621cac58b13360622096c15b025906a600f8fcd135104ae51d8ae6813b06a436c86d7072900ee04e803b164e04ac2168c2882570274636840318ce159c01d8b2702562dec02083c48257027401d8b270806319c636812b160200d42b383c5878a3dc2095c03b164e0274636840318ce04ac5a98f61078b1f0c7a18401084e310a095c03b164e0274636832f004611e4630930d189d0276636840318ce159c01d8b2718b604ac61487e7260e313c40188071e861f1c2008f710a5e3d84621803516f62d4c04e8b0104420cbc089887b00c104ae01d8b2718b6100c6338c6d08464bf4621403b98da100c63383c5189e00ec62d86a90bb230a4095847b16a504ae2048c430d5214242748807105e157c5d880a30b922024425819b006e159c430812b0a762fb479f8b6d182500ee636840318ce0f14627803b08e2315201dc4e518520fb4630803b0a162dea01dc4e5185200ec2b38eed1ee1142e1f783e11602047c61c44e5878a11dc62743c5878a30a42728c430fce107c62d44e58a1e2d2c3eb87e926110f1601d83c48813024c287850b25fe176a201c40309ca10242eb8c6c8bb7142c28493008baf2c9c6218c290ada175a201c4e5081231b45938c43080610ac62d44038a16142420187d70fd2201c2ed930116a5176e23d9309189d13962048c6d164e13942108c2889cb177463085db0a16142498c85d90f961f1c356876f100e304c272819b16a60c345bd917d179d17762de850b0a12177447e84250642316c98c87c30f8e1f94403930909ca313c0cd847516a5177635085d90bb7109462d45d98a1614243e293188baf100c3e991e686f30e7c1bc44e38ade133a204cc6d0bae142c2848429086210bc5d88c431852316c20487d71e86201c3e184e31ec214bc3568b5316f60c3460945d7a1ca143c2858429089629ec9ac8431207d09d613a822e8bab171c1e945d3920a2a7a2e8c0910126389a261c623153d114622884c2858f03d4163413f827e47ea2e0c0f505a247c22ddc01b0109068600a88bd186628dc1ed415782ae056c0d04563999639dc6b98dab1cda15bc16c40038006158a2d1c003248d0c9e001832686c7000c1b143f18006)) (q (ReplayFast.packedGroup 6 0x2c40d041e18b322ac42838e7700c216647288e41111607846d58409061637d471c831b0f2e11d473641e18b3208a411881870ed60ef441284fd1cd907461e483071c71073e20f842d1cd614ac69841c99ca239b40d68ccb1cee15b416c8e40835b47342248b0c811f023c6d58ccb02b638e4083825d2282023c6d5856f1ced023e06e8df5051239cc665812107d6397c1f98e6f077a023a06ece39020e097418d81ad199600c40ad80dc835b38e418d810704ba06b46d5803d0ee639da0d6ce39051a39cc1e48e76835311cc23e8e6d1ce239dc31a91c91086212c3f287451622249473584231a61069e91482810b5d068e2a789050ad2174c2d2850c82a7073c0a981a2834321ec0788114833b011c11c4197815e472a03dc90d00f5064619085ac813b13ac04e40ef8e0203ba074c1c9039e074403b80e9032205920bfc9b312a6268c60d89b082ef1c0c27a40e793aa12b44ef40cd85fa1ab459c40b59a7234dc69d85871a39020e04180990c26492c3088f210b0e3c3204cce6d1cee36ac2c38d72811f35cc7208e73199639dc20d8e6c80e3362c7558f0919fe3c6420d8f1c805320944304011809e108c014801100e2023c01180b3019a070c147408f802201c4211844b0052013c2ba801500f61b8c455808f0c8a10641b4809922f60a3a038c423009e15d44a580e70aa61de4232801500e100460cb800b005205fc00880b504e21b8436b8176816b065c005802902fe00442178575084610b42d2819d009e0c5405a84730fba413c2e5809b060612520cec42f085a1694276800b005205fc240847b13362a0c2ee4177885e10b40bb4197885e10b436d86e9001600a40bf801102ef19e40d68473016b12e405a8567025a21343b792b7194636f46b482d91bb904b62b385330c9e1aa431a8f08816b340c7a08eaf1b1e3c342b7812c80f701ec223408f921a11cc397407b8ef21194038c1490eb900a6216842f0022140c7db8071061a0c1c03d822102fe060c014407b9ce2332c6b98e751c8238e4354815b00621342014c5a50aea13b418685ab0512140c1108423085a03d403d80bb2206291c9ae838b124200a4046c69b07a501ee07a85a50aea13b41448221085e108c216804f24ba248403d90cb011a2a240d0808f1dee38ac78d8e0f1dd616c414e407b81ea16942768307061a16ac1448503085e063c05a92d306fe24fc83590c7157e07ac85b82651e2a36249148e890ace0d9a038cfb70512140c1108011085e15d4211842d268201c40d3819702ee01ec8e882d3094a4c4a0bbce71199635cc0bb8e471c82056c299819d03c1065e07a8196834f169427686c90176291c49081a701ea39c46658d730de639020d3d3410d9216ac9ae802907a61a6c1558a891d7900a60d38e710052275a0d3cb7d157a2e5a038c5030442108c240847b065e243405988e10f2a260c2328070832f1b246658d7302ee39040ad89b482ff09747db825d010e24c2073c94b088d026621180e6802310bc211842d00223bf47908f1d1bce026423d8f0f01ce3414019856b046645dc3b286af0fca3b0c59883091d1d039e027800b015e153204cc0111bce10bc790856b08463bf42d8842d1e3a15d402780a71b22026401e836f046622e48bb8eb1062a1d943b686f71e861d140738d05001610f42608f751e1d039e2b5827902b645040938009032e039c8574099885e3c840088de71b2200f4761842d08463c748d98efc802310bc2818d051cee3ac413f80111b2200c40ad8099060e03ec7478e15020e0c6c06ed0d301731dc407f853921b902660088503085a3ac473b8ec3073e34146c8815b1e3a06740d440119e4239dc758832f061a10b49908ec31e3a1b241cf86af14ed001611492811ab200e478f823122663c82001c003000a00441d78a188023026400180050e1e004430680f5017228348818f8f24da4d043ec910f03ba0834177836f06b20b4400f8a0f05320d3205cc003000a264c0a08003000a41349a092ad071e000c0028a1d1326080c00886fd0a3202649698f8f003e0844499817516d60dd44b0880f1e8e038c1c4409980c212ac1d0401180060ebc00780110006286c0308385074212ac43e825280234134001400f800a000e00182d7150e2814007824100c20b1407b84ab0132004420180b914ea286c19f80dd240e05fc90d40dd81ba482400f40dd85ae491454983810f7502e600182d70022100c04c80f7150e08ec03081a705ca12dc50a80ed10261e6c05c91ed01ba3de412b40dd84b2007c04c800305ae004420181a701ee0904076880f0f52204c3f882e5096e28540a18ae30956281414c8a0f14520dc40ba8a1306a61b4492040b984b2007c04c800305ae004420181a701da20443aa880f0f520b945028299001e029c05c91a9141e171c852908d143a136451840b980060b5c12080f523a2069c17280110806096400f8a8710d602e450e80dd0dde097a12cc00305ae09045438a05058a018490342578dde444450641a7942203dc0018061001e281407a81b711c2069c13f86ef1ef24acc3328673131d069e00181b7142201840d38f9d1261095616b81d904161c6c8fb8c98834f000c00792728133000c16b89a913260b944d940118006018416b878f0481000e195800325ca4662001c01100060caa008c32b01ea41a2007c1511409) (ReplayFast.packedGroup 6 0x2be3de881701da494a04cc00301ea4d741239037019e4e5c301836f013202bc00f8377038e297a057c39f041647ec0d88d7a813303d4001939726ba092481b80cf0c060264903801e813304841b7818f06ee0dc452f8a510d9213c41898dc91c9e0bc2047ca5305d22972043c227020900a69a0808f0902026423e8473015e021c005808f0206026431380291ec6120487084a5062e465c22a4103811e120408180f1054e03cc03080b30991040e047847308fa120404c80af9afa3b0c69e825b1d823ae475e86a90ace218a047c087001619ea043c54f010e040c08c83c70092108c21688ab015e023c243846708be1d74302408f884602bc374804908f61cbc04781110b1e131a08cc103010e01242a78473078e108c39780af00c20214082c0f301660682081c0870092108c0579314811f19d405983c0810f02640478103090222b4906840b097611cc23e80992306140c313919700c2140c04c825d11b20cc47668ecf1c06021c7624103811e0386281867a811f0f1c0478481062d023e03080e1083e06fc08182d70bfa023a081c54f00920384207840d083e06fc23d84d501ba097404c88d9150a040c7648d3f1d8e3b2c4ff8dc6820712c44d940e1809202642a788ad015e038433e931481c3012403d4099885610bc04c8481037d0336001803e8133153c33d8421009201ec005408f89520b7a043c6350b06167a034c4cf0355001e07f8771063609bc7d38007048500fe73b8029007e288c2248068807f00fc047806904ba021c13b406980d235cc01f8dab007a00a47378e4102be15bc8a68e6d062a0bbc5e581ab0b2a45043b2876d0ed6002408281030ef61d1441287a5024e14cc3278343023207ec845853b0c620c643dc87bd092a1e6c0eb8e1b06520aec150408f80d235cc0148e6f1c82057c01f8dab0ade00f45e58ccb12620fcc26982ed09ee1654739876d0ed60414081820500221d144128d31024e14cc07085d7211500fe014803f144601a46b9803f0052390404c8e47060e023c1d0409980d235cc0148e6f1c82057c0668e710856073c73a403f84be01a46b980291cde39040af80991996047c01f80371ca234c42818e73079238e41838e47019a10b4738411f8132332c023823b0052047c12e81e705ba207208fc0291cde01a46b98e4102be124471c83071c8e033473880991996047c09381991a6210b40e882b11ce5047e0148e6f00d235cc720815f019a39c404c8ccb0e8a212c29986ab1cea10ac1588506813301a46b980291cde39040af80730062124471c83071c8e03347388099109614cc3558e750856288a04cc0691ae601cc0148e6f1c82057c3a28127033207245114069805239bc08f8ccb00d20fcc739406980d2026418680111cee053473a8e470d5600a4737811f199639040b1809909061b2496d8b5f1321026604c811f805219ec03480291cde047c06e8e5f07c239420a6c069029a4734034830d1c8e053472080290af608847378ccb02c6288c1f4842b08f6397c7388b33084239b42c58e6b097e0d8411e89da829b00a433d4069829a0624217814d1cee01a46d58e730aca11ec73684cf1b5634c401c806904ee08c4739418980d209dc6d58e730aca39dc0c48e39226a21343b79334831301a473b8e7504ee36ac1848e470d561ad40ac414d84b201a62fb80691cda36ac0148e7701ba18d46658e41020f15bc89c82ec81bb014c01182e2813300a4511406988f600a4511802314464c4451c402980d211cc0144069829a041c6b980690132078473982891bea390412980dc829b00a423981ac820f11d40144069820e35cc24080690359041e04c8ccb020e056c7204107813200a408384731561041e0a680290132332c01881a90e8604a40838e390c8a089c080818900520264239891e8313162c24c8acd0ab611bc0c48417037905360a68029046611cc12b42338132332c72f83eb1ce615d448f41a9829a06a20e4c42d1a6106a673b8dab0ed6026449881aa829b00a42398069805202640f08e73123e15dc1de814d159900a673b8099199600a403482331b5501a67368099199601a472881e1006a39cc0e48d7308fe18d418681a91c8d01a673686350132332c240847d1ae639c401881091c82056c2948129097e1d14735884b0842218473a40299cda18d43b2876b0fca01a4240847d1ae639c45888e6b084200a473a40698eda1f2404c8ccb1ca200d4034423385da39020d6c09912622c320d4ce771ca215b4599871f00d1026611981ad035209c4043825d08fa11cc04c8e7084e306b473b81a91b5615bc1198d731c8239cc3c2876b104a467c2398e6c835306b41198d730a0606a4739425fa32e37d20d6ce51046635cc0d68e73007e11240e8423384e2008c73b8475090239b47288e4104be465c6fa8831046509c6022808500ca01842408e5104e20a34445427180c2097457f425f8786096613b8b0c84af2c3413b8b0b1261094e0d6891f04a615dc2c5818b03923cda0c5c49918021f748ad83d7082e062a129ca23123e09063a982398b161272119c30b1c7107867288ccb0b3200d4720828503a339442cc81e11ae62ac4283888b1cee390458682210452011c03084091bea03740e88e4700ca01842a29321046608e4155920b22ae09f417d836b11aa23aa11cc6a1063908ce463820b2402)))) (q (q (q (ReplayFast.packedGroup 6 0x204440a881b0e961d5439d80e902ca069407185050a5e0e4c52e816d149905de07a88f70d2203640bb4133873a052c0c0801f09ba13845458a93035a04cc0d441ad82960e740c0801f09ba2a2c26c91f1027648c41b784130345060626c8519025e2a4c26d8a8b030206b48f8813b0fbe12cc1b78b9c835b04bc549800300e225ec0d4903314ba26cc03b929883532a1457190451d3e0f3453f414b829612cc4d9414b873a23dc8508ff7246a000c409836f03461d2c0d48a5d212a0bd48378a85029609148f8813b04aa0df4090830f046a258c8fb83650e3506a64d990a1246a3fdc409874b1d521e6c0d1800301ea23dc1648073011a0a5411d9111096e2a120d1c39d193229a40978373152506860978a9281fb326438d836f14ea03f40f189b306763de452e40fd8d2629d447b91f70f3e297419c8a1b038e03f406c4133896e04ca00cc5490031062601988e882e334946b08d171ab609ec034416b82d605c4834418782d6480a0b8c16b24062bd40b5c5ab1f39054e01a8f70814304ec050414d82761a120a2c03304e904fe024854c827701c45be400f84ba003a04ec4b50139030611180c0821b04340da405d80e2017208ac475022a0c24186801500c2435403181870b5615cc1b186710b4a1adc28b864701f9045608a80af0275045609f8061051a08dc04b8115090211fc2618bb8827f2bcc00a8061030e15cc23f83f0822b2bcc030933f0b561204148832f022a142c445413ba1aa3d8c00d909e826b35a413d8d8c821f01dc81081d3021d04ce331817081572dc4055411f8136432a08dc56f0ad63c82028c11b023e1dfc028411f823614448f8800301ea04e4188811112a21c9c46a8b69048e05aa08dc1a3000504562bd805105ae1d9c08a85bd034617aa08ac54f00a21d9c07c887900fe1e52028c0f500a204542bd854f0ece16ac2ef892c822b47c40998950820b28ec6e841038206010401c8d42820719ac6e5402d805a040c019803918fd040e0168af1194503663818905073100b6567802d21aa019402fc05f089a02be07a803e805b00b425b8023015e008c081402d805a089408280d901090416486908f0899040e9059316819f0e348e540afa176061a055c0df0ba202aa047c08f12d9028691f89b280e301c407a80030c062b7c04cc4ff030501c600180f526ba092481b80cf272e0b5c1598071136a26cc37b80a11362026404d82a30146269c05780230cf6041425b820b22da0732057c0cf23f6040a04cc003220601c405089b1136a03d49ae8247206e033c9cb8adf0132269c15785510f2a02bc08d810381ea40dc14c92e1003d02be8cb887b062a1f4455c81148133026403889b5014202bc4d6865d028a000c88189a91362082416b89b301ea4d74124810322da2a0c24b83cd262e26aa081cadf000603d49ae80a100e226d412380cf020604d408dd1fb016e046a081c00315be03d49ae8249206e0a9404c80af135a19740a29103135226c410482d71366091c11d801f09c23eb4409879b0f2a0ca46e482ef051208dc420885f02064af2057c9b1000603d481b829926ba091c0678adf029221ec09f801f25c2269c3ca88411b91028600180f526ba091c81b80cf0426468c0d8878f232e0282038c5cf015e01c47c9411b95be23b208cc08d21b20f4a038c0af0416076c0ec800301ea4d741248247206e2b7c07c91d100e204643ca81a6823319cc0468671131d03b600880f880e3000c14b804d03860994676923908fa0f1c239842309ae12045448070815f000c881809901ea4d749cb86030566465c07680f30046050406f800304ba02bc925927308020cec01c886905d503b607a935d000602040119197013205048818247019e4e5c30182d715be02bc93980ed05b5041619384b70cf503b603981410c02124c090867b062e0c5425b881f022a0f7a057c07305ae2a3c53a846d2061028604383148133000c07a93972206026405080af0f1e0b6a057c0f500064e5c8818a5301320e7c4d290370532180c56f80af0e06071c1c085ef0306294433184d914ae12bc27a8ff70d162962057c0af003e03d400193972206294c4d28201206e0a649ae824715be297c27080ed02421d5c52882a30f2903b607a8003015e440c9ae8249048e033c07681d9020a07a418b410581ea000c9cb8a5f015e007c81b829926ba09241238adf051204149708a50820b08dc15182a505e221042ad885f06ae040e2338a6681db02847c940afa412028607a8003272e440c5298099073e269416b8a5d0dfe033c56f8073004602bc52d884f10221d540508121092604ec08d8663153e297c076801f041622c40f940ed89c2054a050c0f500064e5c16b8a5d015e296c4d284b300464d748cb910314a602641cf90370532180c18a82ef0142082c960801f24ee0d3452840a185de03d40019397134a0b5c52e910314a61bfc0578a5b109e203c3d48081004602641cf90370532033c08a80a111920f7c151866314a22a7c94e8a5e815f03d4001939700464d748cb9037019e2b7c10987af064e21ec08a810d0629026607a8003272e0b5c52e860301da03d4001939705ae29748818a530dfe269481b82990c0602643818201038e0dbc1c083a314a21ed43d4905709ea296204cc0f500064e5c52f89a52206294c1008099015e214a076c02324e5) (ReplayFast.packedGroup 6 0x10ac217856f016a346468b8d150c6a12fc8cf8843109a1f943b7845b000208c205ac56f085610bc05a817b02e2357a0bdc42f026502ae0058023032d00de23984810856108421780371a9a352c68f8d490b0e344201bc473090210ac21080370156065c00540ab9baa02ac6c2856f03561dac412817b233e3bfa0bdc5871de502ae6c88f031e0a2cbc780403782a2037c01b86591c4d00de6b38dd91bae00dc0cd8109015502262158421085e06842408f25039a073c2b7822f0eda0224792856f045e1db4399817b13a228240cd8c90811333dc0448c8e839f10ac2108d0b1b22118c67c41cd89020684215842119423224654874108e632920d0c481085e10ac6428473034107260d18d8c838f04440ca859d141506a638181a883870c6c74441bd807e069c4aa41b587d23a7a0b3c167007d06c6677815b1b0106b62f387050d4618a20d4c90d0cf2413c06c8fe882af36740ab41a58a7e006a0d1cde31e3e3c2c2c38f18834331ec6408c870b0e31f20c0c421202a16fc48d40e781ce12cc4e54177805e3a3c70a8f1d1dfa1cc4787416b87b6006a0b2cc7f033e33fa099c5871a9d045e347868d119a455a082cd831b1a0fac648401781ee005c05ec5a90cf5005e7c781dd03b6440c00a870f268202f429685cd017215242a885df07ba005c510803f04ca052a05ed1cf23de14b438792d31f1e02e40ec81db03ba15242de85b90bc20f7433180bd08561de449083d704ca176a05ec70f1f1a07748e791ef017215242de85b907ba1de43318aca81731c3c31d4045956a1762010c31b0172209a00dc01b208e02dc2fe9068803704cc02291af111601149088067008a03d4315870519da250c08b80430c4e105408a8ab70b9a04cc12e80bd02d6059400f8021251606640cd886510ea02441c58347003646ec12887650ef6041414d928f12f905ae1638132808b011405b4105a0a607542da829e816f02f408b91f11115011605b8043022e33b4082806321aa01142a08f631b920aba0b2c04313a5041605b8291026502de676888b232e011c07a80e2808b045c67680132422011402391971415011608b8ced002604cc0228ab7217a02da022d0d5008a018c90582d4816f46ec159888b017a045c4a184ab016e023c139826905d21d9443281050ef61ca42f892b5204e29bc3ed87af101e444c5a4414f8be21bf43f940bd8266045c67680130086250c05e934104ba48441ce8043156e006c8dd810304561dac3d2834106321c3c0a1c6770cbe2dda05ec11515d1010e0a1811719da3d8c02180bd111603d400983ad11923f348f8414399da045c0b583a68037222c6768943008e045c255808501ea006c8dc83070a86050c2e68871029702748f8904d25a60dec1d78b5d003e261c92b81d506a9050e313809d0f2236ea08bc88b028603d498b80b319da03cc078806100fe02049088baf0056045c0a3c07122060c0c10d813b00ba278a0a1cced0ec2050c8cb92110ea6440c0a5814719da050c8818761232e1d4c90881510297485c445813b00ba290c8f28865056a381c1f18e08828733b4030825d01be052c0a881428297052c0a3c1df028d052e676806104ba037c0a14147886e150405184ee828746ec25388650882274a099c06119d904161748a6c81fb1c3c96140059bce001401f40e98c2202c2071d35d0b75035639286f4813b0274549904d01a90276071801f01aa027454289b309da2a3c25786f91266138440788110f5220d407483750d12446c488865b214a3dac31b864f16563dba074c70f255229a2071d2d301ab035453a84ed151e26cc071836f01d2052c097833f06762a4c50d8a5d06e619945349387104641bc144915681d3038c06a8a7509b203a4545812f15260dcc35686af14d2178c81f84291e4103a606a84ed151e136c0d040e3813a2a144d984ed151e12bc05885f881ab13b4547809d150a26cc25780b1003e03542708a9310d632642fc40d594ea027454289b3095e02c47f380fd029502764d980d5151e12cc04e80b125a629d438080e3143603a44bd807721d60b0c52e9033149903a604e80d5151e4b4c53a84b301620d2c2fc836d212a068a071ca8f01620cfc49b40d5813a13ec25a820e813b007c0fb81f11526035453a871b01c6297419d8105151e03a404e410589c2052a074c0b121161ef43d983a509be2ecc26280a7029617341ff92d7151d038e0f88a93003e02c406a8a7521161ef43d9814f096e08fc071409d813a2a2a071cf5b08a22a2a06ac6630e1e2392058c0b1151e220405bc9b314ba02c454780b703de2a1205bc0b1151e0ebc53a833b096212ec75440b181aa007c9698a7502662ea406a801f00064b4c07a8665217e47c407180b701620c0a071c0d5003e000c96980f50cca42fc8f8812f152604dc4738a690d12293453a80e9041213cc54581792232203c3d484e5056e415a06ac0e312f6440c47b80f50006038c4bd807114ea04cc4d9805d042a2a4c33291bd0e0229340fe818f096624cc40787a90ff2050c7b38333020a2a140f581470c3e29fc22783ff11d6131454580d5148a210446d414385de0bd488d8a6881c726cc25980e309c2137454981771515038e071836f01d24d0453a40e9873e04ca071c0df0006038c0a0814314ba2a1481984b7064a47c2071c1fd000603d403b851b1026)) (q (ReplayFast.packedGroup 6 0x1260ee800301ea01c412482d1042e16fc3d7841d003500ee74b806725a604bc01981311dbe006401f80f5009247c401d805103820b443bf8316807700fc00c803302623b7c9698049025e484c1bf803a809301c482492f1016d00ee0198019007e000c8f8824720ea05aa019c019007e000c1448dcb00d63b7c2b580491c46016c74b828b19de027c3b4882d0b56027458a803b23e20ebc92b80331db6138402b4033807e016c00185ab007647c40248e2300320a246e58e97051633bc04f876d0e6600cc03a818f1f9a452c0dd8d4280eb136401f80030b56027401d805b003247c41d792570512372c0358edf0ad63a5c1458cef013e1da441680491c462c543b2877b003e07f484388110eaa007c9268cef0362056c0b189af1db23f1c04b8d428077006401f80030512372c0358edf0ad63a5c1458cef013e1da441680491c462c54350876d0e661d947a1877b0066309406f84cd0176160400f8075084e3b5464e8729164a3f040648eb3068e05d41a4838b075e26c40b0803a80eb3b6c3548ee080d70124711805b007e000c00c82891b963a5c1458cef013e1d947a1858d0b56088c0358edb00ea2d5476a843522d612f404a80bb06c64c7c5444095813a47c45ae83af09b6495a03ac0f50bc21622035c0491c4600fc00180190512372c74b828b19de027c3b68733084a10c476a8d43012a2522024c05b007e000c2d5806b0ae6453c27f804880d7016c475843300b600fc47584370136006400182891b963b541458cef1dbe237c74b806b014601d40b1847f1db1028e01f800300323a5c14581b100eb440c09d406b89b2016c01f800300323a5c2d5809d051647c40dc83af0362495c4d180eb12a5016e01f800300320a246e58e97051633bc04f858d0b56088c07a8071048a01d4769805b07d23b6477080d3014601ac6c081b110a2125476b40a3800603d421b80a30231034e2b985bf08b9027e1768ee080b700fc07a82d101a607ac0ee8e230032000c1458cef00ea3b4c02d83b5208e01c415982891b9600cc74b85ab0eca1dac3bd88250e520fa4770809f036204e44a881010226087476b8d430372128c759931b1db5027e04e80a112a626ac1d7814f136101d601f80f500ea07741688019000609141238071051633bc74b809f036201ac6a18fd501ca41d497c8268813f00fc07a81dd05a20a64038801900060a2c67782890b5602844a983af041a03944d8801f1a8601ac82689b525c237244d34075803200fc001828b19de3a5c2d5807504723b640b1809f007e41d499e80a080eb00fc07a807505a20064001824705163a5c2d5822303e6027c83a896306b604e41d48170813f4bc400c4075803200fc001824701b63f5200cc03f000603d400c807501c20b3c16981dd03d6035c04f90c705660ee400a8dcb1c0e097401f8e97051e37b476982e70eee1dc43c9876504e6360409c81c7119e3a0c4a08ed681c300fc00180190b56027403a83b923e20ebc92b828f1d2e0e746e5825d1dc215bc116876b25a641343d2801f16ba421c40987cf01c212cc1a240e180e616641fe40199c0e00fc00180f502623b7c74b8295052208dc11a80e11c460b3c15a815105ae268c00d91031442290c54f805d0bd60c0c710801882a300fc70380e11c460ad407a82cf000604c476f8291046e09744b58151013a47c41d7904d25a6495c5ae85eb003e081c27090850b7a07544078ed50fb61df438a885a82a3000c07a909281c300fc00181311dbe0a4414a80f502a2424c1ec40758b560a342bb818502f603842a084cd1dbe17ac27f80750091061674b8e07007e03d471182cf056a268c0d8830d1d664d0457240e39d2e0cbc0d889a281c304c41468cef0512173401f817b1a86038c75980e1061a36020bdc28d051216ac026809b02f60aa4156818525a6485499e418599de3a5c01f80f523e204ec0b183d31db105ee74b803f01ea4d742fd832f25a605c60d880a08263173401f8edd0c4e03a2071c43711d63f3c05180f506de431c1698c4101ae44c417d884081c3048401f80e5014e01cc07c8e970362254a05ac2d7015701c45c240a5a4e63902044c03f1f6e140c02a822101120b5c03f809d02620384239848108fa02ac1d7922f2642413410886d7060e06144c58a89085e0292055c0e1095608842be80890262007c16b809d033a03d49ae807307860cf425d84b7172e47d440987cf07ee0f2c98b83b3079a1b3a044c0e101ea15f40ce8fb70a060154071848108fa022483491f0811312ac07a83af04ce4134969809d16ba007c208925709c206fc78c80e9029500764e1801d0cc20fea02bd2d3003d01268728ac6806f1084044848108e600dc05580b502e200e40bd80491b1a15bc117876b104a472431a8d86809302240b8817b090211cc01b8421015602d404983b7009210ac0d5876d0e8a1ccc02b8f090da6037c067405783561dac41287650072086431a858702121c5c02b808501be054432c91c91c6905ee2408473006e108405580b50856364478e87411e1d05c601b848108e6108405580b5090235a42158de108e61d046ee40b5885610bc05a8d271a1a34946948d230ac2467c31a85c8816b10ac21780b51ac2364469d8d5d1ac612fc08485650f0a2e243b285271e861f94014916b166234b474781510b7e0d5c7b182ae816b) (ReplayFast.packedGroup 6 0x133420086130246066454f84711e4202d478690fd00410016014802b09560b5c04e802f172e1bf40a682030a42204c3e780f900e6133400783c30112001c1fe803701d2166c309924b000a01a42398f0c805f00a401591e3042640ec036802901f2468c2aa80cb207600ac23c82d7013a06dc0408073099a003c05b83c30112001c01b9273062a04740a3402b8052133433d4029a20605340158029005e098c0d380398786001a017c02f000616a4014802b005e004496880390b1a0b5c88180f5000611e433883d3011a0fe442a80b508d61aac49f838b0a7900e688180f500524c5c015802f11c205343a98011036601741dd89e2805300ac001802f11c2440c0a682d7014e162c459821304162e5c259803923a600a43a9804b1d5238340d3805d0616070c529404b85ae027437e801f08f203d4001867107a602341fc8695055640bc5244039a20600ac001814d01ea4bc48bd824b21764c14337804b0072069a025c1390a1d00e601790bb093245ec33780fb0b32440c0a682d70056162c4598213172e12cc1e5809d0dfa07d429088130f9e0fd41e1820b01ea266418b84cb091500be01580f5000600bc14a92f101a21de4214802b005e000c14a92f101a203d49828b9322f6092c881814d05ae02749599273052e04ac0ad804d032a184a017c02b2206053416b809d008646d421792b3000e184c0ad92728057440c16b893f01e2008c001807f01ea0b5c017802b085e484c2148b37016d00ae017910308f202cc136800300fe02040158087029a03cc078802305ae027493988a502920174086831522ae2a845c989e2805f440c00184790132440c01184790ba500a61dc8292804f01745294021a33e1fac92c4007804200640198481000e120c017802700523af469e86a9085e3b02014c04b0d5a10bc6a94027805e120c00380a7004e00a4356847b167900a6014847b00a1009e01c808908f6014c6748e911d76380475c8163004d014e23d8089005e120c00380390d5a383c7888eab19fe3c240b1806706163a2a017c483000e00e47618f1d009610bc23d8d590842067c77e8093005e0224682830b02ed00be22b8de6800f120c003842f08f610840178ec31e3a35647878efd033e12fc2738803101607b439a800122fd00be003842108f610bc0178ebb1e2235447838ef5033e12fc273880310123d0c42585350a621942017c67b000e014c210847b085e00e406e805700c6338c6fe8eab1d4e34d47528059005e024c38e8e7f0616016a031c075007d015e210854f19d20fa475a807b0729001e01c8007005233a47488ebb1c02058c23d8eb900a2009e033830b1d01001e33d80071e3a3ac478b86c901ba34140b18011026e35640cf8990800f00e40318e0d1d523c542b3800701ba11ec02b8f070ca2210c07f894106163a22003c5671d523c4c0038e890616377c0ac80270ed214ec8ac40638d9219ec2a7805308f6026c987806301cd026e2768522812b00fc308853680970c7c025405b99c636f47588ea703123aaa02bcf171d523c447838cfd1bbe1ab40c9405199d237147488ec31d7218d40834039807211ec241854f00a600fc9a0890d209e19ec406858d01ba016c02b90bb04d603b406e866d00a22bf418f8011167900e623d848300720254144867a812b128405f8faa80eb0e7c299884d0f4e1ec41a2837902c6059201cc4831d763c5c7548f110d5a14cc42687b1007235440cf8379007d00e65ca832f030e00fc99080aa8043006401980210072120478b848308f63c44783863500ea10bc78a8861109a1dbc1868f171e2a159c1168dde80eb00e478b8f070c6a3544186892b1bbd00e6255822300a619ec02b847b090602fc0318a82804300640198021061a00fc1488002805b051401f402189020c34184801101ba00847068ea919fa3c5c7448ddf16ca0c6c3b9810b08f63c1a010c48101ba008401c847b072a00b403a80951b7a365c6db8ddd02c6019a04ac56f02fa08ba03acce319723364651835d19f500e603a8ce3197233646798ca318fe0c6c01c8f55136e460203acb6515da01d41f48e0880eb15bc117876b0f4a06d40b183e9165a3a12035c1b519c5008624080dd1d62341470a8e8f02c60084085847b1e1d019e18d89410f420d0a031c5a5121a016e0a483d480af16342ba8190807704d46bd403384ba0332012c39d0b290036048800d23b5001e31b80070c95006601f80f50006006401981311dbe00ec143906900b600fc07a803320d202c4001801900760a1c67781311dbe009401f80f5006641a400180191d2e015c22191f080af00fc001801900760a1c74b934100ae254a012c0e505c2350c01280e280b703e4214855304c1015e18681b0807700ec019803f00060a5c00c801b009304e4031822301ea165c85d91ff146e044448e807121a900ee01f8033003203d401d90690142251c76c8649003500ee01981311dbe00ec01f80031cce0ea47c686bd0a220e7476e8e971b9636043c2876b0f4a0a5c12e834122060c640098b76807700cc76e81311dbe3a5c6e58d810f0a1dac3d287650fca006401f8003052e018c01d801f04ba03d4024839d20fe08441a0831912b2004c6a1819b1db60d3c5bb40499b0200fc01d801f006604c476f80190092053400d8947024642ec76c848f077a3b5c22c86351dc1))) (q (q (ReplayFast.packedGroup 6 0x20943b687c90aca00b4007812d1d4e3c3401d800523ce012400c815f006e3c1a01dc42f122e0062000cd7b1b22362c6c68d871ad200ec2b0919f108621343f2876f0462461c0008acf0032496421184bf1b09017e0168f0f1e3a4a540cd807d0009002e005807b00be04fa065c393018a0e0a064c0810875005600a81a88097012c06740c1809606f205cc015017102ee00a8116816f012c0a540b580960452059c04b24ad02ae0258b488147005406c408f8096023a04fc04b023d026e025866c8133012c0bf4097802a18ea046c0150119024e0258b4c8117012c0d74089802a1752043c04b0b81021600a81828103012c04b407f80960cba03ec04b074d01ee02584a880eb012c594407380962d72009c04b002501c602588bc80df012c134406d809624a2034c0151241019e02585fa80cb005422e4063809647c2030c0151199017600a869480b7012c9134059802a0e6a02bc04b12f901460258978809b012c4a94047809625c2020c04b12dd00d600a855a8063012c4b5402f809625d200ac04b002900b6025808b051a011c04280650112006a012c8711435008e0638a6c803b00bc4384005800a31fc0118025004616644384005803a0014690857f003a00146908571005900961278d54804734d401284cd0045009600e8d5507da00c46a84023804a008c01a8955007d009600e80051a4215c41e181030082097401a802480833564011801d000a34842b883c3020600d40308c7f1a6a0f9413c82ed1a8a1db47f6872d1a56016403e80df004a059a018cd35000a34840208d54804701346a8801d006201346a8801d00a20014690801d0046114c9c9404d809a015c02e8c7f003a001469085711a6a3564176876b104a0bcc02d405d8c0e00fa02bc04d003a35140db83e5011631fa026c2b300ae351412e801d000a34842b883c30206013202bc4b715c5013611787650ee20b9c6958d45003a0f0c1f2907700350016002804d00ad0016026801d07860012026c04d00a70a24066404d9ab20074029804d239a31fc1f282411a8901360298e21003a00d469a804d1a2634ac5878d3307861d4417c848880a734ac02991cd18fd014e00e80351a6a01346898b0f1a6615dc1f780531aa2353c1f28d450b16062a029cd35009a344c00e856d05b1013600e8d590ada014c3e388250099014e8e6801d1ab215b40a98c7e809b44d40264035806a007402982cd04ba0a349c98d2080a7355400e803500a635441e18d3500823484002d1970036019401f80050a89010600e8d590ada0104880876d0ed61f24412805b08ea3d84689405b9ab2467c6a7403580a6354463f8d3502b6344c00e8d59006a007423a8d4f0ada16ca02bc01d078649d2029c0531a4245cc00e40539a6a058c63f801d00c20a34028c3ed1aa901361858d3280630fbc63f401d80a235440038d13009a00c46ab80071a263564019801d1a4206ac3b5882509c6353c6a185330d5211dc6a94031800e344c6ac8033003a34840d5876d0e8a462400481270ed620943b28f430ade350c01885cd1a6a1654299864f03f61bec1bb853b0842072c2038d46803b00fc00e802b1a86022402880071aa2344c63f815d002e028200ecd43011203e46ac80511aa234d40038d1318fe05741108d570ace0b646a7847707e617a46a984391aaa162c00e84450d5224343c081a905120b4c182895a80a3001c6898d431ab20144690808918fe00c469a847d08e6056c6a98d4f0a5218d408484bf0252351c3a28421109621846ab40519ab2001c68980331a8611f423981331aa501360af8d348097001401f403182422b3c018808918fd00ae025802b009a01842d5801b011200da026c04b00560b5c19089430112033a025c0cd0b5600ac676842b005603342d5804d2472012c676842f070e108450387e3172201440ad8cf50e8211cc51340518096066c026923919da049c2398745144e212c31a874123923be2026c16f19e60f9c680404ba36a001c082404983360afc0d5402f8b560332015c02b25e200bc06685ab052900be015806100ca0b5c6f692f1093d00ae2fe802b005e018413385ab00924abc2cb849d2176465c16b806521aa17942ef8461049a45ec57380db20ea26fc1bf898d0abd00de030825d00e600da024c02f00c216ac16b8065093d00be06685ab052a0334024857b217601bc2cb85ab0bfa0b5c00a804b10da08d42ef8461146e093417f917b005e41d2025c049019a00ac85d849b077a165c2d5846110da0c1c323404984d60332015c0f70056019416b804d00960124591842121aa4d92025c04b009b00ac2bd819d0a1500ae19091cf052a245497882d7002a06042ef802a80970c841484049809201bc16b90d504d501262cb85e50bbe26e2017c0c111f100ae2cb89c5257e42ea014c4bb0cf5009e6c58f1d1bc23c24007c56f00d100160389103004e00a407c80f5099a0b5c00280b7001e00bc0df802b1442144c25b921322d900be16b84ff2426215c8ff402785ae02740178b970dfa00a407c8073029a080c01584ab099a001405b852110261d2c3b08121092605a40a080490b26009a007c2d7013a00bc5cb86fd005203e4039814d040600ac25584cd000a02dc1e58d6b0b36183c0748521101e1f6c8f18761087610dc1ff8a21087e0ecc2d1847f003e053410182d7013a) (ReplayFast.packedGroup 6 0x23402c805d066e01bc234807d003a07fc17486f7028229845388179004612ec0414023810e47d46b5880f07960e2402a8022803319ec0148087001e029401580490032003c043803f003a4aca00cc02b000600b4032803d0032017a015c087006a00fa006c0390019005e25580610055002600480cc801b005c006405f834a003202dc16d0019001e0038ada80ab28a4006404f957e0032025c6cb00190126242800c806f0acc01b404595c6003201dd0c7001900e62fa800c806b0acc02d4033a02a0032018c2d300190096168800c802b377c003c0cd002a0004003401d80ee0202003c0070ab9005e0ab866501122d5a00ac0330029001e00b84492726001a00bc0050452012c00b4019862e003c4ec8436802f112400ad393003100468898817008500360088a43001a0dec00893411485004600b8015073a021c01b80310022268a00bc015010e0e74018801f005e4184527401589da292a006c9a3001a4134527400da5a6007c52083af010e292c1ba88d711a600340184011896603bc1cb80a7043d002e10382030099000601a801100aa000400b803900160054486803f003a0c4c9a0920d010200dc06a88d505f60aaa00ec03f0002005400e82990072002c0d38087009a26d404082e925a60dec027801f25c2269a00ec01d08ee009405f800e804b005c00e80550aea2a7400084770072002c0128d91007600fc043805b00e60ebc82692d300a200c402b804d003e12cc70b403b810e322c6498c95192e016c35483af209a1f52012c0870022005c00e80550aea2a74000803b08ee002c012803f00b60ebc82692d3268202cc02f801f060e01d42708cdb1a0e32144dd8cba804b056c012804c8077007401c80010016015400b85751d52338c6bd815d009a2a74012c073007d007601c8001090e10ac20f800b002e15d4827890d0b960b3c05c801c800312ec01a80871f6e11f400084ab002e00e42ba800b0b32003c0df803f01ea19cc33880850b4a0f4c55f802500ba02cc03c92d3151a0d7a01ac01700160a3c0664017802e192400b90bb0072002c480870f007e069c04040178aea014c2c68039002e19cc0008315007e03d41e983cf009200d42e288ac802f15d4022825d00a600e4005803b007e12e40d3808115da0e7400b811b0b2900ee0358ea88057021c0368b4f077e043c01d8a72800700ac01f8003011612ec03f407780ee01ba03fc48100fe11fc047402b88fe00ac24080c8805702d4015408f801e10ea006c1750dee138400640759a16066c6434071879e0222027c9b1075e26a2006c00d02461a62021c2e10be61e1c41f82c1011e1872006d01110221d54103800d024a26ba012c02502e601d2012c2d3006d000601f8011009e10b421783c3000e00cc23980010392010c012404f809e10bc016801100e1023e2cc823b00110196016806480e3023c95980f5000649cc14b807f0c26056c040804d25a60b8404f807112a2268a00ec01d0181023e00e80b0810f007404e4083803a02aa040c01d014101f600e808e80f7007404d4079803a026203ac01d012501ce00e830480c7007403a405f803a01ca022c01d127500de00e8062805702042a385730056011400186730ce216941ee80f5006d00ae186805f00550116240891f003a15cc0078acd008a1264383406980ae01041b9804680cb002c0254025852e0a0c012400d89c2404440888350eaa203c3d4881b0df20e3c359911b02ea4d2c34492e101521ac431b813d019600341c4402f805e06b4050803e801b030c006402f807e06b4001806500be02ac07a80b100c605b4174808f070207bc537802f0962477c53640658a320186066800f09fe021202fc05f0e0602ec3b1405fa306017c25d800e80bf1c0c353805f0a2a19342b98096802b13fc00a402b80560d8a02fc02b06450126015885480871664041403d805a01f201dc07702a900de0158064805f2b8c514402794de0ba4017402183fa07e40284017875e003e01f80210056009c47e85bf06c6005c90985730b5a018c049853f0516003c0d380a0804f00ac01085112426009c01f800301ea002497890bb007619ec07e83bd00c6036c01b8509052d00ee001803b052e02d433d403b80561dfc3b3830b0256002201bc779084a0002013c027004200ac01f801b078610bc2bc842b000e453c0c692d3010d009e013842f0085009e01f8003001200ac01f8003004214449098027048a006c49783c3084215e421581e503ba170c003919d00d23e3c0df8a891592012c3f14027805617340319341002e12ac05b4021819a02ec05780a2801f001c1e1826280130a440168294800b002c00c82cd04ba4e4c00282cd051609740058019005a379c6b48d970ada3d843e187c70ee220940048dcf1eaa0b9c18c8b6f092a467c6ee4009801600647b087c30fca2c2c55a80791bb90016005801922e6002c00c8009005a379c0028dde801300b400588ba800b12ac0168aa51f4600240af8004801300b48b98d68800b15b40168aa51ee21f0c7a183c3168a00248b9862f0a7600b45698ded087a10146ea840d00c20332000c02d0002003c6f08de71bba378c2b0919f0212212c422884700421d1438c882d097e24946ea80050852379435484490129003e0168001001e09dc0d1400f889215940168001004e017c01e82310ed6)) (q (ReplayFast.packedGroup 4 0x13425980508007021c000805100161a242708175009a1bf44998f471fae203c40887a90eaa0d4485289af012204940564001801a0004969801f004241349a083b106f60c340668003136a297c5358391028205d400b808715221bf425591130022203c1c480c7150200ec32480548007003400080cd1f1e077438780050cf619e448680530a3e000c0184005801a12ac00080cd2682000c0028053007e03d40274005801a3e3c0ee934106f64b4c004920b0c920012001c0870dee004400189b0800b003c01280671f9e22b400d4003810e1bdc1708043018a0712000c001001a1c3c4808a83002900060068f8f03ba000c0668005001a021c00183150e1e0a5c14780010c92001c07a82e100e20092002c013000a00343878a3502850036066800d010e00fc04080191d5212c4259808303de009a00cc03f01ea00dc02d807d003202042d2800d017a01bc19d801d0aae07bc043804514de12c48ef8a6d00663f94025401d810e00fc07a803700b601bc017807d01020cec53b86f7003a05040068083092612cc0908015002f00b40d3400d8046006425585a50b5219c400b8081006e03d4006808d00b201f40a084bb00f60204041890b008e01a490d40178976005a011c0190956166404385a50b5219c4339803f010200dc07a8063001a) (ReplayFast.packedGroup 1 0x9da00349a0836f25a6007c387800100a24aa4826804100ae1a240028fd70cb6159c00140058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29238 : (runProg 6 (evenMask 217) (s29238,get4 s29238 0) p29238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h40 h76 h86 h88 h90 h92 h100 h102 h104 h106 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u124 (R u106 (R u90 Z3007 90) 106) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29238 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z5179,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),(R Z6470 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z7346 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z179,Z4048,Z179,Z179⟩,⟨Z988,(R (R Z5396 u22 22) u86 86),Z988,Z988⟩,⟨(R u106 Z2177 106),Z6725,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3124,(R (R Z7581 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z406,Z4324,Z406,Z406⟩,⟨Z1274,(R (R Z6003 u40 40) u104 104),Z1274,Z1274⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6866 u40 40) u104 104),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3274 63),(R Z7807 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4810,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1533 90),Z6212,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2597 49),(R (R Z7130 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5211,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1956 102),Z6538,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2886,Z7442,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4128 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1049,Z5495,Z1049,Z1049⟩,⟨Z2236,Z6756,Z2236,Z2236⟩,⟨Z3177,(R Z7654 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z459,Z4524,Z459,Z459⟩,⟨Z1350,Z6070,Z1350,Z1350⟩,⟨(R Z2479 u40 40),(R (R Z6910 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3325,(R (R (R Z7832 u40 40) u104 104) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z692,(R Z4936 u76 76),Z692,Z692⟩,⟨Z1627,(R Z6294 u88 88),Z1627,Z1627⟩,⟨(R u124 Z2678 124),(R (R Z7195 u40 40) u104 104),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,(R (R Z5315 u22 22) u86 86),Z940,Z940⟩,⟨(R Z2001 u40 40),(R (R Z6602 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7505 u40 40) u88 88) u92 92) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4196,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1154,Z5854,Z1154,Z1154⟩,⟨Z2316,Z6780,Z2316,Z2316⟩,⟨Z3223,(R (R Z7716 u40 40) u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z518 15),Z4706,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1416 u26 26) u60 60),Z6120,(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨(R u113 Z2526 113),Z6990,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3412⟩,⟨⟨Z720,(R Z4985 u76 76),Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6354 u88 88) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7235 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z972,(R (R Z5352 u22 22) u86 86),Z972,Z972⟩,⟨(R u106 Z2113 106),(R (R Z6643 u40 40) u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7534 u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z354,(R (R Z4269 u22 22) u86 86),Z354,Z354⟩,⟨Z1192,(R Z5974 u88 88),Z1192,Z1192⟩,⟨Z2364,(R Z6820 u92 92),Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R (R (R Z7753 u40 40) u104 104) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z582,(R (R Z4768 u22 22) u86 86),Z582,Z582⟩,⟨Z1490,Z6174,Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R Z7033 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3465⟩,⟨⟨(R u79 Z746 79),(R (R Z5057 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1820 36),(R Z6402 u92 92),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u102 Z2787 102),(R (R Z7274 u40 40) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3747,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z5191,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R Z6488 u92 92),Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R (R Z7363 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4078 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1000,(R (R Z5408 u22 22) u86 86),Z1000,Z1000⟩,⟨(R (R u106 Z2186 106) u122 122),Z6731,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u63 Z3128 63),(R (R Z7613 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4356,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1320 90),Z6024,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6876,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3294 127),(R (R Z7819 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4915 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1545 90),Z6220,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2622 113),(R (R Z7153 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5239,Z864,Z864⟩,⟨(R u102 Z1960 102),(R (R Z6543 u40 40) u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7469 u40 40) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z249,Z4170,Z249,Z249⟩,⟨(R Z1070 u86 86),Z5607,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2241,Z6760,Z2241,Z2241⟩,⟨Z3194,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4544,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1367,(R (R Z6076 u40 40) u104 104),Z1367,Z1367⟩,⟨Z2503,(R Z6916 u122 122),Z2503,Z2503⟩,Z3341⟩,⟨⟨Z702,(R (R (R Z4941 u22 22) u76 76) u86 86),Z702,Z702⟩,⟨(R (R Z1653 u88 88) u92 92),Z6310,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u124 Z2688 124),(R Z7206 u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z950,(R (R Z5322 u22 22) u86 86),Z950,Z950⟩,⟨(R Z2025 u104 104),(R Z6628 u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2986 u42 42) u60 60),(R Z7518 u88 88),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z320 15),Z4224,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1171,Z5863,Z1171,Z1171⟩,⟨Z2327,(R Z6798 u88 88),Z2327,Z2327⟩,⟨(R Z3228 u122 122),Z7725,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4718,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,Z6132,Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z7010,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3432⟩,⟨⟨(R u15 Z726 15),(R Z5009 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6370 u88 88),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2745 113),Z7246,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3976 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z976,(R (R Z5360 u22 22) u86 86),Z976,Z976⟩,⟨Z2121,(R (R Z6648 u40 40) u104 104),Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R (R Z7538 u88 88) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4282 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1202,Z5980,Z1202,Z1202⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6832 u40 40) u104 104),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3257 127),(R (R Z7777 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z589,Z4781,Z589,Z589⟩,⟨Z1496,(R Z6188 u92 92),Z1496,Z1496⟩,⟨(R u49 Z2547 49),(R (R Z7046 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3491⟩,⟨⟨(R u79 Z750 79),(R (R Z5075 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1827 36),Z6416,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u102 Z2796 102),Z7285,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),(R (R Z5197 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1905 102),Z6500,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2872,(R (R Z7380 u40 40) u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z200 1),(R Z4100 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5414 u22 22) u86 86),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2191,(R (R Z6741 u40 40) u104 104),Z2191,Z2191⟩,⟨(R u127 Z3153 127),(R (R (R Z7636 u40 40) u92 92) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4440,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z6034,(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6893,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),(R (R Z7823 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z676,(R Z4920 u76 76),Z676,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6232 u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R (R (R Z7157 u40 40) u104 104) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z888 u26 26),Z5265,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1970 102),Z6564,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2914 49),(R (R (R Z7473 u40 40) u104 104) u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z275,Z4178,Z275,Z275⟩,⟨Z1075,Z5647,Z1075,Z1075⟩,⟨(R u36 Z2251 36),(R Z6765 u88 88),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3200,(R (R (R (R Z7672 u40 40) u92 92) u104 104) u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u106 Z492 106),Z4648,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1389 u92 92),(R Z6098 u122 122),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2510 49),(R (R (R Z6952 u40 40) u88 88) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3376⟩,⟨⟨Z708,(R (R (R Z4948 u22 22) u76 76) u86 86),Z708,Z708⟩,⟨Z1659,(R (R Z6323 u40 40) u104 104),Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R Z7211 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,(R (R Z5340 u22 22) u86 86),Z961,Z961⟩,⟨Z2083,(R (R Z6632 u40 40) u104 104),Z2083,Z2083⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R (R Z7524 u40 40) u88 88) u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z335 79),Z4252,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),Z5958,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2343,(R Z6802 u88 88),Z2343,Z2343⟩,⟨(R u63 Z3237 63),Z7730,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4734 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1470,(R (R Z6142 u40 40) u104 104),Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R (R Z7017 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3439⟩,⟨⟨(R u15 Z732 15),(R Z5043 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1773 36),(R (R (R Z6376 u40 40) u88 88) u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2764,Z7260,Z2764,Z2764⟩,Z3656⟩⟩,⟨⟨⟨Z139,(R (R Z3988 u22 22) u86 86),Z139,Z139⟩,⟨Z980,(R (R Z5368 u22 22) u86 86),Z980,Z980⟩,⟨(R u106 Z2163 106),Z6668,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u124 Z3105 124),(R (R (R Z7548 u40 40) u88 88) u104 104),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z380,(R (R Z4298 u22 22) u86 86),Z380,Z380⟩,⟨(R Z1259 u26 26),Z5988,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u106 Z2380 106),Z6843,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3261 127),(R (R (R Z7781 u40 40) u104 104) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4788 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1503,Z6198,Z1503,Z1503⟩,⟨(R u49 Z2551 49),(R (R Z7083 u88 88) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3498⟩,⟨⟨(R u79 Z755 79),(R (R Z5082 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1834 36),Z6430,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2814 63),(R (R Z7308 u88 88) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5204 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,Z6522,Z1912,Z1912⟩,⟨(R Z2882 u40 40),(R Z7401 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4112 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1023,Z5453,Z1023,Z1023⟩,⟨Z2217,Z6748,Z2217,Z2217⟩,⟨(R u127 Z3164 127),(R Z7647 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4458,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z6054 u92 92),Z1341,Z1341⟩,⟨Z2454,Z6898,Z2454,Z2454⟩,⟨Z3320,(R (R Z7827 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z688,(R Z4929 u76 76),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6260,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z7183,Z2647,Z2647⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u86 86),Z5302,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6575 u40 40) u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2929 49),(R (R (R Z7494 u40 40) u88 88) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4189 u22 22) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1136,Z5824,Z1136,Z1136⟩,⟨(R u124 Z2274 124),(R (R Z6772 u40 40) u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3213,(R (R Z7712 u40 40) u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4694,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1399,Z6108,Z1399,Z1399⟩,⟨(R u49 Z2515 49),(R Z6978 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3394⟩,⟨⟨Z715,(R Z4955 u76 76),Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6342,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R Z7228 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z967,(R (R Z5347 u22 22) u86 86),Z967,Z967⟩,⟨(R Z2107 u42 42),(R (R Z6638 u40 40) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3035 63),(R Z7528 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4256 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1188,Z5967,Z1188,Z1188⟩,⟨Z2348,(R (R Z6811 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u127 Z3249 127),(R (R Z7749 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z577,(R Z4748 u76 76),Z577,Z577⟩,⟨Z1480,Z6164,Z1480,Z1480⟩,⟨(R u113 Z2538 113),(R (R (R Z7021 u40 40) u104 104) u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3458⟩,⟨⟨(R u79 Z742 79),(R Z5048 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R Z6390 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7268,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4020,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z984,(R (R Z5391 u22 22) u86 86),Z984,Z984⟩,⟨(R u106 Z2169 106),(R Z6712 u122 122),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u124 (R (R Z3120 u92 92) u122 122) 124),(R Z7562 u88 88),(R u124 (R (R Z3120 u92 92) u122 122) 124),(R u124 (R (R Z3120 u92 92) u122 122) 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4303 u22 22) u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),Z5996,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u106 Z2386 106),(R Z6862 u122 122),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3267 63),(R (R Z7800 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4795 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z6206 u40 40) u104 104),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2573 113),(R Z7107 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3506⟩,⟨⟨(R u15 Z760 15),(R (R Z5087 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u36 Z1841 36) u40 40),(R Z6456 u92 92),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u127 Z2834 127),(R Z7317 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3742,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z765 15),Z5182,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u38 38),(R Z6472 u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2847 127),Z7349,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4056 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z989,(R (R Z5404 u22 22) u86 86),Z989,Z989⟩,⟨(R u106 Z2180 106),Z6726,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3125 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4328,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1280,(R (R Z6004 u40 40) u104 104),Z1280,Z1280⟩,⟨(R u106 Z2393 106),(R (R Z6867 u40 40) u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7814 u122 122),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4856,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,Z6214,Z1536,Z1536⟩,⟨(R u49 Z2598 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5218,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1957 102),Z6540,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2896,(R (R Z7446 u40 40) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z239 65),Z4132,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1063,Z5499,Z1063,Z1063⟩,⟨Z2237,(R (R Z6757 u40 40) u104 104),Z2237,Z2237⟩,⟨Z3182,(R (R Z7659 u92 92) u122 122),Z3182,Z3182⟩⟩,⟨⟨Z460,Z4538,Z460,Z460⟩,⟨Z1362,Z6072,Z1362,Z1362⟩,⟨Z2492,Z6911,Z2492,Z2492⟩,Z3326⟩,⟨⟨Z694,(R (R (R Z4937 u22 22) u76 76) u86 86),Z694,Z694⟩,⟨Z1629,Z6298,Z1629,Z1629⟩,⟨Z2680,(R Z7202 u88 88),Z2680,Z2680⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R (R Z5316 u22 22) u86 86),Z941,Z941⟩,⟨(R Z2002 u40 40),(R (R Z6603 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z7507 u88 88) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4204,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1155,Z5856,Z1155,Z1155⟩,⟨Z2318,(R (R Z6794 u88 88) u92 92),Z2318,Z2318⟩,⟨(R Z3224 u122 122),(R (R (R Z7717 u40 40) u104 104) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z519 15),Z4708,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z6122 u92 92),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u113 Z2527 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3417⟩,⟨⟨Z721,(R Z4987 u76 76),Z721,Z721⟩,⟨Z1712,(R Z6358 u88 88),Z1712,Z1712⟩,⟨(R u113 Z2739 113),(R Z7236 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z973,(R (R Z5355 u22 22) u86 86),Z973,Z973⟩,⟨(R u106 Z2115 106),(R (R Z6644 u40 40) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7535 u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z356,(R (R Z4270 u22 22) u86 86),Z356,Z356⟩,⟨Z1199,(R Z5976 u88 88),Z1199,Z1199⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R (R Z6822 u40 40) u92 92) u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3254 127),Z7754,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z585,Z4769,Z585,Z585⟩,⟨Z1491,(R Z6178 u88 88),Z1491,Z1491⟩,⟨(R u49 Z2544 49),(R Z7035 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3467⟩,⟨⟨(R u79 Z747 79),Z5065,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1821 36),Z6406,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2790,(R (R Z7275 u40 40) u104 104),Z2790,Z2790⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3749,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z786 79),(R (R Z5193 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),(R (R Z6490 u92 92) u122 122),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,(R (R Z7377 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4080 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1006,(R (R Z5409 u22 22) u86 86),Z1006,Z1006⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6734 u88 88),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u63 Z3140 63),(R (R Z7614 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4360,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1322 90),(R Z6026 u122 122),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6880 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7820 u40 40) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4916 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1550 u86 86),Z6226,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2623 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z5244,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1967 102),(R (R Z6544 u40 40) u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7470 u40 40) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z269 u38 38),Z4172,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1071 u86 86),Z5628,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2242,Z6761,Z2242,Z2242⟩,⟨Z3195,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4632,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1381,Z6078,Z1381,Z1381⟩,⟨(R Z2504 u104 104),(R (R Z6925 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3352⟩,⟨⟨Z704,(R (R (R Z4944 u22 22) u76 76) u86 86),Z704,Z704⟩,⟨(R (R Z1654 u88 88) u92 92),Z6312,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u124 Z2691 124),(R (R (R Z7208 u40 40) u88 88) u104 104),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z951,(R (R Z5323 u22 22) u86 86),Z951,Z951⟩,⟨(R Z2027 u104 104),(R (R Z6629 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z7520 u88 88),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z328 79),Z4232,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1174,Z5867,Z1174,Z1174⟩,⟨Z2329,(R (R (R Z6799 u40 40) u88 88) u104 104),Z2329,Z2329⟩,⟨(R Z3229 u122 122),(R Z7726 u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4720,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1455,Z6134,Z1455,Z1455⟩,⟨(R u113 Z2531 113),Z7012,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3434⟩,⟨⟨(R u15 Z727 15),(R Z5030 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,(R (R (R Z6373 u40 40) u88 88) u104 104),Z1765,Z1765⟩,⟨Z2750,(R (R Z7250 u40 40) u104 104),Z2750,Z2750⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z977,(R (R Z5362 u22 22) u86 86),Z977,Z977⟩,⟨Z2122,(R (R (R Z6650 u40 40) u104 104) u122 122),Z2122,Z2122⟩,⟨(R u127 Z3061 127),(R (R (R Z7539 u40 40) u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4284 u22 22) u86 86),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1203 u22 22),(R Z5982 u92 92),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u106 Z2375 106),Z6834,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3258 127),(R (R Z7778 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z590,(R (R Z4784 u22 22) u86 86),Z590,Z590⟩,⟨Z1497,Z6190,Z1497,Z1497⟩,⟨(R u49 Z2548 49),Z7051,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3493⟩,⟨⟨(R u79 Z751 79),(R (R Z5076 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1828 36),(R (R Z6422 u40 40) u104 104),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2801 u86 86),Z7288,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R (R Z5200 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1906 102),(R (R Z6507 u40 40) u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2874,(R (R Z7381 u40 40) u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z201 1),(R Z4106 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1019 u88 88),(R (R Z5416 u22 22) u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2211,Z6743,Z2211,Z2211⟩,⟨(R u127 Z3154 127),(R Z7638 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4448,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z6036,(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6894 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3299 127),(R (R Z7824 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z678,(R (R (R Z4921 u22 22) u76 76) u86 86),Z678,Z678⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6240 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R Z7176 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5288,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6566 u122 122),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2917 49),Z7479,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4180,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1129,Z5739,Z1129,Z1129⟩,⟨(R u36 Z2260 36),(R Z6767 u92 92),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3201,(R (R Z7690 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4676,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R Z1390 u92 92),(R Z6100 u122 122),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2511 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3378⟩,⟨⟨Z710,(R (R (R Z4949 u22 22) u76 76) u86 86),Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6326,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7212 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z964,(R (R Z5341 u22 22) u86 86),Z964,Z964⟩,⟨Z2095,(R (R Z6634 u40 40) u104 104),Z2095,Z2095⟩,⟨(R (R (R Z2991 u26 26) u42 42) u60 60),(R Z7525 u88 88),(R (R (R Z2991 u26 26) u42 42) u60 60),(R (R (R Z2991 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4253 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z5960,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2344,(R Z6803 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R (R Z7734 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z568,(R (R (R Z4735 u22 22) u76 76) u86 86),Z568,Z568⟩,⟨Z1471,(R (R Z6143 u40 40) u104 104),Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3451⟩,⟨⟨(R u15 Z735 15),(R Z5044 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,(R Z6378 u88 88),Z1783,Z1783⟩,⟨(R Z2775 u22 22),Z7263,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3661⟩⟩,⟨⟨⟨Z141,Z3992,Z141,Z141⟩,⟨Z981,(R (R Z5369 u22 22) u86 86),Z981,Z981⟩,⟨(R u106 Z2164 106),(R Z6670 u122 122),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 Z3114 124),(R (R (R Z7549 u40 40) u88 88) u104 104),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z390,(R (R Z4300 u22 22) u86 86),Z390,Z390⟩,⟨(R Z1260 u26 26),Z5990,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 Z2381 106),(R (R Z6849 u40 40) u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3263 127),(R (R Z7797 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4791 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1504,Z6200,Z1504,Z1504⟩,⟨(R u113 Z2568 113),(R (R (R Z7088 u40 40) u88 88) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3500⟩,⟨⟨(R u79 Z757 79),(R (R Z5083 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1838 36),(R Z6448 u122 122),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2815 63),(R Z7310 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5205 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,Z6526,Z1913,Z1913⟩,⟨(R Z2883 u40 40),(R (R (R Z7404 u40 40) u88 88) u104 104),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4125 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1044 u22 22),Z5456,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2223,(R Z6750 u88 88),Z2223,Z2223⟩,⟨(R u127 Z3165 127),(R Z7648 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4460,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,Z6058,Z1343,Z1343⟩,⟨(R Z2476 u40 40),(R Z6903 u88 88),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3321,(R (R Z7828 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z4931 u76 76),Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6266 u40 40) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2659 36),Z7185,(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z5307,Z917,Z917⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6576 u40 40) u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z7501 u88 88) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4190 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1141,Z5828,Z1141,Z1141⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6775,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z3217,(R (R Z7713 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨Z512,Z4696,Z512,Z512⟩,⟨Z1400,Z6110,Z1400,Z1400⟩,⟨(R u49 Z2518 49),(R (R Z6981 u92 92) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3395⟩,⟨⟨Z717,(R Z4960 u76 76),Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6346 u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),(R Z7229 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,(R (R Z5348 u22 22) u86 86),Z969,Z969⟩,⟨(R Z2108 u42 42),(R (R Z6639 u40 40) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3036 63),(R Z7529 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4262 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1189,Z5968,Z1189,Z1189⟩,⟨Z2351,Z6814,Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R (R Z7750 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,(R Z4750 u76 76),Z579,Z579⟩,⟨Z1481,(R Z6166 u122 122),Z1481,Z1481⟩,⟨(R u113 Z2540 113),Z7023,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3460⟩,⟨⟨(R u79 Z743 79),(R Z5050 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),(R Z6394 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7270,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3680⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4028,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z985,(R (R Z5392 u22 22) u86 86),Z985,Z985⟩,⟨(R u106 Z2171 106),Z6713,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),(R (R Z7563 u88 88) u122 122),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4304 u22 22) u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1267 90),Z5998,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u106 Z2387 106),(R (R Z6863 u40 40) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3268 63),(R (R Z7801 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4796 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1527 90),(R (R Z6207 u40 40) u104 104),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2574 113),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3517⟩,⟨⟨(R u15 Z761 15),Z5124,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z6460 u92 92),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u127 Z2837 127),(R Z7333 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z5184,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),(R Z6478 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),Z7351,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4058 u22 22) u76 76) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z990,(R (R Z5405 u22 22) u86 86),Z990,Z990⟩,⟨(R (R u106 Z2183 106) u122 122),Z6727,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u63 Z3126 63),(R (R Z7598 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4340,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1287,Z6008,Z1287,Z1287⟩,⟨(R u102 Z2394 102),(R (R (R Z6868 u40 40) u104 104) u122 122),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3292 127),(R Z7816 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1538 90),Z6216,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2610 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5219,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1958 102),(R (R Z6541 u40 40) u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2907 u88 88),(R (R Z7454 u40 40) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z244,Z4140,Z244,Z244⟩,⟨Z1064,Z5503,Z1064,Z1064⟩,⟨Z2238,Z6758,Z2238,Z2238⟩,⟨Z3187,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3187,Z3187⟩⟩,⟨⟨Z470,Z4540,Z470,Z470⟩,⟨Z1364,(R (R Z6074 u40 40) u104 104),Z1364,Z1364⟩,⟨(R Z2501 u104 104),Z6913,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3328⟩,⟨⟨Z695,(R (R (R Z4939 u22 22) u76 76) u86 86),Z695,Z695⟩,⟨Z1630,(R Z6302 u92 92),Z1630,Z1630⟩,⟨(R u124 Z2682 124),(R (R Z7203 u88 88) u92 92),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z948,(R (R Z5319 u22 22) u86 86),Z948,Z948⟩,⟨Z2016,(R (R Z6604 u40 40) u104 104),Z2016,Z2016⟩,⟨(R u113 Z2958 113),(R (R Z7509 u88 88) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4208,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1167,Z5857,Z1167,Z1167⟩,⟨Z2319,(R Z6796 u88 88),Z2319,Z2319⟩,⟨(R Z3225 u122 122),Z7719,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4710,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1420 u26 26) u60 60),Z6126,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R u113 Z2528 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3418⟩,⟨⟨Z722,(R Z5006 u76 76),Z722,Z722⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6362 u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2743 113),(R (R Z7241 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z974,(R (R Z5357 u22 22) u86 86),Z974,Z974⟩,⟨(R u106 Z2116 106),(R (R Z6646 u40 40) u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7536 u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z365,(R (R Z4271 u22 22) u86 86),Z365,Z365⟩,⟨Z1200,Z5978,Z1200,Z1200⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6824 u92 92),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3255 127),(R Z7762 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z587,Z4771,Z587,Z587⟩,⟨Z1494,(R Z6180 u88 88),Z1494,Z1494⟩,⟨(R u49 Z2545 49),(R Z7039 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3488⟩,⟨⟨(R u79 Z748 79),Z5067,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1822 36),Z6410,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2791 102),(R (R Z7276 u40 40) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z787 79),(R (R Z5195 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1900 102),(R (R Z6492 u92 92) u122 122),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2859,(R (R Z7378 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4092 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1012,(R (R Z5411 u22 22) u86 86),Z1012,Z1012⟩,⟨(R (R u106 Z2188 106) u122 122),Z6737,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u127 Z3151 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4368,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1331 90),(R Z6028 u122 122),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6884,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7821 u40 40) u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z669,(R Z4917 u76 76),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6228,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z7155 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3547⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨(R (R Z886 u22 22) u26 26),Z5260,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1968 102),Z6548,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7471 u40 40) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4174,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1072 u86 86),Z5639,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u36 Z2247 36),Z6762,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3196,(R (R (R Z7670 u40 40) u92 92) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4636,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1382,Z6094,Z1382,Z1382⟩,⟨(R Z2505 u104 104),(R Z6945 u122 122),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3357⟩,⟨⟨Z705,(R (R (R Z4946 u22 22) u76 76) u86 86),Z705,Z705⟩,⟨(R Z1656 u88 88),Z6314,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2696 u100 100),(R Z7209 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3849,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z952,(R (R Z5324 u22 22) u86 86),Z952,Z952⟩,⟨(R Z2028 u104 104),(R (R Z6630 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2988 u26 26) u42 42) u60 60),(R (R Z7521 u88 88) u122 122),(R (R (R Z2988 u26 26) u42 42) u60 60),(R (R (R Z2988 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z331 79),Z4240,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z5870,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2339,(R Z6800 u88 88),Z2339,Z2339⟩,⟨(R u63 Z3233 63),Z7727,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4728,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1468,Z6136,Z1468,Z1468⟩,⟨(R u113 Z2532 113),(R Z7015 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3436⟩,⟨⟨(R u15 Z728 15),(R Z5032 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1770 36),(R (R (R Z6374 u40 40) u88 88) u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2753,Z7252,Z2753,Z2753⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z978,(R (R Z5365 u22 22) u86 86),Z978,Z978⟩,⟨Z2125,(R (R (R Z6651 u40 40) u104 104) u122 122),Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R (R (R Z7546 u40 40) u88 88) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4292 u22 22) u86 86),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1208 u22 22),(R Z5984 u92 92),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2378,Z6839,Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R (R Z7779 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z591,(R (R Z4786 u22 22) u86 86),Z591,Z591⟩,⟨Z1499,Z6194,Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R (R Z7061 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3495⟩,⟨⟨(R u79 Z753 79),(R (R Z5077 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1832 36),(R (R Z6423 u40 40) u104 104),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2806,Z7290,Z2806,Z2806⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z794 79),(R (R Z5202 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1907 102),Z6510,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2880 u40 40),(R (R (R Z7382 u40 40) u104 104) u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4108 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5435,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2212,Z6744,Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R Z7643 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4452,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z6042,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6895,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z7825 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z680,(R Z4922 u76 76),Z680,Z680⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6248 u92 92),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),Z7180,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z904 90),Z5291,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6568 u122 122),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2920 49),Z7483,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4186,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1130,Z5747,Z1130,Z1130⟩,⟨(R u106 Z2269 106),Z6769,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3211,(R (R Z7698 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u90 Z502 90),Z4680,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1392 u92 92),Z6102,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2512 49),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3380⟩,⟨⟨Z711,(R (R (R Z4951 u22 22) u76 76) u86 86),Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6334,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2718 49),(R (R Z7214 u88 88) u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z965,(R (R Z5344 u22 22) u86 86),Z965,Z965⟩,⟨(R Z2104 u42 42),(R (R Z6635 u40 40) u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,(R Z7526 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4254 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1181,Z5962,Z1181,Z1181⟩,⟨Z2345,(R Z6804 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R (R Z7741 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z569,(R Z4736 u76 76),Z569,Z569⟩,⟨Z1473,(R (R Z6144 u40 40) u104 104),Z1473,Z1473⟩,⟨(R u113 Z2536 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3452⟩,⟨⟨(R u15 Z736 15),(R Z5046 u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1809,(R Z6380 u88 88),Z1809,Z1809⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7265 u40 40) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3665⟩⟩,⟨⟨⟨Z158,Z4000,Z158,Z158⟩,⟨Z982,(R (R Z5370 u22 22) u86 86),Z982,Z982⟩,⟨(R u106 Z2166 106),(R Z6672 u122 122),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u124 (R Z3118 u122 122) 124),(R (R (R Z7550 u40 40) u88 88) u104 104),(R u124 (R Z3118 u122 122) 124),(R u124 (R Z3118 u122 122) 124)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4301 u22 22) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1262 90),Z5992,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u102 Z2382 102),(R (R Z6856 u40 40) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3264,(R (R Z7798 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4793 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z6202,Z1510,Z1510⟩,⟨(R u113 Z2570 113),(R Z7090 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3501⟩,⟨⟨Z758,(R (R Z5084 u22 22) u86 86),Z758,Z758⟩,⟨(R (R u36 Z1839 36) u40 40),(R Z6450 u92 92),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u63 Z2824 63),(R (R (R Z7313 u40 40) u88 88) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5207 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,(R Z6530 u122 122),Z1923,Z1923⟩,⟨(R Z2884 u40 40),(R Z7424 u92 92),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4126 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1046 u22 22),Z5460,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2224,(R Z6752 u92 92),Z2224,Z2224⟩,⟨(R u127 Z3166 127),(R Z7652 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4492,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,Z6062,Z1345,Z1345⟩,⟨Z2477,(R Z6905 u92 92),Z2477,Z2477⟩,⟨Z3323,(R (R (R Z7829 u40 40) u104 104) u122 122),Z3323,Z3323⟩⟩,⟨⟨Z690,(R Z4933 u76 76),Z690,Z690⟩,⟨Z1606,Z6272,Z1606,Z1606⟩,⟨(R u36 Z2666 36),Z7186,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,Z5309,Z922,Z922⟩,⟨Z1977,Z6580,Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R (R Z7502 u88 88) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4191 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1151,Z5831,Z1151,Z1151⟩,⟨Z2295,Z6776,Z2295,Z2295⟩,⟨Z3218,(R (R Z7714 u40 40) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z513 15),Z4698,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1402,Z6112,Z1402,Z1402⟩,⟨(R u49 Z2524 49),(R (R Z6985 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3397⟩,⟨⟨Z718,(R Z4962 u76 76),Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6348 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R (R (R Z7231 u40 40) u92 92) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z970,(R (R Z5349 u22 22) u86 86),Z970,Z970⟩,⟨(R u106 Z2110 106),(R (R Z6640 u40 40) u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3037 63),(R (R Z7530 u88 88) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,(R (R Z4264 u22 22) u86 86),Z349,Z349⟩,⟨Z1190,Z5970,Z1190,Z1190⟩,⟨Z2352,(R Z6818 u92 92),Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R (R Z7751 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z580,(R (R Z4752 u22 22) u86 86),Z580,Z580⟩,⟨Z1482,(R Z6168 u122 122),Z1482,Z1482⟩,⟨Z2541,(R Z7026 u122 122),Z2541,Z2541⟩,Z3462⟩,⟨⟨(R u79 Z744 79),(R Z5051 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),(R (R Z6398 u88 88) u122 122),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2781,(R (R Z7272 u40 40) u104 104),Z2781,Z2781⟩,Z3683⟩⟩,⟨⟨⟨Z162,Z4032,Z162,Z162⟩,⟨Z986,(R (R Z5393 u22 22) u86 86),Z986,Z986⟩,⟨(R u106 Z2173 106),Z6714,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u124 (R Z3122 u92 92) 124),(R (R Z7566 u88 88) u122 122),(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4312 u22 22) u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1268 90),Z6000,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2388 102),(R (R Z6864 u40 40) u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3272 63),(R (R (R Z7802 u40 40) u104 104) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4798 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1530,(R (R Z6208 u40 40) u104 104),Z1530,Z1530⟩,⟨(R u113 Z2577 113),(R (R Z7121 u40 40) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3519⟩,⟨⟨(R u15 Z762 15),Z5144,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u36 Z1844 36) u40 40),(R (R (R Z6466 u40 40) u92 92) u104 104),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u127 Z2840 127),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z5187,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),(R Z6486 u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),(R (R Z7355 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z999,(R (R Z5407 u22 22) u86 86),Z999,Z999⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6730 u122 122),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u63 Z3127 63),(R (R Z7612 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4352,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1319 90),Z6022,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2401,Z6874,Z2401,Z2401⟩,⟨(R u127 Z3293 127),(R (R Z7818 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4910 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1539 90),Z6218,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2621 113),(R (R Z7152 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5236,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1959 102),(R (R Z6542 u40 40) u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7461 u40 40) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z247,Z4160,Z247,Z247⟩,⟨Z1069,Z5597,Z1069,Z1069⟩,⟨Z2240,Z6759,Z2240,Z2240⟩,⟨Z3189,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4542,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1366,(R (R Z6075 u40 40) u104 104),Z1366,Z1366⟩,⟨(R Z2502 u104 104),Z6914,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3333⟩,⟨⟨Z697,(R (R (R Z4940 u22 22) u76 76) u86 86),Z697,Z697⟩,⟨Z1631,Z6306,Z1631,Z1631⟩,⟨(R u124 Z2684 124),(R Z7205 u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3845,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z949,(R (R Z5321 u22 22) u86 86),Z949,Z949⟩,⟨(R Z2024 u104 104),Z6624,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2961 u122 122),(R (R (R Z7515 u40 40) u88 88) u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4212,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1168,Z5859,Z1168,Z1168⟩,⟨Z2326,(R Z6797 u88 88),Z2326,Z2326⟩,⟨(R Z3226 u122 122),Z7723,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4712,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,Z6130,Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3420⟩,⟨⟨Z723,(R Z5008 u76 76),Z723,Z723⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6364 u88 88),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2744 113),Z7243,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3958,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z975,(R (R Z5359 u22 22) u86 86),Z975,Z975⟩,⟨(R u106 Z2119 106),(R (R Z6647 u40 40) u104 104),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3056 127),(R Z7537 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z367,(R (R Z4272 u22 22) u86 86),Z367,Z367⟩,⟨Z1201,Z5979,Z1201,Z1201⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6826 u92 92),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3256 127),(R (R Z7776 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z588,Z4773,Z588,Z588⟩,⟨Z1495,(R Z6186 u92 92),Z1495,Z1495⟩,⟨(R u49 Z2546 49),Z7045,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3489⟩,⟨⟨(R u79 Z749 79),(R (R Z5073 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1826 36),Z6412,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u102 Z2793 102),(R (R (R Z7277 u40 40) u104 104) u122 122),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),(R (R Z5196 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1901 102),Z6494,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2866,(R (R Z7379 u40 40) u104 104),Z2866,Z2866⟩⟩,⟨⟨Z194,(R Z4098 u76 76),Z194,Z194⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z5412 u22 22) u86 86),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2189,Z6740,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R (R (R Z7617 u40 40) u104 104) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4424,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u90 Z1335 90) u92 92),Z6030,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6891,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R (R Z7822 u40 40) u104 104) u122 122),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z671,(R Z4918 u76 76),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6230 u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3814,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u22 22),Z5264,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1969 102),Z6562,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2912,(R (R Z7472 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4176,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1074 u86 86),Z5644,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2249,Z6764,Z2249,Z2249⟩,⟨Z3197,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u90 Z491 90),Z4640,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1388 u92 92),Z6096,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2509 49),(R Z6949 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3375⟩,⟨⟨Z707,(R (R (R Z4947 u22 22) u76 76) u86 86),Z707,Z707⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z6322 u40 40) u104 104),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2700,(R Z7210 u88 88),Z2700,Z2700⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,(R (R Z5326 u22 22) u86 86),Z960,Z960⟩,⟨Z2029,(R (R Z6631 u40 40) u104 104),Z2029,Z2029⟩,⟨(R (R (R Z2989 u26 26) u42 42) u60 60),(R Z7522 u88 88),(R (R (R Z2989 u26 26) u42 42) u60 60),(R (R (R Z2989 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z334 79),Z4244,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),Z5954,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2342,(R Z6801 u88 88),Z2342,Z2342⟩,⟨(R u63 Z3234 63),(R Z7729 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4733 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1469,Z6140,Z1469,Z1469⟩,⟨(R u113 Z2533 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3437⟩,⟨⟨(R u15 Z731 15),(R Z5033 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1772 36),(R (R (R Z6375 u40 40) u88 88) u104 104),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2755,(R (R Z7258 u40 40) u104 104),Z2755,Z2755⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3986 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,(R (R Z5367 u22 22) u86 86),Z979,Z979⟩,⟨Z2135,(R (R (R Z6652 u40 40) u104 104) u122 122),Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R (R (R Z7547 u40 40) u88 88) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4296 u22 22) u86 86),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1235,Z5986,Z1235,Z1235⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6841 u40 40) u104 104),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3260 127),(R (R Z7780 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,(R (R Z4787 u22 22) u86 86),Z618,Z618⟩,⟨Z1500,Z6196,Z1500,Z1500⟩,⟨(R u49 Z2550 49),(R (R Z7075 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3496⟩,⟨⟨(R u79 Z754 79),(R (R Z5080 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1833 36),Z6426,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2808 63),(R Z7292 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z810 u76 76),(R (R Z5203 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1911,Z6518,Z1911,Z1911⟩,⟨Z2881,Z7388,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z221 65),(R Z4110 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5439,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2214,Z6746,Z2214,Z2214⟩,⟨(R u127 Z3163 127),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4456,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R Z6046 u88 88),(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6897,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R (R (R Z7826 u40 40) u104 104) u122 122),Z3317,Z3317⟩⟩,⟨⟨Z684,(R Z4926 u76 76),Z684,Z684⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6256,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z7181 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z905 90),Z5299,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6574 u40 40) u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2921 49),(R Z7491 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z284,Z4188,Z284,Z284⟩,⟨Z1132,Z5751,Z1132,Z1132⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6770,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3212,Z7703,Z3212,Z3212⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4684,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1393,Z6104,Z1393,Z1393⟩,⟨(R u49 Z2514 49),(R Z6976 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3392⟩,⟨⟨Z714,(R Z4953 u76 76),Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6338,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z7220 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z966,(R (R Z5346 u22 22) u86 86),Z966,Z966⟩,⟨(R Z2105 u42 42),(R (R Z6636 u40 40) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3030 63),(R Z7527 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4255 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1187,Z5964,Z1187,Z1187⟩,⟨Z2347,(R (R Z6805 u88 88) u122 122),Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R (R Z7748 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z573,(R Z4740 u76 76),Z573,Z573⟩,⟨Z1478,Z6148,Z1478,Z1478⟩,⟨(R u113 Z2537 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3456⟩,⟨⟨(R u15 Z741 15),(R Z5047 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R Z6386 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7266,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3666⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4008,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z983,(R (R Z5372 u22 22) u86 86),Z983,Z983⟩,⟨(R u106 Z2167 106),(R Z6710 u122 122),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u124 (R (R Z3119 u92 92) u122 122) 124),(R (R (R (R Z7551 u40 40) u88 88) u104 104) u122 122),(R u124 (R (R Z3119 u92 92) u122 122) 124),(R u124 (R (R Z3119 u92 92) u122 122) 124)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4302 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1264 90),Z5994,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6859,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3266 63),(R (R Z7799 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4794 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,Z6204,Z1516,Z1516⟩,⟨(R u113 Z2571 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3503⟩,⟨⟨(R u15 Z759 15),(R (R Z5085 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u36 Z1840 36) u40 40),(R Z6454 u92 92),(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R u63 Z2826 63),(R Z7315 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5209,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1955 102),Z6536,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2885 u40 40),(R (R (R Z7427 u40 40) u92 92) u104 104),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4127 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1048 u22 22),Z5461,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2230,Z6755,Z2230,Z2230⟩,⟨Z3175,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z455,Z4498,Z455,Z455⟩,⟨Z1349,Z6064,Z1349,Z1349⟩,⟨(R Z2478 u40 40),Z6909,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3324,(R (R (R Z7831 u40 40) u104 104) u122 122),Z3324,Z3324⟩⟩,⟨⟨Z691,(R Z4934 u76 76),Z691,Z691⟩,⟨Z1617,(R Z6292 u122 122),Z1617,Z1617⟩,⟨(R Z2669 u60 60),(R Z7188 u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z939,(R (R Z5314 u22 22) u86 86),Z939,Z939⟩,⟨(R Z1998 u40 40),(R Z6600 u122 122),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2953 113),(R (R Z7503 u88 88) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,(R (R Z4192 u22 22) u86 86),Z300,Z300⟩,⟨Z1153,Z5834,Z1153,Z1153⟩,⟨Z2300,(R Z6779 u88 88),Z2300,Z2300⟩,⟨Z3219,(R (R Z7715 u40 40) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z517 15),Z4700,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1411,(R Z6114 u88 88),Z1411,Z1411⟩,⟨(R u113 Z2525 113),Z6987,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3399⟩,⟨⟨Z719,(R Z4963 u76 76),Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6350 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R Z7233 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z971,(R (R Z5351 u22 22) u86 86),Z971,Z971⟩,⟨(R u106 Z2112 106),(R (R Z6642 u40 40) u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R (R Z7532 u40 40) u88 88) u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z353,(R (R Z4268 u22 22) u86 86),Z353,Z353⟩,⟨Z1191,Z5972,Z1191,Z1191⟩,⟨Z2358,(R Z6819 u92 92),Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R (R Z7752 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z581,Z4757,Z581,Z581⟩,⟨Z1483,Z6172,Z1483,Z1483⟩,⟨(R u49 Z2542 49),Z7031,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3464⟩,⟨⟨(R u79 Z745 79),(R Z5053 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,(R (R Z6400 u88 88) u122 122),Z1817,Z1817⟩,⟨(R u102 Z2782 102),(R (R Z7273 u40 40) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3684⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,⟨Z987,(R (R Z5394 u22 22) u86 86),Z987,Z987⟩,⟨(R u106 Z2175 106),(R (R Z6724 u40 40) u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u124 (R (R Z3123 u92 92) u122 122) 124),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u124 (R (R Z3123 u92 92) u122 122) 124),(R u124 (R (R Z3123 u92 92) u122 122) 124)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4320,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),(R (R Z6002 u40 40) u104 104),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6865 u40 40) u104 104),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3273 63),Z7804,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4802,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1532 90),Z6210,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2594,Z7123,Z2594,Z2594⟩,Z3524⟩,⟨⟨(R u15 Z763 15),Z5171,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R (R (R Z6468 u40 40) u92 92) u104 104),Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R Z7340 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29238 ok29238)
