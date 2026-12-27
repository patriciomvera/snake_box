import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s37749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 7231925392399170682888) (lf 57349)) (node (lf 4362346525) (lf 963877534855512118) (lf 882796793678037030) (lf 4362346525)) (node (lf 127008023060679) (lf 136352327729216) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 765693306889125908) (lf 7047274567) (lf 7047274567))) (node (node (lf 40133852274697) (lf 3260747) (lf 8117306059743079727116) (lf 40133852274697)) (node (lf 7315234853) (lf 105562780467216) (lf 972886383511781432) (lf 7315234853)) (node (lf 12322920488879339945998) (lf 117653516222508) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 882796792805621798) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956873) (lf 3506553) (lf 8560027921910960783380) (lf 9731956873)) (node (lf 828761849185206420) (lf 1135006070465789976) (lf 1044953874899468370) (lf 828761849185206420)) (node (lf 135804116164759) (lf 9150485886046581620800) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259515496) (lf 1004413780731969604) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330428900450345582600) (lf 1080971123422527516) (lf 945837292856688660) (lf 10330428900450345582600)) (node (lf 3959857181) (lf 9298086840443081441308) (lf 3959857181) (lf 3959857181)) (node (lf 1135030266232520860) (lf 1004392885984198664) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 127558315868264) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1204359) (lf 3227943) (lf 7453367386077380771848) (lf 1204359)) (node (lf 352291) (lf 1116999922857476160) (lf 972885283060613162) (lf 352291)) (node (lf 1477237857281671176) (lf 15033172052) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 66528037642341) (lf 990873288258060308) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033385995) (lf 3539287) (lf 765688909715030028) (lf 5033385995)) (node (lf 12953444497) (lf 9150485859658302554128) (lf 972886384317087812) (lf 12953444497)) (node (lf 1974497) (lf 9297978767246163886132) (lf 1974497) (lf 1974497)) (node (lf 1974505) (lf 122606687518758) (lf 1974505) (lf 1974505))) (node (node (lf 10134659219) (lf 107212047581200) (lf 7453250299084138692628) (lf 10134659219)) (node (lf 100617327796375) (lf 1117015860944044056) (lf 120954064568412) (lf 100617327796375)) (node (lf 136354476007624) (lf 9150512912042392404040) (lf 136354476007624) (lf 136354476007624)) (node (lf 9445854497302006923448) (lf 107759924928580) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8043618171440365453450) (lf 13087801408) (lf 747687705345048612) (lf 8043618171440365453450)) (node (lf 11658900736126495391788) (lf 12482723884) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1585337444088922144) (lf 990896930509520904) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034801) (lf 127556167565416) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 8117513223126915891208) (lf 4630618117)) (node (lf 1026919682161262724) (lf 117660831105108) (lf 828760195756130354) (lf 1026919682161262724)) (node (lf 15638143177) (lf 138555109113976) (lf 15638143177) (lf 15638143177)) (node (lf 1117024664621449416) (lf 860285396368900132) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9887580933094851559428) (lf 3162467) (lf 7305793435686459179020) (lf 9887580933094851559428)) (node (lf 133602945179827) (lf 11677319192) (lf 990910678431400004) (lf 133602945179827)) (node (lf 102158438020455122562727954) (lf 9298059832039456702516) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 1004410480989077554) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980840614172431630340) (lf 107212852920344) (lf 7231952420594004721684) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 810733698323677212) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407790235) (lf 8265123242996786741326) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 122608834936902) (lf 16846315707) (lf 16846315707))) (node (node (lf 720662262378037388) (lf 16644595832) (lf 972878685588095012) (lf 720662262378037388)) (node (lf 17248559289) (lf 136351119769646) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 747674510333100044) (lf 1892581) (lf 1892581)) (node (lf 9482761497348356702400) (lf 6051198663690790535176) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 6789068428839538032652) (lf 4764803079)) (node (lf 102816082649227) (lf 1135030264486920288) (lf 945853786067976242) (lf 102816082649227)) (node (lf 14698504331) (lf 864793387331960876) (lf 14698504331) (lf 14698504331)) (node (lf 13429734148749317144620) (lf 990882084351082532) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956871) (lf 3375473) (lf 118756651925516) (lf 9731956871)) (node (lf 64324987412517) (lf 109955994976280) (lf 118760544239686) (lf 64324987412517)) (node (lf 12544308438262509879364) (lf 9150512902146787754038) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986896951) (lf 1004410481391730744) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838659603) (lf 138551552344088) (lf 882786898610257940) (lf 5838659603)) (node (lf 8254873651) (lf 7084369465202851627036) (lf 8254873651) (lf 8254873651)) (node (lf 68725718556701) (lf 9150593986731289870426) (lf 68725718556701) (lf 68725718556701)) (node (lf 17181942010) (lf 111063493148746) (lf 17181942010) (lf 17181942010))) (node (node (lf 1319063) (lf 1080971124630487086) (lf 945846089486581796) (lf 1319063)) (node (lf 97926681115941660810297348) (lf 123157516910646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 945832893937762316) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 6789140484234552836104) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548869) (lf 3440927) (lf 8560090965708674318344) (lf 548869)) (node (lf 6509830169) (lf 1116999922186387510) (lf 1044953871946678310) (lf 6509830169)) (node (lf 8486466157489772093634) (lf 117661166649416) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577798375) (lf 1004403881905946644) (lf 16577798375) (lf 16577798375))) (node (node (lf 110510650499207) (lf 3457359) (lf 6789149493632830849036) (lf 110510650499207)) (node (lf 11142328850567594852366) (lf 123154966773776) (lf 972892980581646392) (lf 11142328850567594852366)) (node (lf 13893165199) (lf 138546787287084) (lf 13893165199) (lf 13893165199)) (node (lf 62129856946281) (lf 909818390569893926) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805715085) (lf 3375485) (lf 6567788569145960087572) (lf 10805715085)) (node (lf 99517749035156) (lf 927847081589604376) (lf 990907373990936658) (lf 99517749035156)) (node (lf 9076798002144061571222) (lf 981890277923520576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710125199416) (lf 118760409915460) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959644179) (lf 1335340) (lf 118757188796436) (lf 3959644179)) (node (lf 8389091357) (lf 1134992876326518812) (lf 8389091357) (lf 8389091357)) (node (lf 778327) (lf 1004403881100640264) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 14967046260) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335435) (lf 3162411) (lf 8560172030501967134728) (lf 1335435)) (node (lf 1400995) (lf 981894683016511560) (lf 882798993238163498) (lf 1400995)) (node (lf 110514274869385) (lf 123159664394326) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 105013293449236) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476770955) (lf 3244381) (lf 972875385442549772) (lf 11476770955)) (node (lf 16107700398) (lf 1116971880478834704) (lf 891820486144081988) (lf 16107700398)) (node (lf 15101141137) (lf 8043618184630142189620) (lf 15101141137) (lf 15101141137)) (node (lf 8255348851) (lf 882798991828877354) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013723795) (lf 878297594512916496) (lf 765693307761541140) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 100066027552796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 1135017065582329928) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 1004413780866187334) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521677) (lf 13826023502) (lf 972870989006585892) (lf 51129505521677)) (node (lf 1564735) (lf 688172) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 1044909887320743944) (lf 141302345441441) (lf 141302345441441)) (node (lf 8657969217) (lf 14966227052) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9463472261) (lf 3522871) (lf 1044953869933412360) (lf 9463472261)) (node (lf 100617059360903) (lf 136352529055828) (lf 972885283597484082) (lf 100617059360903)) (node (lf 8560262138234951729288) (lf 837768490630152236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960523) (lf 882810541331480612) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887652997286160605188) (lf 3342691) (lf 8117450174931155845132) (lf 9887652997286160605188)) (node (lf 8929061901273753084066) (lf 12885426200) (lf 8560280149878373056580) (lf 8929061901273753084066)) (node (lf 1089990970752647314) (lf 981883680853753908) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389332) (lf 1004418177570586674) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 99516339626117) (lf 107214597963800) (lf 972878684514353172) (lf 99516339626117)) (node (lf 136901614297269) (lf 85767544471580) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029609626) (lf 1008923970718318676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 1004418179181199434) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990878240020267148) (lf 107214463729708) (lf 7305793448880598712356) (lf 990878240020267148)) (node (lf 565315) (lf 109963242962996) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 801717703714160652) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 6789068426640514777096) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 972858892767887372) (lf 10134560903)) (node (lf 837765199679471754) (lf 702640708586242064) (lf 8560280139982768406578) (lf 837765199679471754)) (node (lf 1663117) (lf 105558753935404) (lf 1663117) (lf 1663117)) (node (lf 1957999) (lf 1044957720103157796) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3506545) (lf 990868891620835340) (lf 11745222791)) (node (lf 7852204085) (lf 131948911886360) (lf 1044943972449714246) (lf 7852204085)) (node (lf 12618104422856248672326) (lf 9298023806540972556346) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130775) (lf 118759604346936) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 107212853051420) (lf 8560181044298291658772) (lf 12282159239)) (node (lf 138001260109995) (lf 8264979100320919928860) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492372788973043740) (lf 9298240000213807661152) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17181941980) (lf 990907373118521426) (lf 17181941980) (lf 17181941980))) (node (node (lf 1269911) (lf 927848737702264884) (lf 118758262603812) (lf 1269911)) (node (lf 15369543813) (lf 105565599039546) (lf 15369543813) (lf 15369543813)) (node (lf 7315693637) (lf 990868890211549196) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 8560027915313891016712) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 7305739390291907379208) (lf 286739)) (node (lf 10805813393) (lf 107214866645050) (lf 8117369126630537445418) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 136352864600136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 1004411578487455764) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960357789828) (lf 3227987) (lf 747674511742386188) (lf 109960357789828)) (node (lf 16040452267) (lf 810727101253910544) (lf 1044953873154637880) (lf 16040452267)) (node (lf 1843407) (lf 1117015860944044076) (lf 1843407) (lf 1843407)) (node (lf 1657395039200723052) (lf 990896932522786854) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187977) (lf 3383707) (lf 7748380189865518874644) (lf 1187977)) (node (lf 30239992635415) (lf 1135012667535654936) (lf 1044956074325377116) (lf 30239992635415)) (node (lf 136904298930391) (lf 9298140903429819285568) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956185305) (lf 1004423676336767044) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361547) (lf 13087653934) (lf 990873289667346452) (lf 10537361547)) (node (lf 4362444829) (lf 9298140883638609985564) (lf 4362444829) (lf 4362444829)) (node (lf 1827031) (lf 891817738707189768) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 120953527591004) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 7748524298456525225992) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 1135017070347386952) (lf 1044953872215113770) (lf 10773348923200854310916)) (node (lf 128107668906183) (lf 123159932829786) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803301) (lf 81371645861908) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3318163) (lf 801717707270930444) (lf 13624369291)) (node (lf 1466419) (lf 9298167898639304491024) (lf 8560199085085080240196) (lf 1466419)) (node (lf 50033618231379) (lf 864790090139303988) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 1004418177033715754) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 927848735286345744) (lf 7305712375291212873748) (lf 14161436819)) (node (lf 1515577) (lf 113260167282716) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 9298167929425630068808) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255266907) (lf 122610043633734) (lf 8255266907) (lf 8255266907))) (node (node (lf 6241361933) (lf 14631329882) (lf 765702104391434276) (lf 6241361933)) (node (lf 516143) (lf 16107044908) (lf 516143) (lf 516143)) (node (lf 942181) (lf 74774576095240) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 6789032397843495747592) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000375941) (lf 3326269) (lf 990866692597579784) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1080981571400237142) (lf 882803391284674610) (lf 1035923583015338118)) (node (lf 58829174300683) (lf 98961684070444) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943787) (lf 891802892548751396) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 3309929) (lf 8560181039900245147660) (lf 702640716170477700)) (node (lf 1482805) (lf 14362001432) (lf 1044942873474957380) (lf 1482805)) (node (lf 51132995624981) (lf 8265123228703135580212) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676543674628493180980) (lf 1044957721042681906) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 98966046916740) (lf 113262784528408) (lf 828743703081713684) (lf 98966046916740)) (node (lf 1116998273120780468) (lf 1134992876326191132) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725987057755) (lf 1080987063388209236) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615725) (lf 990902981514461258) (lf 8389615725) (lf 8389615725))) (node (node (lf 778273) (lf 136350381572140) (lf 882795694166409252) (lf 778273)) (node (lf 1614019) (lf 123157382692916) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 882810539720867852) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 7748299118475156291592) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 666609718449569804) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 1008885487810838544) (lf 1044932977870307378) (lf 8633913991695749628042)) (node (lf 1810629) (lf 1135012667535654956) (lf 1810629) (lf 1810629)) (node (lf 7449731119) (lf 90167738884132) (lf 7449731119) (lf 7449731119))) (node (node (lf 9346855575561) (lf 3277173) (lf 6272631656766815633428) (lf 9346855575561)) (node (lf 3557072917) (lf 837768490630152216) (lf 1044953874362597450) (lf 3557072917)) (node (lf 119311441748167) (lf 981886979388637242) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 1044957721445335096) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 878304192388087836) (lf 972888580119150612) (lf 13745439023113)) (node (lf 1126004372998078634) (lf 864776895999770652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890977949) (lf 107764958093380) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 115461539594322) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 1008913530995081268) (lf 1044925280752042020) (lf 1237135)) (node (lf 56630151028807) (lf 131953878499386) (lf 56630151028807) (lf 56630151028807)) (node (lf 6778560549) (lf 105012756578316) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 7231871349203642138632) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8117396129536604045320) (lf 1204357)) (node (lf 15101075617) (lf 1080971125435793466) (lf 828755797172748330) (lf 15101075617)) (node (lf 57729259986953) (lf 131955220676686) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 945837291984273428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3408215) (lf 7748398199865981878284) (lf 2885787659)) (node (lf 96218744414351) (lf 1008885487811002384) (lf 990893080876646456) (lf 96218744414351)) (node (lf 15101190289) (lf 9150512897748741242926) (lf 15101190289) (lf 15101190289)) (node (lf 16175194345) (lf 105014501408806) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422724115) (lf 3539327) (lf 6567806583544469602324) (lf 3422724115)) (node (lf 101717107957911) (lf 123151745450008) (lf 127557845287016) (lf 101717107957911)) (node (lf 123159866687688) (lf 9298239982621621616704) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153058410315186392) (lf 107759387836479) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14698111123) (lf 13087719478) (lf 6272640672762163413028) (lf 14698111123)) (node (lf 8389042221) (lf 9298275991627431346204) (lf 8389042221) (lf 8389042221)) (node (lf 1585337444088922204) (lf 1004413776705437704) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067577) (lf 127556167499880) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3227955) (lf 891787500795248648) (lf 2483101701)) (node (lf 98967120789636) (lf 1008919579315667022) (lf 990885384295252010) (lf 98967120789636)) (node (lf 13490495625) (lf 136354475212896) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664621465828) (lf 1004393987374891044) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 15944059559947) (lf 3473761) (lf 8117396131735627300876) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 981870486713761816) (lf 8117513256112264724548) (lf 92487031301390908245950482)) (node (lf 63227757748243) (lf 900818887158333492) (lf 63227757748243) (lf 63227757748243)) (node (lf 16309182643) (lf 105014769844266) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801155093) (lf 1008913528579162128) (lf 8117369114535909539860) (lf 46732801155093)) (node (lf 35737953558553) (lf 123155772080156) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139035) (lf 1008919572671791182) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 1044943978019749958) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 16107462768) (lf 972875387053162532) (lf 88521223348365)) (node (lf 1564847) (lf 109962840309806) (lf 1564847) (lf 1564847)) (node (lf 876579) (lf 860277698176778252) (lf 876579) (lf 876579)) (node (lf 17249018049) (lf 8117197971152999383048) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 6051198665889813790732) (lf 13221666949)) (node (lf 32438747504683) (lf 1117012567442522202) (lf 891810590539431986) (lf 32438747504683)) (node (lf 12175328519691862294538) (lf 864791188308672556) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1126030764498567338) (lf 945846088077295652) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154255887) (lf 3260781) (lf 8117513225325939146764) (lf 3154255887)) (node (lf 3557187621) (lf 16912449560) (lf 972892981521170502) (lf 3557187621)) (node (lf 64327672045637) (lf 9298239976024551850036) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 105015306780722) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910035) (lf 119859854393368) (lf 972885281584218132) (lf 1677910035)) (node (lf 136352328261812) (lf 7379508363183486566428) (lf 136352328261812) (lf 136352328261812)) (node (lf 68725718605853) (lf 1135043453861691476) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389566557) (lf 1044946171204460618) (lf 8389566557) (lf 8389566557))) (node (node (lf 778263) (lf 107214061338670) (lf 891802893421166628) (lf 778263)) (node (lf 1613893) (lf 102266795671606) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 1004411577950584844) (lf 1597603) (lf 1597603)) (node (lf 3211529) (lf 666607518889443336) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3424585) (lf 7231862344203410636812) (lf 7305658333200028598407)) (node (lf 3020251149) (lf 9664036880) (lf 8117450199120411656248) (lf 3020251149)) (node (lf 120959836651660) (lf 1080973869248479276) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194287) (lf 1004400584578973734) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224996691971784712) (lf 3375481) (lf 7305649324896429572116) (lf 1224996691971784712)) (node (lf 101716973740197) (lf 963869282075574296) (lf 990902976481296458) (lf 101716973740197)) (node (lf 119311441649815) (lf 9298140900131284402234) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440393833) (lf 891820484734795844) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330320810210796666888) (lf 107212853379100) (lf 909808496374530068) (lf 10330320810210796666888)) (node (lf 4362559533) (lf 8265042150715703230492) (lf 4362559533) (lf 4362559533)) (node (lf 16980386013) (lf 666607518017028104) (lf 16980386013) (lf 16980386013)) (node (lf 115457138689183988937637950) (lf 122609640308818) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8191210140627507527822) (lf 878307492667850806) (lf 801732000922091558) (lf 8191210140627507527822)) (node (lf 98531217785703672605851654) (lf 113262583201856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127558718357668) (lf 738671709124853780) (lf 127558718357668) (lf 127558718357668)) (node (lf 3326229) (lf 972870987127537672) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 7305712368694143107080) (lf 90117)) (node (lf 6509830173) (lf 981891933365026870) (lf 882796794214907942) (lf 6509830173)) (node (lf 118210990497927) (lf 138551351017536) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 1004396185324437524) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205138888510980100) (lf 3293515) (lf 8560027917512914272268) (lf 9740205138888510980100)) (node (lf 59926403915789) (lf 109960827043856) (lf 891813888537444408) (lf 59926403915789)) (node (lf 12322920488879339913230) (lf 119852807913516) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 1004410480183771174) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187983) (lf 3539321) (lf 738671709997269012) (lf 1187983)) (node (lf 101167217918116) (lf 927841584031383576) (lf 118761349546066) (lf 101167217918116)) (node (lf 135804116066455) (lf 9298059838636526469184) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515448) (lf 945863686705791044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 1116999920441557020) (lf 945837293393559572) (lf 1269787)) (node (lf 8389091381) (lf 981870486714220572) (lf 8389091381) (lf 8389091381)) (node (lf 1826911) (lf 1004393985495842824) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 14496399455) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335431) (lf 3260711) (lf 7748515291257270468616) (lf 1335431)) (node (lf 417827) (lf 927851487487967304) (lf 8117450191423830261802) (lf 417827)) (node (lf 13490512069) (lf 16107044948) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 1004423673115541524) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033517067) (lf 3359067) (lf 765688910251900940) (lf 5033517067)) (node (lf 16174817455) (lf 963849490866536464) (lf 8117459212916736180292) (lf 16174817455)) (node (lf 1843345) (lf 7084387492795500675124) (lf 1843345) (lf 1843345)) (node (lf 2105585) (lf 860285396771553322) (lf 2105585) (lf 2105585))) (node (node (lf 10403094675) (lf 878287698908119056) (lf 972870987932844052) (lf 10403094675)) (node (lf 135801968418983) (lf 1135030259721961496) (lf 127551134335080) (lf 135801968418983)) (node (lf 1794139) (lf 9298086864632337252424) (lf 1794139) (lf 1794139)) (node (lf 1153058409375531192) (lf 122608700784708) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1286173) (lf 13423108168) (lf 7231889378995314442276) (lf 1286173)) (node (lf 11658900736126495391772) (lf 12885426220) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 15101305049) (lf 990866691188293640) (lf 15101305049) (lf 15101305049)) (node (lf 8658034785) (lf 127551134302303) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 8560235080896750436360) (lf 2483200005)) (node (lf 1368103) (lf 119859854393428) (lf 7305793456577180106802) (lf 1368103)) (node (lf 14564270217) (lf 900815587817930796) (lf 14564270217) (lf 14564270217)) (node (lf 1925227) (lf 1004400584444756004) (lf 1925227) (lf 1925227))) (node (node (lf 9887652990688889487364) (lf 3228003) (lf 7453367388276404027404) (lf 9887652990688889487364)) (node (lf 102816485367955) (lf 12080021528) (lf 1044953873959944260) (lf 102816485367955)) (node (lf 1089990970954113218) (lf 8265069185507607035956) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867061) (lf 891817741525762098) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371454885892) (lf 1335320) (lf 7305739396888977145876) (lf 83418980840616371454885892)) (node (lf 66524279119897) (lf 837755296490553372) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 9298140911126400680014) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 108859436556358) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 16912449571) (lf 8117396144929766834212) (lf 8117288054694580748428)) (node (lf 17248559265) (lf 100067638165556) (lf 17248559265) (lf 17248559265)) (node (lf 1925349) (lf 1004393985764278284) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 6124985639985762959368) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 7231790286609372577804) (lf 4764917767)) (node (lf 129205167055019) (lf 1117024662070427760) (lf 1044953872751984690) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 1008908577555300396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314407980) (lf 1004423674189283364) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11745239183) (lf 3441009) (lf 118756651991052) (lf 11745239183)) (node (lf 64324987412501) (lf 113254932512792) (lf 118760544305222) (lf 64324987412501)) (node (lf 12544200348022960848916) (lf 963870381587464246) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986667575) (lf 1004411580903374904) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 10469269532) (lf 7748524305053594992660) (lf 5838921751)) (node (lf 3959775259) (lf 7084387479601361141788) (lf 3959775259) (lf 3959775259)) (node (lf 12839492374438441861204) (lf 9298167939321234718810) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140754468946140) (lf 111058459811914) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1319055) (lf 1116999921649516590) (lf 990910676283916324) (lf 1319055)) (node (lf 11953940565910645915652) (lf 131953610063926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 118756651819020) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 7231862342004387381256) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 90119) (lf 3473695) (lf 801715507710803976) (lf 90119)) (node (lf 4362346513) (lf 1135014320695902262) (lf 118758396756006) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 119860189937736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257863) (lf 882786897200971796) (lf 15638257863) (lf 15638257863))) (node (node (lf 79174032212100) (lf 3490127) (lf 7231871351402665394188) (lf 79174032212100)) (node (lf 11142328850567594819598) (lf 131951059927056) (lf 8117513249515194957880) (lf 11142328850567594819598)) (node (lf 16040714383) (lf 1008923970718318636) (lf 16040714383) (lf 16040714383)) (node (lf 70926084186217) (lf 1004413778718703654) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187981) (lf 3391869) (lf 6789149498030877360148) (lf 1187981)) (node (lf 101167217803412) (lf 105558753935384) (lf 990907374527807570) (lf 101167217803412)) (node (lf 9076798002144061472918) (lf 1008911876090396736) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456473) (lf 122610043617348) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107127827) (lf 548908) (lf 118757188861972) (lf 6107127827)) (node (lf 4362510381) (lf 8265123215508996046876) (lf 4362510381) (lf 4362510381)) (node (lf 778319) (lf 882810539452432392) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 1044956072647655516) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3195179) (lf 882780301003620360) (lf 1597579)) (node (lf 1466531) (lf 1008916280780783688) (lf 8560181056392919564330) (lf 1466531)) (node (lf 14564270279) (lf 131955757547606) (lf 14564270279) (lf 14564270279)) (node (lf 13282196222757368004680) (lf 81371108990996) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13624254603) (lf 3277149) (lf 8117369110137863028748) (lf 13624254603)) (node (lf 16107552912) (lf 1134986279256752144) (lf 7748542345840383574084) (lf 16107552912)) (node (lf 16175079569) (lf 9297996781644673400884) (lf 16175079569) (lf 16175079569)) (node (lf 7852679251) (lf 1004410480452206634) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 878301992559493136) (lf 765693308298412052) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 102265050841116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 8043744296414825070664) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 945864779774967878) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946329101) (lf 1597524) (lf 8117333094534983532580) (lf 1946329101)) (node (lf 532543) (lf 14362001452) (lf 532543) (lf 532543)) (node (lf 9445746397716005191840) (lf 105012488142856) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8657838145) (lf 5460866824533992112136) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 118756383490056) (lf 10000343173)) (node (lf 127005875364007) (lf 138551552344148) (lf 8117450195821876772914) (lf 127005875364007)) (node (lf 1663051) (lf 864790088797028396) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 882795693293994020) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537246859) (lf 3178857) (lf 8560172032700990390284) (lf 10537246859)) (node (lf 8929043885775664726162) (lf 13422362648) (lf 990899677409542212) (lf 8929043885775664726162)) (node (lf 8929206034056095482002) (lf 1008905279020630068) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389300) (lf 122610043469874) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 810733704834072708) (lf 107214866432024) (lf 8117396136133673811988) (lf 810733704834072708)) (node (lf 136902151184567) (lf 981870486713892892) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 1135024762163740756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 118760813355082) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489035404) (lf 107214597963820) (lf 7748515306650433257508) (lf 990879889489035404)) (node (lf 581699) (lf 113261777895476) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 860285394758287372) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 7231790284410349322248) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 8117234002149041668108) (lf 11208302727)) (node (lf 1053944579064422562) (lf 9663873040) (lf 990889781804892210) (lf 1053944579064422562)) (node (lf 14832722117) (lf 1008911876090232876) (lf 14832722117) (lf 14832722117)) (node (lf 7584211051) (lf 105014367191076) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892968591) (lf 3539313) (lf 1044912086612508684) (lf 13892968591)) (node (lf 31339638464533) (lf 136347495268376) (lf 1044943972986585158) (lf 31339638464533)) (node (lf 12617996332616565440534) (lf 900822185693216826) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130743) (lf 118760075100216) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 878297595318222876) (lf 891794097328144404) (lf 14429642887)) (node (lf 138001260109979) (lf 9150422815860589019164) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839492374438441811996) (lf 9298276029010826690656) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056887) (lf 1004423677276291154) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 107214463991860) (lf 8560280132286187012132) (lf 1269903)) (node (lf 1026930679425286276) (lf 109963645616186) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 1004423672578670604) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 738665112927502344) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 7453313342881852227592) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 963877535123947578) (lf 801734199408476202) (lf 12953329821)) (node (lf 1646665) (lf 138551887888456) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 909832138022010900) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960827576454) (lf 3277139) (lf 6789167508031340363788) (lf 109960827576454)) (node (lf 11745419407) (lf 864770297587662864) (lf 118759604715576) (lf 11745419407)) (node (lf 1974479) (lf 1135030259721961516) (lf 1974479) (lf 1974479)) (node (lf 1657395039200723048) (lf 990883183862710310) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1319057) (lf 3408255) (lf 8560036929110215540756) (lf 1319057)) (node (lf 93696104730989123407855638) (lf 109956800512024) (lf 120960775454812) (lf 93696104730989123407855638)) (node (lf 136903762043081) (lf 9150593972437638709312) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956185273) (lf 1044942878508122180) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550643867) (lf 12080930868) (lf 1044916484659019796) (lf 12550643867)) (node (lf 8389140525) (lf 9150593952646429409308) (lf 8389140525) (lf 8389140525)) (node (lf 1827023) (lf 1004411577682149384) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 122610311331932) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3457327) (lf 972886380290555912) (lf 1089541)) (node (lf 10773348927598900822020) (lf 113262784577614) (lf 118758665191466) (lf 10773348927598900822020)) (node (lf 119310502125705) (lf 136354072559706) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835899593) (lf 122605479559188) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624500363) (lf 3375457) (lf 7231952416195958210572) (lf 13624500363)) (node (lf 63225610018867) (lf 10469212184) (lf 909834884116725828) (lf 63225610018867)) (node (lf 63227757764691) (lf 8265006135112823734324) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880243) (lf 122610043404330) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 107212048072720) (lf 7453286327881157722132) (lf 1220629)) (node (lf 35737953558581) (lf 10469670940) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439179) (lf 9150666034429723279432) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266875) (lf 990900782491205702) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127537679366701088780) (lf 15033720928) (lf 6789203550022498926628) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 16643981356) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 122604674252808) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 7231754255613330292744) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 1044909887589253128) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1117010368419266646) (lf 972886383109128242) (lf 1035927981061849222)) (node (lf 12175328519692063694914) (lf 963869282075574316) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250187) (lf 1004411579561197604) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 3342697) (lf 891789699281633292) (lf 1171471)) (node (lf 3825639475) (lf 15033171992) (lf 107759925035076) (lf 3825639475)) (node (lf 64327135158341) (lf 9298140896832749518900) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187076642734132) (lf 105015306715186) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 810733704834072708) (lf 13086916632) (lf 7305793440084505690132) (lf 810733704834072708)) (node (lf 1116998273120780468) (lf 6715425576528734748700) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332555816989) (lf 1117015860944044116) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889492573) (lf 990902975072010314) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 221207) (lf 136352529055788) (lf 882795694703280164) (lf 221207)) (node (lf 1630403) (lf 131953475846196) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 882782499154460684) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 972858892499451912) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 6125057699778824273932) (lf 11208417415)) (node (lf 3020251173) (lf 85771570872336) (lf 97864320385074) (lf 3020251173)) (node (lf 1613965) (lf 927851479636181036) (lf 1613965) (lf 1613965)) (node (lf 16175194347) (lf 122606553301028) (lf 16175194347) (lf 16175194347))) (node (node (lf 18143082815497) (lf 3309941) (lf 6567779561946705330196) (lf 18143082815497)) (node (lf 7852171301) (lf 864790088797028376) (lf 118760812740682) (lf 7852171301)) (node (lf 135804250415315) (lf 1008908577555513402) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 122607895412792) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301641) (lf 900809546141335580) (lf 8117477200926966628372) (lf 31337759301641)) (node (lf 1126004372998078618) (lf 8265006121918684200988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353243) (lf 860264503768612872) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 115455969452114) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 1080971125033140276) (lf 1044925281288912932) (lf 1564823)) (node (lf 47834057990151) (lf 136351925076026) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241477) (lf 76973062479884) (lf 15638241477) (lf 15638241477)) (node (lf 3227925) (lf 6789167505832317108232) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 8560117987306438590472) (lf 1335429)) (node (lf 1008911880453062800) (lf 1116999922454822970) (lf 7305793452179133595690) (lf 1008911880453062800)) (node (lf 57729259970569) (lf 136353267253326) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1004418175557320724) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3424599) (lf 972870987395973132) (lf 5033271307)) (node (lf 131403384971407) (lf 1134986279256424464) (lf 101162855268408) (lf 131403384971407)) (node (lf 1843401) (lf 6863008549512073887796) (lf 1843401) (lf 1843401)) (node (lf 1974511) (lf 122606687453222) (lf 1974511) (lf 1974511))) (node (node (lf 5570207763) (lf 117660831105059) (lf 6789167512429386874900) (lf 5570207763)) (node (lf 135802102669491) (lf 138546787287064) (lf 14496465004) (lf 135802102669491)) (node (lf 136354476007638) (lf 927851480038883400) (lf 136354476007638) (lf 136354476007638)) (node (lf 1153058410315186360) (lf 107764958199876) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627467) (lf 12483584058) (lf 7305658340891777351716) (lf 12550627467)) (node (lf 8389042205) (lf 11677319212) (lf 8389042205) (lf 8389042205)) (node (lf 1585320401457348640) (lf 945830694914506760) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067569) (lf 127550597431391) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 8560199052099731406856) (lf 4630585349)) (node (lf 125356406513826) (lf 1080977173353726030) (lf 1044928579286925354) (lf 125356406513826)) (node (lf 128107668906181) (lf 138553498501216) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 860280998322323492) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 15944059559941) (lf 3490145) (lf 8560117989505461846028) (lf 15944059559941)) (node (lf 92487031319405306755432466) (lf 1008892084880637976) (lf 8560235113882099269700) (lf 92487031319405306755432466)) (node (lf 63228026183699) (lf 8043681235024925491252) (lf 63228026183699) (lf 63228026183699)) (node (lf 1126035163082014898) (lf 122606955888682) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 46732801187861) (lf 1080971122617221136) (lf 8560090972305744085012) (lf 46732801187861)) (node (lf 66524816023607) (lf 131951865233436) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 1117005965339295822) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 1044943972181205062) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 16107044931) (lf 8117369123332002562084) (lf 121506840682645)) (node (lf 1581121) (lf 113261375242286) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 738667311078342668) (lf 942147) (lf 942147)) (node (lf 17248952545) (lf 8559919828922833928200) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 6124985642184786214924) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1135026965952036954) (lf 909824989048946738) (lf 90068884478223274941366282)) (node (lf 14698537163) (lf 1008906378532012076) (lf 14698537163) (lf 14698537163)) (node (lf 62129722712109) (lf 1004418176631062564) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5301739535) (lf 3309933) (lf 945832895347048460) (lf 5301739535)) (node (lf 3557187605) (lf 98959536521240) (lf 8117513257211776352326) (lf 3557187605)) (node (lf 51132995510293) (lf 7600923349557583544374) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 97864320278578) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 123158389325848) (lf 8117450179329202356244) (lf 3691192343)) (node (lf 1531963) (lf 810733700471226396) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 8265123247394833252438) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389501021) (lf 111063493083210) (lf 8389501021) (lf 8389501021))) (node (node (lf 778255) (lf 963877534318641198) (lf 891802893958037540) (lf 778255)) (node (lf 11953940565910847266882) (lf 105565330604086) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8929278100447367282850) (lf 909832137485139980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 666607519426314248) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3162443) (lf 7305649320498383061004) (lf 1122313)) (node (lf 7315234859) (lf 98965710602256) (lf 882806689282687032) (lf 7315234859)) (node (lf 1695823) (lf 1117002666804314156) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 860288695038050342) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971768328) (lf 3424633) (lf 7748371182666264117268) (lf 1224996691971768328)) (node (lf 101716973740181) (lf 981883680853491736) (lf 1044946172009840714) (lf 101716973740181)) (node (lf 135804250415255) (lf 9298167921729048674362) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440295481) (lf 1004411581708681284) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330428900450345598996) (lf 963877533110681628) (lf 972892978165727252) (lf 10330428900450345598996)) (node (lf 4362559517) (lf 9150485866255372320796) (lf 4362559517) (lf 4362559517)) (node (lf 15101304989) (lf 1004384089891045384) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 120960776134748) (lf 2105595) (lf 2105595))) (node (node (lf 1318945) (lf 900827140072210486) (lf 972878685722312742) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 12885590080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1004392886789505044) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 8560054936911655288840) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 972875385174114312) (lf 155653)) (node (lf 2214797329) (lf 1008913531129298998) (lf 972886382303821862) (lf 2214797329)) (node (lf 127008023109831) (lf 113263120072776) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 1004400583371014164) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205143286557491204) (lf 3342667) (lf 738667311950757900) (lf 9740205143286557491204)) (node (lf 7315234829) (lf 113259361976336) (lf 972888582535069752) (lf 7315234829)) (node (lf 13893198023) (lf 123151745450028) (lf 13893198023) (lf 13893198023)) (node (lf 8855513644349823500462) (lf 1004411579695415334) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940489) (lf 3187075) (lf 738671710534139924) (lf 9731940489)) (node (lf 101167217918100) (lf 1008906378532012056) (lf 118761349611602) (lf 101167217918100)) (node (lf 9076798002144061571270) (lf 8855365002464456196160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164280) (lf 945863680263340100) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959660571) (lf 1135014318951071772) (lf 990910675210174484) (lf 3959660571)) (node (lf 3959791645) (lf 1008892084881096732) (lf 3959791645) (lf 3959791645)) (node (lf 794719) (lf 860280996443275272) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 14967046252) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597575) (lf 3309863) (lf 972885280778911752) (lf 1597575)) (node (lf 1351843) (lf 109964249694280) (lf 8560172049193664806954) (lf 1351843)) (node (lf 119310502125765) (lf 16643981396) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807751488355205487820872) (lf 1044916484390510612) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9597722763) (lf 3391835) (lf 7231925394598193938444) (lf 9597722763)) (node (lf 16174817425) (lf 981863889644453904) (lf 8560181070686570725444) (lf 16174817425)) (node (lf 1974417) (lf 7379535397975390371892) (lf 1974417) (lf 1974417)) (node (lf 1990771) (lf 1004403883382341674) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 10939924496) (lf 8117333085738890510356) (lf 12013707411)) (node (lf 135801968320663) (lf 10469343260) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278219) (lf 981894675970031688) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 909835989198389318) (lf 2056315) (lf 2056315))) (node (node (lf 1946378261) (lf 13423370312) (lf 7305676355290286866468) (lf 1946378261)) (node (lf 11658900732827557789724) (lf 13422362668) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 123709890961569) (lf 1004423672310235144) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658034753) (lf 127558315049064) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630683653) (lf 3473719) (lf 945830696323792904) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 123158389325908) (lf 7453367409167124955186) (lf 10847144907794593103878)) (node (lf 15638012041) (lf 927837185984806956) (lf 15638012041) (lf 15638012041)) (node (lf 7315742795) (lf 860288694903832612) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652997286160605194) (lf 3260771) (lf 7748515293456293724172) (lf 9887652997286160605194)) (node (lf 133603213615283) (lf 12214255640) (lf 118760410021956) (lf 133603213615283)) (node (lf 981902380672499858) (lf 9298086853637220974644) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305913909) (lf 1004411580500721714) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980840616371656237060) (lf 1597464) (lf 7453313349478921994260) (lf 83418980840616371656237060)) (node (lf 66524816023577) (lf 864776894657429532) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191345281055680184474) (lf 9298167932724164952142) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 122608835002438) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489084564) (lf 16912769148) (lf 828752498637864996) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 102266661453876) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 860280996711710732) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 6272559592575707807752) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 7453151215494289850380) (lf 4765048839)) (node (lf 129204361715851) (lf 1135039060579942512) (lf 118759202062386) (lf 129204361715851)) (node (lf 1663173) (lf 1135009369000722476) (lf 1663173) (lf 1663173)) (node (lf 13429788191944845590572) (lf 1044940127917113380) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745222795) (lf 3457393) (lf 8560280119092047478796) (lf 11745222795)) (node (lf 3825639461) (lf 5637505048) (lf 8560280150977884684358) (lf 3825639461)) (node (lf 12544308438262509879316) (lf 9298276005921082507318) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130803) (lf 1004413779926663224) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 10940022812) (lf 972886381095862292) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 7379535384781250838556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12839366271999406669852) (lf 9298239996915272777818) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140754468946140) (lf 122609103437898) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1564833) (lf 878301994975412276) (lf 1044953871812460580) (lf 1564833)) (node (lf 15369576645) (lf 136351656640566) (lf 15369576645) (lf 15369576645)) (node (lf 7047258149) (lf 122610043158540) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 7305649318299359805448) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 801715508247674888) (lf 155655)) (node (lf 6509830161) (lf 900827140340645946) (lf 990883185271996454) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 123158724870216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 1004410478975811604) (lf 15638257831) (lf 15638257831))) (node (node (lf 900799099506311300) (lf 3539279) (lf 972868788372684812) (lf 900799099506311300)) (node (lf 11745452199) (lf 136349106503696) (lf 945857084602859576) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 1008926169741606956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 1004418176765280294) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10805715081) (lf 3416479) (lf 7231871355800711905300) (lf 10805715081)) (node (lf 1499191) (lf 1008911876090232856) (lf 1044950570056351826) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1135012667535818816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 990899682979577924) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107389979) (lf 1597484) (lf 8560280123490093989908) (lf 6107389979)) (node (lf 4362510365) (lf 8855419025868775440412) (lf 4362510365) (lf 4362510365)) (node (lf 1843423) (lf 882780300131205128) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 1044956066809110620) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3244331) (lf 882780301540491272) (lf 1335443)) (node (lf 1351717) (lf 1080973874818842696) (lf 891806191956049962) (lf 1351717)) (node (lf 15638012103) (lf 136353804124246) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803303) (lf 122605479493652) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476787339) (lf 3293533) (lf 8560090967907697573900) (lf 11476787339)) (node (lf 131954281660560) (lf 8265123208911926280208) (lf 972888583340376132) (lf 131954281660560)) (node (lf 1080987069697294480) (lf 7379562419573154644020) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7852679219) (lf 1004411579963850794) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 878304191582781456) (lf 6789203541226405904404) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 105563585773596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 8265123239698251857992) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332443) (lf 1004418178912763974) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129237020685) (lf 14362632278) (lf 8560054952304818077732) (lf 51129237020685)) (node (lf 516155) (lf 14630469676) (lf 516155) (lf 516155)) (node (lf 843877) (lf 74774039224328) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 6051162634893771505672) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074084997) (lf 3178813) (lf 118756383555592) (lf 11074084997)) (node (lf 819750800901554310) (lf 981902379597906006) (lf 8560172053591711318066) (lf 819750800901554310)) (node (lf 58829979639883) (lf 900818886352863276) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 1004410480049553444) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537279629) (lf 3211625) (lf 882782500026875916) (lf 10537279629)) (node (lf 8929061900174174208146) (lf 13825064984) (lf 990899677946413124) (lf 8929061900174174208146)) (node (lf 51132995625029) (lf 1080962874132299828) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582258228) (lf 990896933328093234) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 85771907383428) (lf 107215269134360) (lf 8560117993903508357140) (lf 85771907383428)) (node (lf 136902151184565) (lf 1008892084880769052) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810525) (lf 1008926169741606996) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 118760812568650) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270359) (lf 123156241842220) (lf 972885282657959972) (lf 270359)) (node (lf 614467) (lf 12080283700) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 801717705861644300) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 7305577260705321746440) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 8559955859918876213260) (lf 13355786375)) (node (lf 1053937981793255562) (lf 79167790186512) (lf 990889782341763122) (lf 1053937981793255562)) (node (lf 13624713357) (lf 1080969471201902636) (lf 13624713357) (lf 13624713357)) (node (lf 7584211023) (lf 90167202013220) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 1044912087149379596) (lf 7600842263877932630150)) (node (lf 64325255864357) (lf 138546786959384) (lf 108859436662854) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 9150485882748046737466) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 122610043519032) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 878300893853155356) (lf 891794097865015316) (lf 14429905047)) (node (lf 138001260044443) (lf 9297996768450533867548) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101305051) (lf 9298276037806919712880) (lf 15101305051) (lf 15101305051)) (node (lf 1056879) (lf 1044950569250971730) (lf 1056879) (lf 1056879))) (node (node (lf 1564827) (lf 963877534721294388) (lf 990882085223497764) (lf 1564827)) (node (lf 1630279) (lf 12482936890) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1044940126306500620) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 738665113464373256) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 7748461248061741924360) (lf 1106053)) (node (lf 15100813469) (lf 981891933633462330) (lf 801734199945347114) (lf 15100813469)) (node (lf 57729259987013) (lf 13825114190) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 909808494965243924) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960827576452) (lf 3424597) (lf 7231889365801174908940) (lf 109960827576452)) (node (lf 16040452263) (lf 900799095143497744) (lf 118759604781112) (lf 16040452263)) (node (lf 1695889) (lf 1135039055815114796) (lf 1695889) (lf 1695889)) (node (lf 1657395039200706664) (lf 1004423674323501094) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1204243) (lf 3441023) (lf 747678909252026388) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 1117002666804314136) (lf 120960775520348) (lf 93696104730989123407757334)) (node (lf 136904298930377) (lf 9298167925027583557696) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956054201) (lf 1044942872669577284) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698127515) (lf 13087703092) (lf 1044916485195890708) (lf 14698127515)) (node (lf 8389140509) (lf 9298167905236374257692) (lf 8389140509) (lf 8389140509)) (node (lf 1843297) (lf 909832137216704520) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 120954064461916) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3506479) (lf 8117459179931387346952) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 963883583041880142) (lf 118758665257002) (lf 88255274414894044026257412)) (node (lf 14564270277) (lf 138553095848026) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803273) (lf 860278799299035172) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 7305739392490930634764) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 85764859985944) (lf 909834884653596740) (lf 63225878437907)) (node (lf 63228026200147) (lf 8855301945472603127860) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 1004423674591936554) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 963877532305375248) (lf 7748434233061047418900) (lf 29139004497941)) (node (lf 31339772813337) (lf 117658213859356) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139091) (lf 9298276015816687157320) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 990900776048754758) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 15033983072) (lf 7231925407792333471780) (lf 86322065875085)) (node (lf 1564859) (lf 16912449580) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 666609717040283660) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 7305541231908302716936) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 1044909888126124040) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1008926176385433690) (lf 8560181060790966075442) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 1008905279020367916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 909817291058266148) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973579) (lf 3178861) (lf 891789699818504204) (lf 1140973579)) (node (lf 31339638579237) (lf 16107044888) (lf 8560199086184591867974) (lf 31339638579237)) (node (lf 46734814781461) (lf 8855446060660679245876) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 122607492759602) (lf 2023543) (lf 2023543))) (node (node (lf 98966516703364) (lf 117658683621400) (lf 7453367392674450538516) (lf 98966516703364)) (node (lf 136351858475188) (lf 6862999529118679597084) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725718605909) (lf 1135030259721961556) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 1004423676739420234) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 878301994572759086) (lf 972886382169604132) (lf 221199)) (node (lf 1663171) (lf 136351522422836) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 891817738975625228) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 8117233999950018412552) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 6272631652368769122316) (lf 13355901063)) (node (lf 24741897609229) (lf 8264843985735028801552) (lf 7748515317645549535288) (lf 24741897609229)) (node (lf 1810573) (lf 109956800512044) (lf 1810573) (lf 1810573)) (node (lf 16175194343) (lf 860280998456541222) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224988445433233416) (lf 3342709) (lf 6789140490831622602772) (lf 1224988445433233416)) (node (lf 7852171285) (lf 927840484519739416) (lf 8560280153176907939914) (lf 7852171285)) (node (lf 119311441748119) (lf 1135009369000935482) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 122607895478328) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 900827138327379996) (lf 8560199058696801173524) (lf 18143619751945)) (node (lf 1126004372998013082) (lf 9298023790048298139676) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853149) (lf 630578720997998600) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 122609640243282) (lf 974959) (lf 974959))) (node (node (lf 1826967) (lf 1135014320561684532) (lf 90167738990628) (lf 1826967)) (node (lf 98531217821735768226848834) (lf 138550948364346) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241445) (lf 76973599350796) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 7231889363602151653384) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 828737105475076104) (lf 1597573)) (node (lf 303139) (lf 1135014320964337722) (lf 7453367404769078444074) (lf 303139)) (node (lf 1477237857281687620) (lf 138552290541646) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 66528037642343) (lf 118757188689940) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885804043) (lf 3473751) (lf 8117333081340843999244) (lf 2885804043)) (node (lf 131403384938639) (lf 8265006115321614434320) (lf 7453376426261984362564) (lf 131403384938639)) (node (lf 1974473) (lf 7084369478396991160372) (lf 1974473) (lf 1974473)) (node (lf 17248952553) (lf 105014501474342) (lf 17248952553) (lf 17248952553))) (node (node (lf 3422773267) (lf 119859854393379) (lf 7231889370199221420052) (lf 3422773267)) (node (lf 101717107859607) (lf 1008926169741606936) (lf 1044956067077619804) (lf 101717107859607)) (node (lf 136354006221000) (lf 8043708267617806041160) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315055288) (lf 107759388057668) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698111115) (lf 13087752250) (lf 7453232293481722200100) (lf 14698111115)) (node (lf 8388976669) (lf 12080021548) (lf 8388976669) (lf 8388976669)) (node (lf 12987084341976450695200) (lf 118756383383560) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 127558314983528) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3309875) (lf 909801899304763400) (lf 1409392645)) (node (lf 125355399856260) (lf 1117005970372755534) (lf 93466273873962) (lf 125355399856260)) (node (lf 119310502109321) (lf 136355548954736) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117020816129425608) (lf 765702102982148132) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 24740957921293) (lf 3514795) (lf 828739304498331660) (lf 24740957921293)) (node (lf 102816619602099) (lf 1134992876326060056) (lf 945863681135755332) (lf 102816619602099)) (node (lf 102158438020456222141603906) (lf 8265042163909842763828) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867123) (lf 122606955954218) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 83417800140907063963435012) (lf 1116999919636250640) (lf 801722104780570644) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 136349911810076) (lf 66524279136281) (lf 66524279136281)) (node (lf 120410684874907) (lf 1135020364117213262) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 108864469827654) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682637) (lf 16107724912) (lf 8560090981101837107236) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 123156980039726) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942115) (lf 1004392886252634124) (lf 942115) (lf 942115)) (node (lf 17248952513) (lf 630578721870413832) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3522881) (lf 6272559594774731063308) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 1080987068958376032) (lf 972892980178993202) (lf 90068884532266470469812234)) (node (lf 13893197963) (lf 1116992771199516716) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 118758262431780) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301985295) (lf 3342701) (lf 990910674673303564) (lf 5301985295)) (node (lf 7852171315) (lf 100059182366744) (lf 8560235114981610897478) (lf 7852171315)) (node (lf 64327672045589) (lf 8265006136212335362102) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 122607492825138) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 131954482479128) (lf 8560172037099036901396) (lf 5838675991)) (node (lf 3959840811) (lf 8264952078723155656732) (lf 3959840811) (lf 3959840811)) (node (lf 53332555767837) (lf 9298140915524447191126) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 111057922941002) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86441664369572614215221262) (lf 981891932828155950) (lf 972892979239469092) (lf 86441664369572614215221262)) (node (lf 11953868501719538221060) (lf 109963377180726) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1876069) (lf 909804096918732812) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 6272631650169745866760) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271623) (lf 3195211) (lf 7748371178268217606156) (lf 13745036271623)) (node (lf 59926403964941) (lf 100065222246416) (lf 882806689819557944) (lf 59926403964941)) (node (lf 61028197556295) (lf 1135017065582231596) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 1004403883113906214) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956877) (lf 3449251) (lf 972867689397911572) (lf 9731956877)) (node (lf 99517816152213) (lf 1008905279020367896) (lf 111058459918410) (lf 99517816152213)) (node (lf 135804116164807) (lf 9298276008120105762874) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621122665) (lf 909834889686761540) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428896601853558792) (lf 981891931620196380) (lf 8117513229723985657876) (lf 10330428896601853558792)) (node (lf 8389140539) (lf 9298059818845317169180) (lf 8389140539) (lf 8389140539)) (node (lf 139103322218653) (lf 860277697908342792) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 120960775348316) (lf 2105591) (lf 2105591))) (node (node (lf 2214830105) (lf 927848737836482614) (lf 828753598149492774) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 123158187999296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944167) (lf 860278798225293332) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 765686710691774472) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3359007) (lf 8117369107938839773192) (lf 286725)) (node (lf 4362346521) (lf 1080971125167358006) (lf 945847188998209574) (lf 4362346521)) (node (lf 127008023044231) (lf 13422461000) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 828743699524943892) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205143287027277828) (lf 3359055) (lf 738667312487628812) (lf 9740205143287027277828)) (node (lf 1433647) (lf 9664364560) (lf 909828287583830072) (lf 1433647)) (node (lf 16040714439) (lf 136347495596076) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 909832139229970470) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 3219847) (lf 6272640663966070390804) (lf 9731940489)) (node (lf 828761849185206420) (lf 900825483422728216) (lf 8560280157574954451026) (lf 828761849185206420)) (node (lf 8191327264458147414166) (lf 9150512907644345892928) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259417144) (lf 1004418178778546244) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107144219) (lf 360483) (lf 1044953870738718740) (lf 6107144219)) (node (lf 8389091373) (lf 1116978477548601372) (lf 8389091373) (lf 8389091373)) (node (lf 778331) (lf 860285394489851912) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 14496464991) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1204363) (lf 3326247) (lf 8117450172732132589576) (lf 1204363)) (node (lf 1368227) (lf 963880284506996808) (lf 882798992701292586) (lf 1368227)) (node (lf 128106595147973) (lf 16912449620) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044900) (lf 1044957719029415956) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3178845) (lf 7453286323483111211020) (lf 10403029131)) (node (lf 12886327440) (lf 1008885487811330064) (lf 891820485607211076) (lf 12886327440)) (node (lf 16175079625) (lf 837768492375031860) (lf 16175079625) (lf 16175079625)) (node (lf 7986913395) (lf 882810541734133802) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 13087408144) (lf 8560054943508725055508) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 98966515908636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978123) (lf 1117002666804412488) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615731) (lf 909835982755938374) (lf 8389615731) (lf 8389615731))) (node (node (lf 2214830101) (lf 13825761358) (lf 7748398213060121411620) (lf 2214830101)) (node (lf 11658900736126092673052) (lf 13825065004) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15101272225) (lf 1044940126038065160) (lf 15101272225) (lf 15101272225)) (node (lf 8657969249) (lf 7785513055) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 990910674404868104) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 131954482479188) (lf 7748515314347014651954) (lf 10847144912192639614982)) (node (lf 128107668906121) (lf 819754091852234796) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 1004403882979688484) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652997285959254020) (lf 3309923) (lf 972885281047347212) (lf 9887652997285959254020)) (node (lf 6863008549520194945170) (lf 12482723864) (lf 118760410087492) (lf 6863008549520194945170)) (node (lf 1089988771729391762) (lf 963869282075836468) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329169461) (lf 909832140035276850) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626131) (lf 107214061027352) (lf 7748461254658811691028) (lf 99516339626131)) (node (lf 106115288719541) (lf 900805692213264412) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675162) (lf 981902372551442516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 945866978798223434) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489084556) (lf 16913031292) (lf 828752499174735908) (lf 990879889489084556)) (node (lf 1597507) (lf 105565196386356) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 765688908842614796) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 6567707497755597504520) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 7748299120674179547148) (lf 9597689991)) (node (lf 129205167022219) (lf 1135043458626453624) (lf 118759202127922) (lf 129205167022219)) (node (lf 1810635) (lf 900825483422728236) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314358828) (lf 1044925280483532836) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892706443) (lf 3482023) (lf 990868891083964428) (lf 13892706443)) (node (lf 3825639445) (lf 123151745122328) (lf 990900777458040902) (lf 3825639445)) (node (lf 1761367) (lf 7379562422871689527354) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 1004418177973239864) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 13087506460) (lf 8117459186528457113620) (lf 14429642899)) (node (lf 102816351084699) (lf 7600896313666168111132) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441861148) (lf 9298276025712291807322) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980590812) (lf 122610043732050) (lf 16980590812) (lf 16980590812))) (node (node (lf 1826977) (lf 900818892459933748) (lf 118758262538276) (lf 1826977)) (node (lf 13490495621) (lf 138550679928886) (lf 13490495621) (lf 13490495621)) (node (lf 7852630117) (lf 990896930777956364) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 972867688592605192) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 7231952413996934955016) (lf 155659)) (node (lf 6510092321) (lf 927848738104918074) (lf 7231925411090868355114) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 131954818023496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 891817739512496148) (lf 16040911047) (lf 16040911047))) (node (node (lf 900799099506311300) (lf 3162451) (lf 747674511205515276) (lf 900799099506311300)) (node (lf 11745452175) (lf 138548129792016) (lf 990910677626093624) (lf 11745452175)) (node (lf 1695945) (lf 1135026961187029036) (lf 1695945) (lf 1695945)) (node (lf 1657386792662171752) (lf 122610043371558) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10805715081) (lf 3359103) (lf 7453232284685629177876) (lf 10805715081)) (node (lf 31339772796967) (lf 1080969471201902616) (lf 115456506429522) (lf 31339772796967)) (node (lf 123709622509769) (lf 8265123235300205346880) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775325369) (lf 990899676537126980) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537361555) (lf 11678277678) (lf 990873289130475540) (lf 10537361555)) (node (lf 8389140533) (lf 9150566931048665137180) (lf 8389140533) (lf 8389140533)) (node (lf 1827035) (lf 1004410478170505224) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 120959097733212) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597587) (lf 3309867) (lf 7453376393276635529224) (lf 1597587)) (node (lf 10773348927599370608674) (lf 1117002671837872200) (lf 990910676686569514) (lf 10773348927599370608674)) (node (lf 13490512009) (lf 138552827412566) (lf 13490512009) (lf 13490512009)) (node (lf 136904835915977) (lf 81371645599764) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3342685) (lf 801717706734059532) (lf 11476885643)) (node (lf 16107700368) (lf 9298140877041540218896) (lf 8117477227315245695044) (lf 16107700368)) (node (lf 1728595) (lf 7600923348458071916596) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 909832139498405930) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 900827137522073616) (lf 7231925398996240449556) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 109961632350236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 9150593976835685220424) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332411) (lf 118760544133190) (lf 8255332411) (lf 8255332411))) (node (node (lf 6241361941) (lf 14362894422) (lf 765702103854563364) (lf 6241361941)) (node (lf 516151) (lf 15033172012) (lf 516151) (lf 516151)) (node (lf 876645) (lf 122604674187272) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 6272523563778688778248) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3277117) (lf 8560280116893024223240) (lf 13221568645)) (node (lf 1035927981531652258) (lf 1008923977362178134) (lf 882803390747803698) (lf 1035927981531652258)) (node (lf 50033081278475) (lf 927840484519739436) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 891817740586237988) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 3228009) (lf 882782500563746828) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 688152) (lf 1044942872938086468) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 1135006070466052148) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434528969722038816768052) (lf 1004423675128807474) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 98966516703378) (lf 109964249595928) (lf 828743702544842772) (lf 98966516703378)) (node (lf 105565532897460) (lf 1080949679992438812) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332555817045) (lf 1135026961187029076) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732019293) (lf 122610043666506) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270351) (lf 123158389325868) (lf 8560172045895129923620) (lf 270351)) (node (lf 680003) (lf 119858847760436) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1004403881369075724) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 7453151213295266594824) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 666609717912698892) (lf 11208351879)) (node (lf 1053944578863022218) (lf 864770297587499024) (lf 1044932977333436466) (lf 1053944578863022218)) (node (lf 14832722061) (lf 1116998268757737516) (lf 14832722061) (lf 14832722061)) (node (lf 7584210991) (lf 122606553235492) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3228021) (lf 76973599457292) (lf 1187857)) (node (lf 64325255864341) (lf 900815587817930776) (lf 990910678834053194) (lf 64325255864341)) (node (lf 12618104422856248573974) (lf 9298059835337991585850) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 1004423675531460664) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 878301993364799516) (lf 7748542319452104507412) (lf 963870385950048390)) (node (lf 855786745484361882) (lf 7379562406379015110684) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103322218715) (lf 122605479125012) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056831) (lf 1044957723190165586) (lf 1056831) (lf 1056831))) (node (node (lf 1826971) (lf 981891933230809140) (lf 990882085760368676) (lf 1826971)) (node (lf 47834058006599) (lf 123157785346106) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 1044912086343999500) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 6789149491433807593480) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 972878683709046792) (lf 1138821)) (node (lf 12953329809) (lf 1008913531397734458) (lf 972878685990748202) (lf 12953329809)) (node (lf 40136939708425) (lf 123159127523406) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1004413777510744084) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3359063) (lf 7305676342096147333132) (lf 1138699)) (node (lf 16040452239) (lf 79170474704912) (lf 990893080339775544) (lf 16040452239)) (node (lf 16175079631) (lf 1135043453861691436) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 1044940128051331110) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812111379) (lf 3506559) (lf 747678909788897300) (lf 1812111379)) (node (lf 101717107957927) (lf 1117005965339246616) (lf 127557845221480) (lf 101717107957927)) (node (lf 1117015867454570696) (lf 9150666030031676768320) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136904835801273) (lf 1044957722250641476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550627475) (lf 12215148598) (lf 81371645968404) (lf 12550627475)) (node (lf 3557138461) (lf 9298239962830412316700) (lf 3557138461) (lf 3557138461)) (node (lf 70925010313249) (lf 909801897895477256) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445859000902036996286) (lf 122610311397468) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 891787500258377736) (lf 1409359877)) (node (lf 125906229436549) (lf 981897981551394894) (lf 990885383758381098) (lf 125906229436549)) (node (lf 15638012101) (lf 131956428636256) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 747687704472633380) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3440993) (lf 972878683977482252) (lf 1155085)) (node (lf 92487031319406406334308386) (lf 864776894657298456) (lf 972892981386952772) (lf 92487031319406406334308386)) (node (lf 50033483997203) (lf 9298023803242437673012) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315699) (lf 1044940128319766570) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190542357) (lf 981891930814890000) (lf 972875385979420692) (lf 46731190542357)) (node (lf 66524279136309) (lf 119857237147676) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 981897974504915022) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 1004423676470984774) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230805) (lf 16107044899) (lf 7305712384087305895972) (lf 121506572230805)) (node (lf 1564855) (lf 98967723868206) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 1004384090159480844) (lf 942187) (lf 942187)) (node (lf 17249018081) (lf 972854494452875272) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 74774576201736) (lf 11074183301)) (node (lf 1400875) (lf 1080983770423492698) (lf 891810590002561074) (lf 1400875)) (node (lf 12175328513094792527882) (lf 1135006070465789996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 1004413778584485924) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973575) (lf 3244397) (lf 909804098328018956) (lf 1140973575)) (node (lf 64325255864371) (lf 16643981336) (lf 909835984165224518) (lf 64325255864371)) (node (lf 64327135158293) (lf 9298167918430513791028) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 97864320016434) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237015) (lf 117660831105048) (lf 7748515297854340235284) (lf 1237015)) (node (lf 136352328261814) (lf 7084360458003596869660) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398294557) (lf 1117024657037197396) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389566573) (lf 1044946177043005514) (lf 8389566573) (lf 8389566573))) (node (node (lf 188431) (lf 927848737299611694) (lf 8560181053094384680996) (lf 188431)) (node (lf 1728707) (lf 138550545711156) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 891789698409218060) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 8559955857719852957704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3375433) (lf 6789140486433576091660) (lf 13356032135)) (node (lf 59926403964965) (lf 9297861653864642740240) (lf 972885284000137272) (lf 59926403964965)) (node (lf 14832672909) (lf 1008916274136809516) (lf 14832672909) (lf 14832672909)) (node (lf 16175194319) (lf 860285396503117862) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971784716) (lf 3252619) (lf 7231862348601457147924) (lf 1224996691971784716)) (node (lf 64324987297813) (lf 98961684070424) (lf 990902975944425546) (lf 64324987297813)) (node (lf 135804250415303) (lf 8265123232001670463546) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 891820491177246788) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 927848736091652124) (lf 909808495837659156) (lf 31337759285257)) (node (lf 4362559541) (lf 8043681221830785957916) (lf 4362559541) (lf 4362559541)) (node (lf 139103053766813) (lf 1004379691844468744) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 115456506323026) (lf 909407) (lf 909407))) (node (node (lf 1826959) (lf 878304194132918326) (lf 765703203366191142) (lf 1826959)) (node (lf 98530627489893313900199942) (lf 109964048269376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369543845) (lf 122604942688268) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 7305676339897124077576) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 828737106011947016) (lf 1138823)) (node (lf 319523) (lf 900825489529700416) (lf 7748515309948968140842) (lf 319523)) (node (lf 1477237857281687560) (lf 14362001492) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 66527500755017) (lf 122610043224084) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2885902347) (lf 3490135) (lf 8560054939110678544396) (lf 2885902347)) (node (lf 8781505959233624260750) (lf 900799095949033488) (lf 7748524331441874059332) (lf 8781505959233624260750)) (node (lf 1646737) (lf 8264961099116549947444) (lf 1646737) (lf 1646737)) (node (lf 17248952553) (lf 91267250511910) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570453523) (lf 136352529055779) (lf 7305676346494193844244) (lf 5570453523)) (node (lf 135802102669479) (lf 1135026961187029016) (lf 1044956067614490716) (lf 135802102669479)) (node (lf 1117015867454570696) (lf 8265069196502723313736) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531562716496056) (lf 122608700719172) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14698373275) (lf 12886237248) (lf 972868789983297572) (lf 14698373275)) (node (lf 11658630516849915559964) (lf 12214255660) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 12987084341976450695200) (lf 122610043125768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 127551134302271) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483134469) (lf 3326259) (lf 972892977360420872) (lf 2483134469)) (node (lf 1026919682161262724) (lf 1135020368882270286) (lf 972878686527619122) (lf 1026919682161262724)) (node (lf 128106595131529) (lf 138554572243056) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465800) (lf 1004396186398179364) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 828739305035202572) (lf 80999653353768227677749252)) (node (lf 100617462112403) (lf 360472) (lf 945863681672626244) (lf 100617462112403)) (node (lf 102158438002440724053245970) (lf 8855337974269622157364) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415221) (lf 882810542271004722) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 83418980840616371656237074) (lf 1135014318145765392) (lf 801722105317441556) (lf 83418980840616371656237074)) (node (lf 35737953542169) (lf 138548935098396) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003407855771) (lf 8265105228598277226574) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 108858899685446) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572181645) (lf 16644333688) (lf 801730901410463780) (lf 121506572181645)) (node (lf 12953526433) (lf 131953073193006) (lf 12953526433) (lf 12953526433)) (node (lf 106994141370981130044981282) (lf 860278797688422412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248821441) (lf 630578722407284744) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 6567707499954620760076) (lf 2617319431)) (node (lf 90068884532267569981440010) (lf 1117015865977405536) (lf 945853785531105330) (lf 90068884532267569981440010)) (node (lf 15772377291) (lf 1135007169977434156) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314408036) (lf 122610043355172) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3285391) (lf 1044953870201847820) (lf 9731956875)) (node (lf 29140480991253) (lf 105557411594264) (lf 1044953874094161990) (lf 29140480991253)) (node (lf 64327135043605) (lf 8855301946572114755638) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896983) (lf 882806688410271800) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691175955) (lf 136352529055768) (lf 882786898073387028) (lf 3691175955)) (node (lf 3959840795) (lf 9297969746852769595420) (lf 3959840795) (lf 3959840795)) (node (lf 68725987057693) (lf 9298167937122211463254) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468946140) (lf 122609103372362) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1319067) (lf 1008913530592428078) (lf 8117513238520078680100) (lf 1319067)) (node (lf 11953940559313576148996) (lf 12214501430) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 945860934504169484) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 6567779555349635563528) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13745036271621) (lf 3244363) (lf 972867688861040652) (lf 13745036271621)) (node (lf 3020201997) (lf 102264245534736) (lf 7748524324844804292664) (lf 3020201997)) (node (lf 43435743043599) (lf 113255335444524) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 882810541465698342) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956873) (lf 3473785) (lf 8117306064141126238228) (lf 9731956873)) (node (lf 101716973625493) (lf 1080962874132037656) (lf 990910679370924114) (lf 101716973625493)) (node (lf 118211661586583) (lf 7600959383852160712768) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077753) (lf 909834883244310596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345598984) (lf 1008913529384468508) (lf 8560235087493820203028) (lf 10330428900450345598984)) (node (lf 3959857197) (lf 7896134290838605381660) (lf 3959857197) (lf 3959857197)) (node (lf 16980353181) (lf 738665112055087112) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 122610312216668) (lf 2105583) (lf 2105583))) (node (node (lf 2214830097) (lf 107214598209590) (lf 7748515307749944885286) (lf 2214830097)) (node (lf 118211393167559) (lf 131954281152576) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986815079) (lf 1004393986301149204) (lf 7986815079) (lf 7986815079)) (node (lf 3473689) (lf 6789203534629336137736) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p37749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4ca0288110f8a20dc15c830d024e4a2446083cf0b82191c2df860304a647eaa02c21d2809502610e803f050608d29f6c8170f9e23c49f654078b92171c17b82e1229248fc02581250061500ea0091c1008e0f2410e92950bba500c025914905ee4ec443487d3103208caa01d4012382011c10e846d252a17742e485c70062500c43487d3103208cc17b82e12292049491f540387924ec41f1914909a6049c944540188da01349f7c11101154d96083808a88db4a4c9f7921708da01b4940860100d647ec034806700ba008400a8eeb1dda4d94a0091c0a6cb09ec3238003043e4a542ee85c90b8a0bcc11788110f8a20744148837048e09749b2830d06b60b3c91f53ef80d647ec10f92950bba500c8e082f325264fbca02c281045d500e236806900ce00547758eed280317dc93b8041008a42dc8a4810527fb03440da81b903f111b603591fb0bba17242e1846d046249dc9fe921704da0a1c0369281082a01ac8fd821f0c020f2c02e83df10c24ffe3e2881d04894f362ee93cd25254ff6236806b23f608c493b92930c8e01b4940841507964a542ee827b27994fee1ef866527f321949fbc8f711ad4fce14380ef0d0e0aaa118c21f0bba17dc8e08231252511b6036928100ba00849f9927708da4fd62fb91c088db008402e806d25024fcc93b929310221f144608829103a01ac8fd821f0c020f2c94a85dd0b921714123830d27de485c32382770b7e1ab491f82cf06b6097404c80a3216e11b494253f390321f4c43488110f8a21b430083cb252a17742e385c5082a0fec1f084e709a64fc62639288a7df170c2e4806d2502180403591fb10221f1440e805d043e0914143826ca7db0bcc9f5c7570da14fa640c87d310d20f7a9e7d3cf10514f9e8e08281252508c61408230a7cb09dc8d946bf88261afa9f1c8690fa620648d953e188f61214940860100c20fe29efc04927694f6e3e788f10da14f5e10e85dd05e608d29d0c6f502da0caa35fc6bf250a02cc0559217216e4e849e4c27d25254e8635f928527ae21a43e988190bba4f2235fd3db079217742e080970056007c9d0886110ca21a43e287cb0fa621ec46088d710324f7c94885f523824a4c94a821d27861914332823508ae1afc23d85bf081a0fc494053df803e005c20d901727bb044404753db808200ec9ed53a1a7424a529ecc81123654e861e485dd07c617140158027276213642699149251e4a2426493d92502105c9d093dba02e4edc85b53d98056171401384c9033a131c2e0801f002e3bac776840d09fe039c0fc81bb02994e8629183c9012e105420b9291202e4ef42fa80ef23824a4c9e1864501864e8422c53d7879217742e2802b004e02ac85b804107c64a5426c84d3251e4f5694493d38a6613229e8c87b279f241443053c5803e005c2fa92910bee49dc9e7841b27894f3e94986470bee49dc1e49295279b0f7c43293cb8f96235c9b453c9815642dc02080b3242e08842e0802b003e08c48e085f52522105494093c7890a10329e2c08f202d4f0e13b8283242e02a485b53c1a52619141e685f723824a542ee85c5012e00ac0138473216e0a0c238928f0eaa4e5446a87c510f611642918525277f132494453bd803e005c04753bb90f6241440853b98082088413a85f104614ede00f8017276b041c04653b387924ec48a48027002e0f6c1ef84d900824a3c85b81bf02994ec62f6804509be0f8a9d7c6b70e8e0b329d6c4d70236050a9d5c5ef05ee08d29d4c6f502da14229d3c20303ba1674403891111654e960a193a3902e1fd646f87f4a74321ec48287dea73f1c1c9cec801117a24029cdc447012505562fa823a829f055400c814e812b02a40684093812a00540495399888218dc333c70b0e221e5a331c60d063a01cc12945af8cce16bc3315397a716052a9cac6450cc94e4e1e8843b07d5209e0038005104d4e46054938f851a09b29c6c14b004e4e2c08480d0a717048c09081f8a6f3180c9bc862b26eb4dd440e53898b261a0c246476984f646aa3b3c7670ef61da29c3c48f1599209e35682b88faf1f5c4135385904a21ce4588872a6af4d5c41453838ef21a4c4879381922223829bfc90510f54df63e2886ca6f704940a85379800e00043018244a6cb001c00282dd26c94dde4369375920a232a9b9c9051051224e3e78892a6e318041fc536f8c564db63e488cca6d7049c0a653698eae19929b3c02702994d961ae86ad057520ee3e7883a90df1f244375363844a0bfc11c53618bea08f29afc3d107d54d76216863aa6b7220c41753598cca21ec9abc90511a9207e483881ea6ab1a8431d5353844a08e2441c7d311054d463d08702847b089411e534f920a20729a6c8f7105909061128240a697180c3155349824e054a9a3c0fb268b22e49a1c8e70fd505a60b3816b006105960b4816500614d0639d81950a8d4cfe06c80f8a67b01dc129533b815a0a3c138533985f64cde09282caa66b103c2478410a66707840f481c6a663178437f86c8a65f1e0c3c0932d836e06ec0fc532b83c607ac0e351c3a5320bcc8e1532989b213349465033882a106c81951b3843a08c2169d1b305d20b4c17291bea64f1e0c3bd819306e546ce99382dd05e646ca993d1c705b24902992c05102a541669929327006a00e482c5327a64a3f0401f8faaa64b00dc01e80431f59) (ReplayFast.packedGroup 6 0xed43a286730f2d1f662c783b50e8e1e5a0e5c6b902620b2a0e4c1c903be072a3e9c5bf280e19923e7c2e309be04640a147cb8bca08ca3e4c60500ca0fea3e2d1b30e47020c2dec8130b77241c3ec4237820e111404740978bba025c94885f523824a4c94a85f324ee011c11b84ff843a13f61798281046908de40c87d310d220543e588d7012e4a442f99277079217d48e08047252a4a4c2ee875705020f8c33284ff0c8a4a12118d1c102970bcc94a40978bba17242e29295012e405c27e814b250a0f3411b91c1043a16f48fd860300be08c493b841b0b761f1440e8247061a1c8c11982d105ee0b848a49337247d1c8e20d83cd27d108c604b9017046e470427e814b250a4a542ee92930c8a08c48d993cb10290e861ad83bb074108c69498097202e16f48fd805f0c0608dc8e0821d09fa17242e182772786485c118826d10220a1c9ff45bd812e405c11b91c109fa177494985bd236620543e588d702964a1494a8757272916f62e485c304ee4f0c9c792168b7708744088861119608cc1f086c50c5508de04b901709fa052c94283cd0bba17dc93b929308360f7c43088630f8a1f2440e88c10fb2233411b85bb0b7a47ec3918829250218043e793ec9053171c2e0807726691f3e2e485c30b8208841119217247e0a3413582bd049d1c8e94a85c70b8a1aaca0093f08b7b087c301805f048a020c9f986288b77025c80b85f724ee106c27e814b250a0f342ee92930c8a16ec9fd92930b9208e4029940c846f4a4c94a87570e4617142e49295012e405c27e814b250a0f342fb92770836177494983df10c21f1444784e7105208dc165816d1dd61bd41968eed0a1601dc32285c127f608e41288053051a42dc9e49216846f4a5404b901709fa052c94283cd0bee49dc20d85dd25260f7c43087c5111e139c391882910ce1f3c478881d0c8a17242e385c305a208dc17e91490eae137c9fd86d104f60a142da85bd242e42dc054826d272200c414391fb00ba0912414c115280204c494484d3097d1c8e04b90170bee49dc20d84fd02964a141e685dd25260f7c43087c511824a542e485c11dd648fc9d082230d5a4fb4300860325024cf48fd471f8e7a1e5a35fc7230efa1c7a2ddd2930eae4a5227ec03b00724fd493b414b82960f2427e414b829613f6232927688db4fdc40a414b88da025c80b85c70b86106c27e88610f8a21b40a593e108c5052e233929509fe025c80b841b09fa21943e588a902964524291928f252a4a4c3aa8569035a11a485b414b8a46119c947929509fe025c80b841b09fa219c3e788f110ca1f2c45488610f8a223c1ec861b0bf2052c08a9401024e1304944414ba52a177402b92930eaa15a42dd81a3029516ee16882fd0da21ab491f44ff89be13642699149251e4a2409393be89fb17741ef446d812e405c94a85dd08da49dc20d93b3252621943e588d7015642dc059921727924a5432393cc88db025c80b80ab216e00d4059921727920884013801f252a17742e385c10bee470494986472366204440a87c50f96230446b845d251e11b494483cf0d5616fc300928108464f1a236c5c70b8a4f4a22ec7550cc9025e94a85c90b8e17142e08eeb08da007c013809708ba16d42db85bd0d561ab4944923f0b7649dc2fb91c125264f0c35f9285016602ac90b90b7007e4f5c40887c5103a20a412e940306b647ec167830d048e01949408429081e13fc27e832c8d7f11b42dd93c124ed16ee94a845d0d564a242dd85b708da025c01385dd0b8e1714a07928f09b21afc1ed88610f8a21ec9e290b701564f54942540fa81e119c9425411a6fa2182a07c46d252a117435592890b7616dc04b80270bba171c2e286bf276621843e2887b27ab116429184c8a79b17749b453c5a52a11742dd85b708da1afc9498041050a4f329dfc5c70b8a134c9ea445da52611b404b92950bba11748e085f724ee0f2435f93b310c221943e287cb11824efc3f09285016602ac90b90b70442191c020827d018616fc0778601278a10bc94053bf8c8a11b422e91c10bee49dc1e48097003e4a542ee887b1182115c23d940b2502180420a85bf277e088490b875701521994a06c285216d502e2e385c1085e10329dfc3c9012e009c2ee85c70b8a235446b87c50f9621ec432845907b6148c26993be88bb11b430d822d0bf24f0422e540791aa2414460445d88da4f0c94a9285015642dc01f845d23f6500c41487c510224f5aa01c46d250a02cc90b86472786087404b801f0b92170412d828704a1117623680ab216e00fc05992170c8e186c11685f92786087400f85dd0b8e170430191b310221f1446085bf07964a04214845d08194fb61e686450b7d11b694a846d0b92171ca019277009e00c49f694018d561ab49448131247d4fb6a0091c127da4524021929508da501c10e85dd0466205c3e788f1280649dc949940508e24a3aa02c75509ba1b429f6c46d0b92171c94a94012382501ca019277009e00c408a9293043a17742e18125247e1ab4a0288110f8a20dc15d835b2816485c13893ed051a47ea9f6d29508da50048e094070b92171ca019277009e00c4092923f043a1ab42ee9293280a20443e2812725124fb4267928f11820f3c30185bf0c8a11ac942540ba802470410e929508da17242e39407280649dc0278031024a48fc35681150bba)) (q (ReplayFast.packedGroup 6 0x1f0e48287c2911f2414447477992321de2487c9130ef1232648b8778918f24543bc48c5921e1de22dfc8c50b7d230e46185be918323042df480f919216fa406c8c70b7d077640681dc9017202c0ee4809901e0772403c80903b91f5640381dc80271f5400947d18fa2004a3e6c7cd00251f1e3e380128f871f0c009549f890a118a27ec21d0bce13f21b2c3ad06c914c62c385308a5b161c29644e98b1213a2276c58909d913ae2c484ea89df162427744838b16120a22ac3cd08a911661e6845888a70f3422944c1879e1302a4ec5850b3916662c285988b3716142cd548984525222a3cc20f28f151ae1da946a87d70f441f543c587660f12a1cc787287150de1139436a85f0ed4a175425819a5092a21c3d7288508e61128238a90708342cf486d8f5621b2a07c64d281d4f0e35c93c2a7630f249d854098bd65022a05c06d28154ebe11593ae82ab08940aa47c987961f229c9c5f327254d062bb9340a6c7015c9b1429f87720a7a11dc225047512362c9848c84d308a4134426d845209b2135c22904d5150e2c7854288c70f54231533984564ce2194c3b706510cb61db832c865f0edc19744c387ae130a1b8c3b506e10dbe1da836e84a7089c129424f844e093a12ac22704a909be114826ea67708a499d42c784560b1a165c22b0595132e1eb84ca898b0f5c262424d844e0932207c3d3081d14362c8850c8a17164428545098b221422193c3b7064d0cae1db832a859f08ac16742c984560b22166c22b059909c6114827088230f4c208440d87a61032204c3d30811102e1e9840a89930f5c26445058b221412283c5910a0d16ae2c685aa8a97163c2a545478b1e151a2a2c58f0a8915262c78548a8930f4ca41543587ae50d2a0fc229283d17662ec9448847f089411f53a98b224ea20e5c22b03954e861db93a08cc7089c33153d582320ae49ea8142a93705eca4cc8b70ffb23f43fe5497808a0f82a4ac143292750041f05491908e227e45e889e908723f4421548f83260702a46c6cf29170f84a27c86911e54446888944ea9130a3c056826ca90f1fdc479548580d601dc224429d8f2e0a740fc548380ee185c208548184561cf439b82cea8ff03a4072803087c30f241f0547d803a171c11e547b8b9e009412854798b0a1eac2ce51ffa3fe135c2699158a3ff45ec26f92b6898f0f5c2635111a8f2444426f91fea8f3135c269910ca8ef089402694370b8208f2a3ac2250c1a4d8400a8252a8e7137c26b92baa8e31e8c2c4946d0962228c4528911121a22cc44c859d039a13b2a37c285036551b60c68735096214b2a35c73d06e151a613183708b4316142d043eb809e0faaa33c5910b1a145a33ac225051a094400f82688ce719d433985daa8cb22dc47dc8fd11f5518e2c282030aba16725edcbdb15920cec5624bdb868a0cf45ed5461928a0d144d04fb99f7206bc0d88faa9f733f540d58fb8a8bf183431c545d80d6012c045545b851a09aaa2cc2950d320aa29ffc5f727fd515e8c892cd09aa4c2aa2ac77d0f0a1d7a263c6b9098d5116a228ad6a8a71ebc3b054518b221bc4200850aa89f445c90384d5240551367198f7909aa3c8a263c131098d512e0288094a893173c012825286e70ed41b95447809a01ac045544598020ce45f25443824e1322a20c01d004a022aa1fc04b029a50f6010808aa87716442c6851a83370b3c018826103360dd2a1cc77f0ec950de0358252a86b163c2c884c2a867185430887968573088c15c543187ae049c263542f8e7a0dca1e2c7b3078950b61eb84c6a8571804030862b010a23443edc8b10fb54cb63c8878f265950a60258090a703089c306824e90631a4c9c08830a84f03641455425842215fca104375876a0dd2a11c3b50e7a0dd2a10c193038d507e32b80b304dd50762f1862aa8371a0433e85da87bb0f241ee54198442026412e52a1a8324b0c20c92a0a80709f4a015335a66a1122a0cc41b082e4b7aa0bd0b702ee41a2a0ac41b0bc60f82a09c041280d503e11080a304b9501e2f483e2a80717a432383c904420264020825d279e0f8a434c8b110d108fe2fb805b047d1fde45887f68473014c11c540190d61fe642987f8a7ff016c11e53f5a08241442699026a7e74fcc26e84d120894fce82084d720a14fc62e585cd0e914a262e185c50e9120b630b928890430ecc3df821907891fae3d987648dc308343d385850cde0ec406c835b116622e448888e7100e20c448787eb11ca4fb414580f701f21a4434982570c06017c04c80350c8e177c12e882f105a22c447b87d11186208400985bf048e057c37081dd0ef2060c3928374a7db19bc1d880d905114fa6337865d0d21167e2c287a70b3d13fe2f3803909fd4da62f39368a7c317ac32382210132502412d93d7a6e620429eac8370fe14f4e94787ad0f2d4f361e985930b2210429e5c70d0e261e5a9e4c0a304b520de4828836a78f089417f8057047d4f169e285ef0bd64b4a9e2d1d10bce474a9e1c13109950c4e1d783128b7716ec431486d875621b29e0c03b07bd4efe1e9807101d610429d9c91110614e3e2c2859f036622d4402c90d10094cf63499337a702221a947c7390e6e176a128c22704a14a26113933ca47f0ecc1e249078e7615dc3b248d790b622ee45e88ba919b17d443dc053047921b610783bc905301449c58030903b) (q (ReplayFast.packedGroup 6 0x2d665ac8cc107123292359c6b70d65576e06e9524abb302048125585841a036cac285a0abaf033410881c6abab017c01d80850b760f72ae9c15d0f465746104854782f61ff445b85a081c3067c3a3854681bf037c0708030ab9f1edcae455cda99e0ef2ae5c6f3065d572610a85aaaa970834aa555c7841a168218ac6e302c60c52ae2c15d0db613b2ae1c2b10611570656c865d15a956fe2af8c269093212445f55bd82ca00c415f832aab7719b43484829815208a441455b9867a056c36e8314ab6f188c61b55b5835e06c483455b39696323c2a98b50969715442af8b4aab63188c62055af82da143255ec551157956b6104817eab571b6c38155a9831e0702095c12f025607e2ad3c439009e0242ad2c1c72842064413755a38f4653ee10494faab43156422c559f876a064c0fc559d83260dd222fc19508be1522a9dc0812a75566e17e951cab3301640a85565aaca0f7aabcc193285d215642a83bc8c8355e40cf94e506e918fe31f85c10c814fa606d81ff27d2565e9a280f6aa8b1e9c1069544ab2b058c37181dd108e0c4a405c80b01ed53ce10694f301f1564e02480d0a8d316140ae94690b41562eac58199058d564602f8246ab1f02040bf558b8396562c164558d84064fa2ac5c6b70a8d4ebe3c293af06555626025808cab0f0364a588bdaab0b1204ac1c8891171560609282c6aaff05b4285557d87ae0f542a2557b83260712abcc4612aef06742a455758d8e04ec8c855738f3607fc32e80bd28552236404888caae3058c3719444aadf52bc07c556d8ffa201aab5c05101a155a606195678fca21aaab2c62b2ac74db4431556180965184018555f80965576a30808aaab71ff442b83bcaa63080c09b953128c555660cf8372a9cb09b4134865729c9555e9a9823b002e55562e1826caaa719b406d950b0901554639c826eaa9f04dc0d9554d914a22d2aa5c0db01ed552634382acaa8f53dc1f055458cda036ca155543912e550645985a0aa7f17d431e553d831e0644018553b82b605faa9cc195038d54de0fc8321053d202e9a1880aaa6b53e407c55338326508aa98d4990301547e33780d9116622e49d9934311ca4fb4a8f80f6aa5f1f9446e552d8f6254ae39e8764aa53049c0a855278dda1e5aa92c67109011ace3598796aa4719c4144552184265082a8fc27d0d21547602b8240aa3718aca8cd36d1025545e42d951591761682a89c041018d544632a8270aa1f1cec2b78764aa1b0364337942aaa1752bc07b550981b203daa83c78d053d541639e87b10af21d92a81c8531191540604080f8a9ff04cc0bc54bda97a1a42a7ec20d010253ee2d0949902fd53e63fe87e8a9ef206c43554f5810203eca79d3450b4153c60b2832ca9df037424154ed8e8e152aa75c6e302c613baa65c66d299553a600c82caa9cf171416554e5833e1522a71d09b050648caa70c06b04a1537e22d8544a9bb183412854db832a1522a6cc66d0901535e30b840ea9ab17ac141940929a711b433254cda99a1202a68c45b0edb067c3a385488d2b1e34285468f8d2a1db434754cf8fda216aa66c44b08f1532e06d8480a9934d0c07c54c78f4e19b4a5e8692a98b239434954c38cda0fbc24154c190ba23aaa5fc7c310c151c60269470a97b52cc2d054bb9002216a20fc3ef083d52e60c38729296f12c429654b5a93a52ce45d88e8a963509c07c54af910e1f9aa56c111012552ae338828aa953224c43354a7a90652969a280f8a94721a440654a180ae51c62fa8240a8db231445954698faa22caa30c06700d207e2a2dc7d110194d1e9a39482a88b0774464542b81ee1a44a13c7ef11d5505602480d1280f007c04554058bda52329fec0db01f14fee0269352a7d31e749f0c55f2939212e42588bea79304c435c82cc8dc30ed4370419b8456066a9c6c05127190a761dc829ca78301449fe53a78b0a4e9a9d5c3c927f54e4636d9470a71f1064a15537184064e3a3e2c0390f8916763d1859c97b71e6c9f449198bce501222ec5e708b9245e2c3946c922b0ee4a34491380765052488d46113812436113945a92170ec4a13490597b6511247ec3c9280d23de14193e091cf0f249e048bd8c9a4f22458c3cb26e1222e02193aa8f9708743e547cf808a1f3a11bc049046d217e1149390877b0eac1de428987620a2212ec22104b9097e110825e84b7088412d43f587960fd21fdc3cb07f50c561d78314848f087c1234245843e0912145c3b10515115e1e6845684670874119422f843a08ba11ac21d04690aee11182ba856f088c15b43df87920f7a1edc3c907b50f8e1e483e2897f0f3c25f43f787960fda1fcc3cb07f10ff61e583fc897b0f3c25e452f8b0e14ba240c58b0901202642f880890bb217c42e484b90be212a424c85f1091200e42f88028fdf217c3f741dd917a0772429c8bd11151fb645e87ec900322f4400401390a6004a428c85310a1206e429881a8fcb214c3f247dd90a61f7241fc853107d1f4645887d0915b22c445647e391621f8a472c8e711c9222647388889067239c419489591fa225244dc8fd113521e647e887891e3243448548a5921a2292462c91111891f5648887d49147244445148979222225a443c911110d2106488884091bf237c47848ab91be22aa427c8df109d22a647b88a890ff23dc43f47e191ee1f82460c9051181) (ReplayFast.packedGroup 6 0x362e0f295e1056a00e401f80471b1611cc6b94d7dabc235ca418c1e52bc238d47cc82b51c6a079441882771c8920c671a8da7106239247328f131bda21949fb8d7d07720ecc33086872c01399623988309c930ad471a8e7e906338d44188f989c8b227475b4ded856a00e472448319c6a37b415a8da7007217ac1418d7d10623d5c04d8e451022206440a937f0fc621a49fb8459018e19942ac8f8b08e23c4c724cf3907bd391615a82830bd636e601c91b2906338d46f693811d6e38d415a8da700720a0c2f58d7d236602644088819102a4dcc3f193f704b6030c33086650cde1e6c418890a9afb191c3228eb727023d5a15ac1e52bc2392415a8e451afa00d46dc4e499c8a3922727c5f710f53926b1f82b52c9a11cc7244e418c0218a271dc06b2c6d18966c580611ded0ad61da83b903ca0edc12785cb049a007c13886251c8a38ec02e8e351cca39d47278e492bc235f420c84731b720264b148e4104460f2c2fd8e6b0bbe191c13e96510d0e127433082b51f41594e6c584191ded57eeafd882f0fc657fa15ac8d50f860ad44604fa1876a2faa722cfa103c9189671a81e50c4a3e84732462583ca3e841dc81e5076e093c2fd85e31cea57846c883df10c64db4b2886870c4a1bdc722565187720ecc1544f399c6a079473a841b082e3ce26dfc6451b7d593e11994f707bd5936023803b1af9592e2e98270ac93026404d8ea727023bf2b23c8731019591601d886b10c61f749b68085067a50729e7d3cf07bd316619e834518b13e861db83b91f41364620a841b1b213e867d083b707720934b21c015047936fe3438660913b0ed41db83b904d636fc134488991122272b20c2731d4d58feaf081e4ac7b0ed41db963b824a0b3ab1cc1072c6f012c221808cac6b0574ad59633a73a05ea722c3b7076624141ab8e44ac6314cc26155efabde2f0aaf2c0472bca08cab17c061010958b600a962b804205426c3d5e11b0d552640c88130fb64db404195490c515796409936d2bc9551eaa38232ac530ed41db83b9049a008416785cd049d589e030817701094f9673a83b707723afc7618e411da60934b1385cb008e0ed41dc801f00d609c46c38ea32bfa4f92b13c3b70772093ab12c3b5076e0ee416482c70b9a008412a5603882a106cb0156118132030ab07d5e11b15580eaf08d909b0b57846c2560182160ab2afec4191032546e43488e6aa2b0b643e55381876a0ee432b80b304e13e862e0824e9d3b191c4604e359c6a079274cc64d08ad3a46a8a88469c1f375470781ad1e653a1e2f2951b0f9516f62de91b283bb162c06e81dc8f8f21bc3e34e7f8bde3e8273ac3b70772185c03b82549c6b0edc1dc93808283010c1758177028136fe2e5801f04a92d4e2f5823508da4e520f2cb531cfe580474881e51c6a3a746df803f2bfa204440c881526fe1f8c9fb84651d323a1c2f58e7505064e54ad0c09b2b42031a74ecb5308e639fa5a9d6011d222d4c26c8e9c96a7079471a80470be22d4c16883e310d6206cb075601ac0658040f28e3516a60b44238847508ce39fc74c8dbf1d0e17c40238e752812026c40c88150fc64fdcb0880c6ac471bdc290562189e21462b0fc09b10321f8c063561d8c020fd2b0dc4f100da103ab0cc0a30c9a1162b0bc09b018d58562d1851aac27168c28c5611872a1992b07d60304694ed603693b4ac1b205c46f86caac170ed41db960982621ae416756078b4614829c9c059272557f60f28e351d3a17bcb018b5305a208ba73ac6472bfa39d2b02d5f90185580e0f28e3505023a62b00ce990f161e0c1d996011d390796b0181e49d2f1d5c64b4e77876a0ee4afa4dfd84d609a42e18017047907966df960703ca07b473b8dfd038239ee0d58b249cef3a746df96071cee39ec3c1879100ae4d8474b871b0dfe58145755607850a3a62b02c3b707663176637833918b939de5a982f905fe3a7473b8dfd2c0636fcb0293ff1cfd58160d583c909be1f3c3fa886728263a62b01c3b90766042c15356018ec21d5c60155ff8132031aafec3b50772190c322827101663a1aafdc35d0c8e5062afcc7e11029326e64d8232abef06fc9925491a9220c52afac0a904d105060a093a30f9557ae20c86012bd301841fd55e782824e8c11955e5882a1804a0e55e389e250c2ac0c4f10862182c2074c9d95f615445804b53876e579c5a98e772bc62f0a64dc6cf11be205a5a9d5811c6a0edc1d995e92bce0edc1d98c9d076a326c3c5878306fa0dec6508b530afe1d92ac0d5f91cee08fc73f95f72bce0edc1d98e9d2b0237f4afa804509be57ac64e86ad057220f441b87f711da050436783452bc957e61da83b705920b1caf6c5c500320902af5d5e305c639daac0ce9d076a0edc1d9958100ae57b473b824105ae17d473d95eb06a157deafb8e350bd63a62afbc23f1cfe17a474c43eb887e0faaaf3c3b707660d3caf355f5876a0edc08a8119058e39daaa4c0ef2a9157cea4884eeabcf579c1d995ef1cf50fae2f983eaabe31a8415655ef95860ce45e355ed9d3a0edc1d98057048217d474b95eb17aa0d4437f8e7aabd71e0c1db879107660d3c38d55e985aa5792af3d5e31cee0edc1d98e9d05ae57961a78e7aabc70ed41db82c9058e56042e280191bfa090474e82f71c6957861db83b900d60932aefc66f0d2157761d6872b1189)))) (q (q (ReplayFast.packedGroup 6 0x2c7ab07c5530ab22c8aa91c0dd2a45582e21993b8ac07080c6aed4c52939351e2c8858f0aa2156c6a34d4b8b22163c6a5854f1ab939a602380451cd24d8c713485990b20ef2b00c7a729065316a59869290b3531442c55fd81de12b2af0c06b2b5f012c9f755a1824e132aaa4c86907bd54562c8858f2831535e37b943aa833049c26253eb8b1a1644a4686f70a354f961eb93c29bb30bdc1194dc39bb251246e153b980da102a9dac7b10afa57229d2c55117054d663a3819f06e93e8603b94d6957b16142ad86c10b3a51943814ab995722af455d4f998f6a1c8238fc7af0e3d3e3eab186289f170d6c1374f7b80ca09127b8c7170c79364604d8d909ec30a0c4454f5b84ea3ff27abcf5705c20b8c7e04f579f8e0bdc7ef4f518c161032792c27f1e49362e2f38d8a9e970bcc13f82349e7b0bd40d593ac9e731cec2a14f338b9a094a792c2f103564e9411a4f1b84da172c1284f13851a0942786c09b01853c0e29086e90a313bde04d8ef69dfb180420c806107f13bde32284569b170bd46c581ab11e61fdc9d64ed38c8e09f4a0c4ecd862e094a763c73d0ec13b0e30195909d7f180420c862a9d73168c9904eb7862e0b2a757c7850efa1d82753c6f52b5d3a8e04c827504ba4f5c73fc047046939d604d864526b2115a735c03f00723eca732d4a907c5392640f88129c8b011c2f883e29c6b0aec3e783890da1384e2f786ad04660ae441b88109bbf182c6ef4e0f801e0aea6f8c41b0c5507960f282349bdb191c3324cfb86fa312a5b6ccf919f6154c5b64de786ba2f1241fc2bb107e203a6efc4850811376e3eb886a9bab1f0c3f84dd189a60f8a6e5d34f048936ae32386609b4f17342e2863c9b43191c3328389281d362e26b86ab27d535f63d0950c9ae701b4b1c48318dfe1b3a312c049276912e6036808c8753006401093dc856b13541f141e5903221a41f140a183ca0ad441885e51ae600e46be84b90752589416887cb103221a46f68dd11b4e02821d4cd7d07520ad441885e5045a4f940f244b99afa35cc1d482b5106217940f28e751b1636849c084b91d863afc75195fd277112e66c58da1270235f415a8d73007201ec41885e5043a079473a960b2c4a0b443e5881110324df44348ded1dee1894b2996491e363c0c75383cb0c020fec3e88647097136866be82b51ae600e41d488310bca079477e8ec70836239cb12886b05a2206c3e54d8b9afa0ad46b98039075220c42f281e51cea026c6c58ec31da63afcafe8d95850646ca6c5c3cd1afa0ad46b9803900f620c42f2821d03ca39d4b05962505a21f2c408881926fa21a46f68ef70c4a594c78d8f030c020fec3e18645097312e44604d7d856a35cc01c83a910621794239846508e2362c7698dcb1d8e3b341418645013646cc4088819102a4dfc3f193f71af9362e238846508e60ad46b98039106208740f28e75076a0edc1dc960b2c4a0b443e5881110324dfc3f18da12c7a0b3c08a8027004209542e582711b2a36ac1418d8b079a026c3e880c700c2383a6c5c2b508e61194238960b1ae600e441881e52c4a0b443e5881126fe0ed41db8da1059e009c1dc802104aa172c1388d951b560a0cb1e88190fc63abc7a88d8b1c25368615a8d73007220c40f2962505a21f2c40a93f710224dfcb05847108ca11cc1da83b70772173435285d304aa007c1388d951b560a0c6d08eaf1ea23d846e2c64708b936ae7b88f5b1f1e3ae404d864d1b21368615a8283102a4fdc40c87e310224dfc6b980391062179410e81e51cea0f34322809b08b2199446080c70ab218047994d959be2377c6ed8de71b8a19140518d918a4a11626c5c1ad2bfd361e20d83de9ae707941d48d872c5207926b8c46d0cc114a620c962e87530ea42398d710a520ea46c582b5106217940f28e7508ca11c48d98d731022206440a8dd51e4a3ccc9bf87e327ee36426bec459018e15649ca4d7383ca57846b885291b160ad441885e5236635f46b9881527ee20643f1881126fe0ea423884650a52362c15a88310bca36846ca8d91a72a1914ad04d7d8a520ad46c588310bca46cc409936d102a4fdc408937d0c020ea423884651ae21064030862b07f61bdc2738d7d1ef63d2c6c2c75b272935f61d484350a3935c62948d8b056a20c42f281e51cea0ee41d98f3d0c0257846d5841900c255248d94529856a079444e85291ae209d41418eb89ae3079444e82b51b8a09dc6f8452988e60ea60f28529075235c46be81e5113a0ad413a8d849ae30ad429483a903ca22746b888310bca38d46f64d719ba209d475343a98a52362c15a88310bca08740f28e750752364403d91b310222064409937d0fb621a49b68ded1ae23bdc6e886252ca60f2c300962f2c920fec041862b040a05743e180f1023a047c40488a12b8936466c582b5106217947328d8b056a20c42f281e51cea20644348e452c1e0792294cd8b03ca3644724960f014320c40f28e751dee18046b880b7056a17941d4841900c246cc408881926fa4dfc3ed83fb07f258bc041820502ba036c23484751e363bf4786880b0c8a14a405084589c9336446c582b5106217947248e6585b208d2724c2b5106217940f28e75103221a4722d60307bd36460f295e11b16369c0f282b51062179473a8d9107be38d6435881b1b160ad4a8a88309b4f079444e96410569) (q (ReplayFast.packedGroup 6 0x3ac22dcc03f1af5058614182751d75054e08f82ba80c70f8cab380c6802316342c78d2a800f004403185b902c2054c58e85df000e35bc04d8645170636142388e4d0c963604b358e5e970716342c78819102a1f8c5c14d85963a054c0038d7b8bbe36526b7c007163a054c2ef8e571b2a2c746b78d992cd63d3a6b7c81910d2177c2388f010df3106c47341618022018c2dc8007163a054c2ef951508e21be40b08d6f10ce3d247b288df26c61aac2698ee50eae4cc26b7c01100c616e40a986450136545423886f9000e2c742ef858d0b1e0584695c86b10ca1f945c1d3f7018e19945bfc1a32c811be658e87890f021e3c79193631dc21c6c37f87611d2d192e58e85b90022018c0a986450136001c2ef858d0b1e106c47393ab10d61d2c3f280c7034616022cbc60300be0912003c041007e001c72b93ff1e01001e02081530c8a00240038b1d0bbe545423896811e0e3c8c35587570fa5054e7af859702a6010401f8f1f047e39ba0a9c6f91b5e192c7af859701360f3458e8b7f10c221ac3f2881b114239bc02b8b8302a6068c0634b83822a04943e182231da92dfe37c8daf1ebe165ca8a8b1d17062dfc7374b8380ae2e0a5bfc5e516fe4f625c1c241047e17740b08f1e96ff192c04d83cd043a17943e1811502a201646c38f1e8df31be47af48a18bca46ca37cc04b0b2e58acad7459781360f34a8a8f75163a0b442cb82ff05f639bc76a821d007e3e7408f88110f86017432595af1b5d192e2c8859300c2017c7a094491d35165e3c0878f0b2d19260fa878103ce1e3c17e923f065624122dcc0630f021e3c142827f1cde4d8c2cbc71b28763e12293c41b2c8913a67bc86ff1dcd05863c0858d0b221e3c0b083df2cc61c6225dc6030c020fce71c94491ca505861ef967502c1070e10787ab077a235ca3c41619e163e246e88f6682bf559c1ef40638022385c03184711c1a010458e85e3082a0f7c716809b10ca4fdc2c6858f02c2068c2c0874b02bd05867168e0d00822c742f1841507be21ac3f28285018d018e008816100c506a63e184bb118105860088e171c222c7405b858d03ce07bc2c785e3008204741ef8e2d02c21d2c0e0858082c321949fb85e302bf0a149ca411d8b22164c209841b081601b46bd406388e23832008c0b7163a16440f381ef0b06164c7d28e231c2e35bc0e18e33079a026c2f080111c1a010426c83e310c221ac431934f26fe1f743f2936d1c3e5a2403184590b721924325811d1c2251246c88dff1af6017c20d967b0f865074042824702be1be437f86fd2c1605ea08ece331c46383426c85e100820f8c430937f013602dc0f381ef0386018c22c864b0c9216e42db84552d124df41e685910b1e105423f8161023a0fec6958061088635ea08ec4d90bc201041f1886107e604743e141619c66388c70684d9082a02dc0f381ef0386163c5c18d251b0a127c05e8aa4823b058426c85e100820f8c43388ab11be35bc2c885830b1e386c1eb93c31c0a04740d486db2ce506a627688a11136202446381a90b2e1592031d68909b2178402083e310ce237c430937d079a35bc2c885830b1e14942938e1b07ae4f0c70282230d5a5a1437c86fd1182192422688c9113e2dfc27484ed082a018c1fc4b7f8b1a16442c98d3f0aa62dfab44c5910b26180c3008dff28923842b42c6ad2ce71d6436440119c662c7470f85e12ce6386c35584cf086a5a14708860100215a162c88593081217ec008c0110c8a38b2b39c5910b1e50d426285c50032595ab2cc58d0b2214627d2d6731f4a5a14a8a8e271f121e243c0858f1ece133c292875f2cb23e12b43cf890dfe3bb2b42ce271e9d5a0e22194ac911b2234240567b808206a407980c0ac17200c3bc4df1888659ea6c8c5910b26582a441c5e31be1004629283cd1b2222044418893101a004426056818b22164c30186012cff3a0ca248efaacfb17342044e8f8b22164c74794491e6159ee025967980d602427a2c5910b263a84a248f44ab4316442c795a0acef049416656758b1a1644209851eace702dc23c96719c4e3dfab37c5910b26180c300966d9d2a512479b566b8b1a1644b34c4430a31598e2098518acab1e9ca5e4fa5816e11e26c2ce2d0bbe19146c8937f11aa36127cec5e5007e08d273fc5f11cfd3e0638088fb118d3c5e45f859a9de3019430283f8983f164460f4e698d56521c9d64b1d963a39a478b4e278b1a16447134e698b1a16447c08e27886a146258ecfa51c4e2c74b318e691de13dbe10487a3293a3b46a328706963b2c747d28ed10d5617b41f1886711be1b243ab8f9c9da33e942f683e310ce237c430883710d616442c78f6f07ae4f0c76896552ccf1ab43fc85ed05c61f3c08c96658da20e2415d48079136201a58ec6f71639598e3c0878f06621c6c58e566182ba08243ce965fa9365272b2ec5c304dd596e03693ccac7b017c3e14e2789be134cb1e8e26acb31d546a75657886a4d7a214c5910b2610a29edd3db10cd10a6036842908155956a8a8e269b8b09f46e256538ba6132ab28c58d0b1e2e246a785531aa959362c785932c9302cc32b8462ac831d2c2c0563f803e0342b1ed5151edd58a62c8858f27c958962c8858f0b26102420585cb003e118ab07c04727c60f8aa43d4870da12c7e3c487810ec92c76a1d8f8095732ae4b078b1d0abe) (ReplayFast.packedGroup 6 0x10f47474dff8c36596c742806b1cf23814b148e171c06370c6ff8e5302c201347a282ef0dfe3a549ff8efa9d2b1aac2f1804509aa523420980909bff39e47028e171b860b94b2d8e8500d6186c6ff8007023a36dcb1c8e8e9bff596c73c8e050bca58a47018043046620644348dff056a3bea6ffce791c0a385c747861b1bfd3a3626b86ce9cf3596c742806b03ea1e3c1588e790656094a73ec8370446230415d86431f1539e6b2d8e85286e53843a98e791ca63d141718e851e8a1784026806b0122104c74286ad193620f44348e8f087a3bec02284df07c139e63a9804305be17941438e851cf236dc1468ead04ea026411a881126e620dc12d85b7193539e67428e6f80d601249b247539d0a186c003811d0ea636da70bd65b1c2d395e0d58ab28b5b0c5c16580211d9912ee2d686010c06186c7a28e5702c20bcc25d4e578c02180c7a282f50b5938162c885931c0910f621e804f809e59e271fc2530692146a70dc1af0eb239a22d6c6010b5a5a043018e271d1d16b630086031c3616b471cc4df1e8916b630086030b5a3d1264dc30d062e3b1408c82b88b5b386c02286010c0617ec2c88593193612ec2d68413083610246c18e851c5b0134b3c45ad9c36011430086031d1e16b42da93ea993716b464d4e1b8c02180c2d6861b02c2047425d9515008e380c7a284d31937551c2d685b50c3e326a70bce8500d63b32708c0cd029d383643293f70cbd381676294491cf1380e2c885931d1a51247964dff887a1e043c7871b28cd364e26b8f449b0716442c98d932892360a6e8c7810b1a16443c7871b0a35370e2c885931dc6512473e4db78b22164c6e14daf85f64dea6ccc2fb024a361e0288150897716442c984ba9ab302a41364ce58b22164c9dc4b838fba21d23a9c10528b9047671680071b6e2e0c58e80071b6e1d4c08e8ce48ea705846fd821d1ab238cc3a98b1d2d1217941e6880d10d2361c7068d91808e0f7a6c3c00708e636da6b2c58f0b2602ac2314d598c8a191c70b964d1c0534ae02a935e99cb11cc7064b8388d2385a3a9c5910b1e1aac3568e1b27ca38120b0c16108ea1d4a42fc6010fa51d4e0038db726c61e043c7871b0ea520c610693468ea750ec6f244e98442177c74e41618f121e043b2816109d23ea43ad8f9689d31d643ab8f9282c305840038b1d0f021e3c9b1871b09d237ac7c98f971dde1bfc64b875310f6170c42f827b1d691d4e77781f50f1e0cb474a8ce5061e3b3c09282fd29ce566a274c7810f1e4d8c38d8b1d0b1a1d4c4189515170634ac2748d6b0a9e3562695c525163a34ac2348f649a571bfc2678d5897073b9c23485251dc920c62c78c348ea716340f381ef0b1e37dc6e781c70dfe35ac6b385531731192e7af85251ee905867118e2d1c661d543c487810ebe001c6db80531c4638b40038db703ce07bc0e2816104f6380c085809488d734ac5cb41618b1a163c5c18b508023047c357883e800f001c58e883102c2192cb268e030bbe11ac7068041023a00441ef464b963a20c40b080072c9a380c711864b0c8e09f42ef8041023a1d6c9d5416190620584003964d0ea638fc2338e631aca11947264d659aca39ca6c2c5590abe35323a9c831000e119c3a940118c8e09f404c804100212db6ab1941c8ea7119458e85df2c9a1d4c5b68eb51d560f24a8a8eb1099a504c43388df1af61aac3644d7bac9a3af2364c7550d912db62328b1d2a2a2db47918b1d08ca54545b68d850bbe3e5c6bd86a51ef2133435794031dba0d6c09282fd0599361658e86030c023d126bdc0410792191c13e8221118623043e987e110c257fc2b0941296db191c11085df16da0f246b2966f1ed6134c35594a328252db6323827d0442177c783968116da3c423a9c465163a177cb268d7b2a2a1d4c7558f072d023c44791822104fa191c5b6c3cf0eaa1aac3e947538dee593422596750ea63af437f93631d491d4e6c28f970c8e09f404c80410bbe16342c1858f0b264eac5b683df0ea61d3c36b886110d621949b987e527ee3b4c12d95ff2c2219841d685590abe03643448d412a0654926c2c27d0082545437b8d651ed659d43558b6c9af759347c48eb31e163dfc6b2c3c909b237149fc941296db191c11085df07920f7c430886511824fdc30e866090632c7441885e11f5120c6003964d02c239bc71680b7106201045b64831963a001c71681611cde59346b280b710620f7c5b6cf1f08d63e4c75d87890f0216340f381ef0b1e08fc7d4875f05fa0dd40e38ed506ba1d645b648319c5a39bca8a8f7510ce237c6bd846b0bee3e4c11f93c71f520b4477986ab099e20c26bdce2d1cde3c7ca8a8f751aca3ea435584d30b720b4417f948d0dfe3bca2dcc05726a505860038b1d0b721794b2681611aca00fc8d9881910d20f7c2328f1e9adf17949ec4d65882658947a084191b5e59ac7c2464b88ca383208ec11d082a38422dcc5b9000e59340b0803f163a179432581a32bfe1f8c40c8d948c97001c32585b89a5735942a98d689707324c2a98c8e8c97191cb268161163a17943c4878103de0dd423284670eca2e0c0d8864b1e2219941cd83891d452e0e01f95ff16862d443f1838310325022325c8d511ba4dcc40d8ed3070250222dcc0072c9a2c74701964d08ce119475a8ebb007e179475585b9103221a41f184cd2a2a))) (q (ReplayFast.packedGroup 6 0x5112a7ac7a329d308242d054e1802a58faa6bc33f174552e61a18b9c8f93209443987c890ef0c74129441f87de107c277889710ed2b7619d8adc8d1b1e8434654a3806e3f8aa4bc33d173d52461018b48a91b0fbc2775479824a0b2aa34cb9f17660cf455f54678832106c95354478dfe4c6a643cc5119121b0c6435429804e0342a0ec59722293b4609584ca96933b442d040c982722d22062c0c900060312a09c2fb03814fae01d93eaa807111404953eb81064f662dd88e6a79b064c1b953c3a9d20dca346c6dd0d1a1c1c9dcc8fb11c54eae45c88e50d1931969d5838f06ee31929d5cc61070631c29b2cba3176a0df45d04dd59baa050a9a3c6c70d8a325a9a0c21103814cc6601838717d14c0614385969f4b1ab408c82ba9f1f3e3c1ef4ddb8df2376c2cb4f8b98060e7459642b982320ae27bacbb5164a0e545d14f61803e09b27afc5c50b820c5c7668021059d00461e780109cd3135c7344f4f850a57ea7a4c5892b293d1610494689e830814a7a4f3d8bd24eaa6bdc54f1af5050626881408d93179c36442b5808a0ad2792c03f1e492af63cc8abc9e67178caf24f2d840a54ea320c7470c813ca62b0957483cb17c40f24d95807e365260fc5e3183d1c7e1da871e9e3f08747b04f13807a3cf26a5c04107c5351e6a38d4a9e0317a49ca41dd8762077277dc557297116762c2859c9b2317c46c84ebb84fa3aea779c039114139ae0238e6a88bf15d422f49158e8a2452777c3c92825244e1e48912917b088445e4ee5809a4d8276ac13302c13b162c793408df3178c37c4ec18be2136c0f24ebb8132191c12d4eb38a9e51e2758c06d086650a2756c6f52afd3aae30386090f2d3a963068f1286271b741894ea3a93a560c2414e9da5e24c44292930085d70bac1778fec9d37173c2e386369d2f01d42054e8f8c9e118a746c57509913a2e307840c9d0b1e543c6859102d6142c741c07103f139e626c84df2319394e30182449c7f38fc17082df22d938fe89882f724b138e671c927105ee44ea71cc2e105be4652713c2fb0389386e35982cc92af081c0bd495592aa255c2ed4e17915222425b8c55d23092c2e5b88e17196204d45854e17827604dc5794b71956e2d5c09c8b709c2712c42ab917c8cf719ec2ed4e058cba1e6c3484e0381b619b42414dff84321efc2d541e5808e07926ecc0a904dd370e3d687189b6f1cf415e837303d20c9a6c9c213247d360e33696009af7245caa6859a9acb35ec7b242b98d5a0ae264dc7a30412550cae24c1f882a525a41ec11509951d4ead5889711f1114643083de887b1d4c02185e5043a10f408e83cb097616442c78593107a3a0c79182f709ae3c1c1eb93c3098a50d47608115004e00842e686a50ba6118c78084511b1e50dc1868251057220ec2df828d0c9a3aaa41ec7530086179421e8133023a16442c784df082a513475083d727861314a1a8edd022a00842e686a505be20f415c830d04a511462f2821d07960184119881126fa1f0c46084511df920f6aa4883c8ea710f430d8753183e393426f8e72983f04cc2c685910b1e307c6b284df289a3a847c484c5193650d26b2c58d0b22163c7418f07098a50d47858c9b803200842e685c51c7e090260fc1f50b221e3c2c78c1f1d063c1c1eb93c3098a50d419580211e65307e26f8dd11f111d4e21e84d509ae3c8a21ec4711c4e10f2357cefd0bb321cc40c443d9efe13747c443f3806e589a183c7610b01050617a8e1a823b186c08e814102c20c1c1f98e39087913ae2fb805b2cad0c1e08e8141060e0fce2fb805b26be10d47474307887a3a3c1e483071b06244c431936d28760c1c6c1841b09761bdca0e41418b22164c1f9411d8c36050408e84eb2a2a380a275c61b0282001c6db83071b0600e42f2821d09760f3c7a286ab09d61abc46088110bb11abe3218d651cf113ae2c88593289213aa2ecc2f3046513ae7a286ab079e186c0a080071b6e0c1c6c180390bca087425d8e9b0bb2230440884eb1141176632186451aca3a2a275c2811d3510f62c885932cfd05061838d830072050421e8d931c0510f63a985910b1e0f5c9e184c5286a38147a280210b9a0b8426e8e1309be4f3479b830d1df63a1423b82551b6e0a1c1468f4111ee3ab20a0c7531d1e0c1c6c180390bca0bc41198811102e20dc44788df0282579c64d8dc302e210f470285d9183e13ac7098f4489d7524427545d98d5e0ae425f83150dc657ca21ec3170bb23d1421e94d70d9d1d4e08d81190ea6380c35c8e0499373a141e983071b0600e42f2823310264db440b88df103221a42c685911936104c28f86f71e8a10f43674c9b897616342c883e10c563a0c37b84250a3d222e08894468ea716442c781150236132c70143079bfe173c7a2843d060e10bc672443d8b22163c35586ad1c064f0c70243079d2e394c10e8f450bc237fc2e685cb0976186c3a98307000e04746db95a11aca380c79483cf1c2e2302183ce971ca63d142f087810f1e186c099804305ee10f46e1871b0dfe2f541198307102e58a446f8e8d1c0510f6742806b1e8a3a5c7298753106e0bdc64d824d0bc237fc2e584bb051a3ab4445843d1df5222e021821d0792137c460864d1e5235946db827507c653dc44547538bc220443a980431bb13a5e6ff85c11d2b013411e4e799e52385e3228f40887b) (q (ReplayFast.packedGroup 6 0x3f442698fdaae7b5cf426f84d520895cf681684d720455cee26a91e0ae7301449b557378d561b4222bd3d108ad472e8e590f709ae474ab9ac19f285d5cce5f8837b16752da65b48bfc9abb1e9c6ae5731980e30342ae8b2e9f5f3ebc13b8fac96070cec581572f84ea48ea7adcfbd1eb63faaa71c27729c55cb62ef85e925855cae87e817723811c8e01c872304655ca68e88273244d021e473803b010d4c0e962931b09a64c0ab93c04509be5012b92c28329a51ae683c841720f504c635c8130adfb010c7e547958bd24f12100c2010f29274e4e98ade99b71e9ca624aeb867a336a56ec9d315ba2baab19c33d2c65212e3d3820929791e5642596fc8f271e543c9972382561312b90c2592a455c7eadc862329895c76311869294432534510571b8f520ef2a09c5f127c52536a09834512995c663d48690ae2f4404a59d4b30d1d545ea8b886caa9f04940a650d1882e43425b8c13716e1318e0fe954e96d3318c5b4837916995c563bf878d0e35318e1c8837b18c52aee1e983d108910806425820704022aea510ca2112bd5c4e9e48ea6ae23019412353e18f324f8220fc0810c461b6c0ae841e908b0ffc28648339066211275cceb926355c3e23a8dfeae1b083c2d0570b91e21d725a4c7a30db62d22098c13109915bceb79850cadd30af4b748372abf70194afd570980920232751c79d1d455c1e10695748b7b16f404257058c8a1f4a5b2c38316c9054e3568152ae07051c0e05413929a0cec4a44a2194420ce45044cbd8326504c1b9484b841e080c1048ab686cb212c1b24cbb998232f42a88cba9a4b154c2ae8d24ae03183c20456ff85b64902384cc590e1148163019204adfb2c340fe8b72ad8f173cb6356fba59a4c7c20a92e6adf3188c82796f7a5ca105c96456f5814e02940fc405580aa0342b79c07108195bc6328826caddf02bc0fc56ed957604ec57e56eb857a50bcb74c1e906555b9e20d8fb6adcb005c13656db867a5b6ab68d6d10ff55b8e2a98187274d5b869dc8704adbf194413556dd82ba1b6c1a196b4adb71e640fe81370d8258cab6cc13717995b5e029809493f30b149e6494d929a0cf44fc48478626211c42088bb100223e42ce817b09ba1c0ab2fc79d2cbd560e1f795830b415b56303863aab07560ca7756d380461032b68c1870fa9311606c8c44894f129c28e56cf8b9a174c342563382b61b74b1956cd867e2f52aacc18503b92d0e162955886ef0ddc5a0837b18910dde1c6837716855b2e215850cad931b6caee56c78baa1a12b2fc2090272156cb2f4abd84122af2b62c193057a0dcab61c22704560ca2b60d4650e09243e452890ea52b4a542d192988cff00e43918ef28cf719fc33d56bf858a0dca5a7cb4f072a3252b5ec7990d821c0ab5dc55d026e166cb5cd49902f145968ac9165082e3f4ab5bc39b16895ad609c86c52c655ace028814c98bb1424282816b081931661eb83d30a09274e62c8c5c93a308ac1eb86b90bb5273e4e889d30bb527364e689cf0bb55ac6160832aad5f0bd48f4549b85c646e28ebc209026e526ca31454782ba326cad584d70a8d2b9639a818d0a592ad68eb8417239d1dae3118bb08193032456d8ae502762ad2384c1690a151c16384876b0e094b561f68ea2a05f40bc96a841b25395ab60ca84c8ad5703b40fc56a98d8e04ec27256a78d8a1b0c61354918f465242b39c50b2ce61412b52c0ad04d95a8ea16854aad4334d469486c519815a7e09c8b32ad1f08240ad968ead3b1b043618af6ad371b1c5ea56998d861b045e656978b461c62b4ac1950aea1522b19d6330e055a4e3d185a0ad23009c01080ecad1f526c2cd568d857a4e82b45c16d065d38fe71c8e3f08323d5ab44c16309d90326b4480c916815a2609a813718a15a161a6871aad030d2c38d55678412081454450f98f4630f271cce3921f25a048f94b8380c257ac5c180829eaf3d5cab3468d8c461a32b40c2e305ee46f2b3fc7c91ef559ee7f482e1201159e63ce855b293959d625884eca75708249d5567382ce1322b37c15b29f5595e0ae9656acd70af4a17566382b60c4ab2dc5490a860664a164e918f463a42b2bc3ef2c8b1b6c2774e9184123a42adcc7a70b414a860ad817aa2031e9c2cc50f99c72440271fce3f21f13a4674895b8a0674a8481951c9883610648e4563fa71605bab15c6dd067a1c1a9d5c7a727561682b13d56d02f558963d594faac230cfc19c8c46ac171d6c3ab92988e9b1d3446255fb8c0a0ff20cbc19f032e1322af9c0391de610640308722a73b05fc9ce8702abcf05b41964dcb9b962042af2c02101194ba682992cf082e4ba29f1c04727c53dee3028f7aa99b22ec42985990b4215340e794cca7c74f8c6c855af8e2e17e29ddc7170c7d3d5e1168f571fb60b7c80641cda77611620c0c7870efe1d820bec181039a05f2ad0c2f709be0792acdc07304a5476e56a8bff06722f8a8dbd1f11fd6106c8e850f9a3b643e417191b6ab2b4f24197557f97922b2c09a8b2eaaeb1e8c5a445bb80ee0942043c5bb010d21de0398876a73f1b749cf8f2ca6eb180c2cb93750c51559e7ab8feca06741248199024a07340e482a84152059558e03a84f9081d551e04093f4aa87082436e815b0f46168445b87fd108623ec189817b05c61c0aa9dd15d1cf24652a92c017003e0242a81c6dd02b6) (ReplayFast.packedGroup 6 0x60a635084acb04f104c2c885930836105c58e98151e6d6096a8a8f6ab0470a047c94ecf8236046476758218d5a1aac767cecf2c523daac0fd81f227e134c89a581f89be135493055198bca3bcca8c8ebe9b97372c8d9581d8426071246bd7a311ae5c6a759c54f1d66553448b581b8aaa245ac0cc0d91015229637485049133229444c56d1ada205eac0bc3b90d021e5ac0ac60b081106660ce8198b02704d466558118696364ac07c331104160361a38820b013067ca7684c73011602e0cf98098e8e0dca6d5c8d51b55601e0db814c83330664018539f867a4e7ac02c04b26d553b60cf94ecb007161c2c28d4c8e871cfc3a185dab00301649af54a98bda52a2bffc81b2ee95ff609893a0aff7006c016814ca6cf005c9b357f98b16161469c57f7851a16eabfac05704795fce02980d0afe313647be57ef80825f3c9e883deafdb0bcc0f257dd9bc25f746eb8d750b9a378cb0dc4332c355fae17e937aaf935f44be497d4afd31ed43748718afcf00840a657e5abc63dcabf1c28126d15f8673a86c728115f7e27884c2af9f162c2c397ceafbb37846da8dd72bc6378abedc4d92fab161c2c297d4a953134c1f094a9097b161c2c486ab09795f6602680909c2f161c2c486ab099e5f6470b84bcafb3161c2c28755099e158abebc02128595f4e2c3858909a61aacbe988fcafab1d542b157d3a95212f2be8c58b0b0e1914229561d8b161624b0e57cf81361152be6c1ad0ac95f2e22a97c9a6fe229abe3d37d2bd506269b9809f04ba06243e157c5899a0792be1c64508b15f06301805f10c2149c9a79590af7b19b42ae9602af6f0134035808ea7af0edc37587968c6301dc9eb462d8c6218b42ed52258dd21c6a90dd7b705ee0b8489751c9a436489420c8ff4956b5ef48e48ab4af7f29ec0408ac2a7af185c2064fbb9fd240ec7dd8ffb0bde00fc45e93d704695ef67f48fe3082a3f92bddcc7d189a1b0c63d57b98de2142abdbd0f705c646d2bdac5cb0b8618f2b50c6b30591349eb50969b19721b0c69349eb93d6292c53386c513e927aeb4d8a490d8627aab4dc6c12d351ac635a86b10f2d1bb637687970d6a1432bd9c60d04a55ec639485550eb952ae0a3814928fd3bb606e94aa9dd73bb477581f8aa2f1eaca8b57af8eea1c1abd6c7a92a2d5eae37386e50bb5215e1de81d710ae1ff4ac7555b84160ce4aad8f2caf531ee41a68d92ab9b082cae653b9a7724e8aae6d5cd01f15e9e0ae86db0f4a0ef442b87fd113623ec4ab95c509ae1c0ab22c15d2c89563e102958ea97752ecb8d57a18c5e5e82bd2c7850a26370ab42c7b32d095e8e3d395c6af4318cc947579f8f5a1d7abcec42f09711c063d095c7116e22e447d88e50e021dd4349486d868a21b2bcdc6e90a155e6626e93b1213215a2bcbc5ed0f9e1ab4a4357958be64d7a62ec5c10b8a3174b3984c900421032bbed77d180d5c0620497012f17184c3cb56a7ad4e5e2abc9c5c104815e462fb935eaf1f133426c930caf1b5db4a39953aaf172f5461286c718815e263118bd2af0f089c14f5785a83e0a7ab70c6232dc24e8aa83d507065d5e0e2e0935eae3b4bec98f852526194e8e3d0971c8467010c11993a302795db6bb692d0ada71744b6957819bfe0ababbfd1f1235b09ec8d64cfb83d60712624cc4919f6315abbecc250c46308ab8fc7a12e3d56560b68ead275216ecaca577b86b24e82a8bc20f2a2d0516318862d251d04fe0a28005027d580e3d39602a5c74c6420c92e2aef30df45954be9965a300c1c48be8aeef1e9c3ce8d18986330c461d855916715d2e2ae974a9b1700f46c553918a9e4e42ba2c5f12e895ce60df9738ad631bbcb585663867a598a5a1c747168553be33894ee8f9700e43e557758bd636524fcc74113f1579e37a95e68b77185c2dd445f8e86117a0d4c3cf035122362c5888c907f088c41f4da184f63682a9bc3b92a6d4cd62bf876695772aec99a57738d0619dc1544cdb99b656e2745c4871d1553dea7b9408aee34fe41ed56b984125ae2b97d1f12e5e43aa83ac28504f60a0483a576f815e0d9c09681a08d0b181c342575787fe3ab28d3d4430aee4daa84cc8a910c941f68d89099234e09e483e84d3210d426613f82732132134c851564f8be2011cb2750c589ae43128d8d75723615db698684d523295d5e139827f21295ceebab973b22095d5e26984df21f5522e2f6804509be522c36954e3a9c65d5abb5c49f0a411846308824ea96b1e9ca5a8690aed32fdc608834515955306a60971aaecf14848195765857a51aabb1cea70a355cceb998bfeaec3181cbafc5f50c755d765fb81c318191c8e2f2841900c21c8abadc54d0ec95d665d18abf068a2eca7d7d7591f5d538ea7191a904fa41fabacc27d05063f72babd23321c209d48f357559f62106c859575389461482ba8c20304122acaba7c4d907c53ed67da84151f754bae20d841725d55306a6097189d33028c74c51b1a34609e483c51a7a362468c26991a6a08b13642669044ae9b0d5c0b6851aae97153c59b545b842e0f128efc06528b543fe8ef90ff09ae47ba8cdc05f00c2466a8a3d14122a2134c8a357499cfe53dc6c8554f8616553c181574789a65012ba2c5e90bc647c2ba1c5e50bd617c4967574180765012946d74109be13549465741a4fa135c93a573f8ae60682b9ed73d1f96))))) (q (q (q (ReplayFast.packedGroup 6 0x28fc52d8a6712c2282c33687a1075a06342c580db0e6a540e1029502b15b51f41e883d5315a0c240da8478b15b00bc00e815128fa43cc4ca49eb8426175c017802b0baa00741a38151312607140f5819304de0b34a8343b993560f04c4082130772175c01780250baa0f442e7801d07ae0a54129831f06960d1c0a889eb038a51340c987490f2d61f6015801d01a261f2c55c0bd27d162a61a688209e730f541eb8f38b14f19b4b2a58a581b619b4ab95885b10a15842af8a44b10b25e42ad897e92eb25e4c42897498b3144c3748c58b14722e49a1954ab1430af4181589f850a552a2b8c57131016276374851118b1626e2929042b1330f541eb873b0ae6150ac4bc5753101625634183d307aa03ac246589383d207840e2589187a20f5cc44588f87a20f5c96d92b9a572135c8ad52db87a60f5cc47841525b613548b3588fa60e13548c6588d87a60f5433b848cb1134bfc96084d326291da6c44876923d9622e1e883d725fe4b0426a9184b11309cc1409236b10f3a9c28c58859282104c01283d1003a248c04680812082620c81384d51fa9620e26884cd1f9541061e883d71fa2410426d9022b1030654abe587f88324a8ac3ec3d107aa11e2c39c3d307aa036406d9872b0ef1ecc1099876b0f70f4c1eb815b02ba61d29c4c0eb271161e61ba836f0ef661de7138d92b0eb27fc7538a40b0e728cc9c489d8a3730bcc8dc5837831e051c0e253e18d6a130a424c20927c22124b31574b86925a32879d0f305e660da879d74b220a0b74879574b85b60bd48df4c31ae9630c229dc7970a7660fac38c7ad0a321c8290dc0b108c53d5690d8f54ab5b056c19e95acad575bd4b55586f86862f1ac36d18b21fa0b8489b586b986e308c56a8b71167561763bd86baae8b619c56a574382ce61728e7d7432e8a47442ef91ceb0d3479437f91e8a88f511c98b5867987a0d0c5e958658dd21bd41aa58638f663b1ac30d18909be4c6ac2fc6130dd21042c2ec6e90a116166c2c985ba632137c8c3585985fe4a42c2bc04507bd6156026808ab0a71ab415d58518082613e2f186031f1d61360d281170285383e1ae8e0f04b9612e02284db29296126a088d90ad27025c31c929091130834b4944818db6057433680db090222242765493a92604fac23cba514f2020455f568b8dea5a2a5b6c41b16da1be27aacf5523a5611629981309cc7398ca2453c78bea4f1ac21c3bf055d61062428630b07f1ac426446378b9a171431b583d8d4218fac1dc485081960e629984c8b06f0bc416c913ead4f0b44b5354cfa99e03d2346c33d0d194d5e13d866526ae503ab89d713274132ae6558cb706f2315ac1ac115099160ce26c8d4ab063106c9f555278b22549ac17d41f047e11e2c16c34704a560ae35982ceb0530a4c1284f4b8bde3d2ac13c4cd01f5073e10881c481f717c46a540f581ea073c07d5825875e056c404582383d20dcaab7c20b01b655bc70158218dde0cb419782c106b114bea4e954d0a5d5afe3a096beb0231cf43f557a78f72085c91f5791a44a1afcbc3c49d0a315bbe127824d0b963d82b4cc7b91b2552cea599482ace31ee4c08566d8afe0722b1fc269015a5bbaafcc73b0ec954761a395e6856f1ab41ae82b6a98b0d3435f54718cde4f8e3d394c52f454a363d3951f2f45477e29a84c2a28f4a348a350a1ad322f5a842c1311d4d41de25895c49f2f081cbd34f93ac7e07e27bfd08504e642827b5c28520ed274e09883028d9f1b3c4e94f55845a486c92882df22c13cde2f485e30bda4c8a792c03f046a57e405f4f118b96170c31c4ecf8b9e171c31c4eb584525e1a731d3a91059388e75685bb2bcd37ae1dc87bb0cf21e5a6dfc6eb06553696a9e81c099cb0ecc1dc82a7855212941534add807a06ac0634a718c0618a23e8c3b5076e0bec16346cf87762b7221fc207041629c221ec05726c10876b388f11087e2c7410e9827087a369210ec21d2ce26094788421dace23c4421f8b1d0bc608747318161008a0f7c7cb843f043a398c0b082f51f2e608443388df087e2c74b388f110bc616342c886cf0dee146c7bf443f8fa259c410e8e63087e17d4120805308f11f46b388f11043a398c21f94711b4a00ecc13966d0bea0f24b2684691d6a37ac7c98221013217a447388610f863b3ca8e8e22887f59c4788982505a216342c8843f1bd63e5c2f698211a96219c46f86cf0dee3dfc2208516887f08744668e6280b7016cbc84429843e477a10ec4291e2211cc10e442988524f8c6d244298be2011cc118429163a46cc40c886907be10f6209841519ca3cda214c21d0b1a164c083844530510876c158f11043a11947aa421d843a17ac7c9421d9bd6026c7b58da530563c442148f37079600fcc11821d2366206440a87e327ee10fc76787d100ca3c9421e83eb163910fe04d858d0b26001c21f80c301de12b46df8f929e4b3b3c792582b9bd600fcc1185f12366206443483e3304b3e5c26f84d3304a388a7b5cdeb007e608c10e85910b1e59b47cb85ef30563d54b268eb5013246cc408881910d2119478883c9304e0f843e184d3022a13147b55569aad2239ac15cf970bde37ac04d83cd2cda00fcc11821d0b1a164c8d993e31022206478887c30fc63b3c00380c301de60aab36c5910b26017c030966cb0571a8421b84aca7c7608c2f8982727c5) (ReplayFast.packedGroup 6 0xec41dc89e2a09f107c52f8a49145e29642a7895f14b61662517ca2f312e260a517d89914ce0f5c1ea94ed0712286a504c213032661e24afc41f0ff7127429098c88adf1274290441f8942126c5248a2f1d36107c53387fb14b215c44c185610ade00bc1e8801d07a65bec0a6988e8ff7107c5338e9b145e292401283d107a60f5c2aa895f0ade5becc48988f094658dcaa3893c883f124451e841f0adf168cc64441f8ade3a6c5178a633176009400e83d307ae128c3fd808d14123a9c20f47fb92be28bc01283d1003a0f4c251893d011a02043fd9035a04e40d420a904e8ff7128c49e820501b6056c1d7856f14b2161c524952d1436063444687d50a4a1feca7f90408e0b1c0c38286dd313563b649c98d50b0e637442087d531da0c4c0c682b12af2285ac77c9eb1341580e3379602b1db25fcc6e8939030e63543ea5499a9321672c75c08d2e2162be0fe820512454a36106928cb13727ec3118a06ab070f541eb88c52bba1ca4c6d52dd8bae171c2ea85cf07a60f5c36d86dd12aa3a9c4a4503b89260aaa818c6712b0540be15289a094a71ef46c94a5194be24ec4ad98b107a60f5c252849d127228ac28f820501023a9c9ce833d140924ee1e983d70db61b74c57441f87a20f4c1eb902f14a20fbc20f8a532076020449d9031127940ee1e883d307ae257c4ae90318c465be429292dc94a70f4c1eb90350a4a40c220fc93714ae256420f8a5894a3175c2e385d507a2173c1e983d712aa294c49a8a51149a0204311989b2df140be2eb85c70baa173c1ea902f07de2554529893514a20204311903aa05f0f441e983d5205d635606d80d931a962de1ea83d7316d27f61e983d713fa3a9c51a492b87a60f5c49558e98832106c94f58e787a60f5c4ea8ea713b563961e983d7135e3a9c4cc58e386de0dc40ef877b247d638643689a0b1bf29347538a02ae175c2c45a58dd87560ec41dc89deb0e7034cc3958db94aa53b450b58d98f521a4ac6bc66d0cde635651c989513bd634ec4a89d8b147126c512588b8cde28ea510c33114416216375871cb10307bc3cb5593820e564a2a1c3d107ae150cc4584d109b64ada2a1c3d107aa0f5c8ac917122f6461429284cd0a850ca63758328ac1f4f4477b557d83260dba79cd8a32f4536ae45e93731b55288691f8a20949717c4b07454387aa0f5c5218f392afa62042a18a4b03be1dec2d59884b1a35c440889711004a007404758cf85e60bc48c558cd89361602b71c79d2dc5632e222863ab19363140889710b18b5104b884d71807217ac6b891b29b9718146e55823935e0fbc4d45711ae22171c1e885cf07a663149aa9032864f0af419483270f0a608ac63c28521196316b8889a4b18717a447358c18be246cac5dc66f0cda28f4c4a89e2b16717a413e866127f2239a9ecd3d9010962b63c2877b0e3962963d6871cae230f4c1e884490d42127c15782ab07760ee2acbc6052e2141f61e883d71df747fc963918b09aa4c12767c7850ec138164e38991137a2f6c4c64a1d875e0ec44ea49f381b227a610680f693830834acb949c9303157c101879d1df65534a4e456f8ade3ce21dcc3b9054226824a0c3d107aa03342bf8478877362544d083b9124e62944a089810546259c4e089f3143a23a44f989e90cda2724702857f13e928762a688bb290615ec4f849c1931a15fc1cc89c693030a8cc59894512ce249c102830d0a9a62541e883d32f52510476789bd1352271c4c6866d0cba62b4a5a84490b4626d24b4ca1d03812506c5289a10772249c4e0894113021eccc5d834712d248fa4c0c999068e0a8c4de98951352081433689c7104226344da865d2ca925a61098966928326841dc98a5138225044a489a1068e62941dc89270a9a625483e8977130a0a8c4c0866d12d2381447488bb290620844bf507d93420d1c1dc802b0baa364c3be877b28fa5ba413798c1131a0f441eb907d159d63060df830a938327044a258bf863e094ac5ec20d296925062bf8940b17715fc4b749c1938262ce2bf89669383249c4ca89c1138e26643cc820507a60f5c75389af2dba26aa4e0c967138259c44cc58a5934262ccc5258b98b162542c52c98d05466292c5bc95929da252ac5ac3d507ae2834a768a28b14b62941ce8a64b14b249cc4a89a9314a271ac59c9a107720a8c2bc89270a9a62544da898d017a26f4a4188b92686552c4d458b187a60f5c0ad815d315f28147538a4e925724ac7538934b0fb077c91f4921a9ea24821dcc3b9124d4ee628a8dfea5cb24ec4978623126219b41e983d7254a0fbc49a8ea7125624bc31187a112424ee4b1552a587a20f4c1eb92e5254a133496e43b993420ee4c3e4a5b94b6297c3d38a6294b71e843d18a5c87730ee44f582a33102084cc4a80250b9e0f4c1eb8d93135620843dc8ecf14b6094c75383d107a6510428d84492066624451885551451296e3be98af065a296c99958af8bae51f401798af06060b3ca108a5b816e296ac57c5d728fa00bc16582d3132928760c982ce93d7084c1e243b98ece0a8c1099895005e00741dc89eb143a064ca1081c5016e0544bd48a5b0936271c4c689bd315b19744d489c1128a26644d2866d0d19296e4e3898d137a19744d495451369287610985d7005e007416798ad038a2874bd48150943b620450e898d070e267250eca65143a)) (q (ReplayFast.packedGroup 6 0x1b5436d86d70db22804286894902ae0824404852b0316138427292070bd201142144901875626ac36089c6913f26a444f98c9091e148244fc89f082626ac25a83ab07aa0f5c250849114763a6c51f8a0f0c461b04a769319146e168cb8e489f893612445114801913e5712392c6dd0e4916663d185988dbf0f5436f92f88ef31cf4a29472f84da54ca382c3d307ae284c75389f68dbf168c979452f840a58ca25ac52f07a60f5c39684a11d4e128c25a8953123a628a25ac4b50a5e1cbc2bd84a307a60f5c3968ea70942175c2ea835b0ae21d2410a858d07561de43cc872b075a1b041be83b913420ecc3df849b09223a6c97286df2d8e1e5c36a8a210e0a240447c8801118a07642c398b92b1e28a23fdc49b0a3914be297872f8e5e259a297c92b0a5e26ac1d587790bae0d6c017802b0baa1b042ad837d123e0ee4167827124da0d7491c4725867a2af2297c54d07561de43cc872b075a14bc3928a450b0a2482297c5750ff60d6c01785d7123e0b3c2ea84b50e920eac3bc892b0a5e1b741c389ca8a5f153449785850f321cac297492f86fa26841dc854d0f320f4c1ea83d70cd224bc36f848d03e2166428688b70efa23ecb5e83311b251b7e36f988b13ad24be334837d092624bc1c18387139124be2c8802500560ee44d083b30f7a0a943cb944128fa03b4b88830909f64cb2495c92b0ef1231e49d879931ae231c47d96bd067a256a495c5d70b8e17542e78387139924a637d8899303524864908a331252232433889d906fa0ee2494c8bb0b312486c4a8495092627644998a472f4619bca36491f87a60f5c75387fb8a366322396c4a309361cb23bcc4b5138d1cbe25a8389138d1b862d18478896b626425a84a3096a126c370872d804a007428e98ea8dc312d41d686e10e6a1cb4250849b1d3615e40c6858707560f4c1eb8ea70e5e1fec3bc891d875624cc52389ff12371e8446bc623273d1fee516892f13f61e8433680db2a051de6012801d011a11ec1d692e501b608140408733140e056c19e956d1e591cce1e883d307ae188cb7c9029099a410a397c5870756257496e894f0f4219b431193828e5b12d4251872d09220eac4bb893109364ed4250851d12a2288c51d84e70f42188c9cf89fc8e5b1b8425a83ab004a0f441e983d507ae1cb451985570af2128424d8a3b1d36288c31196f91d3a4b24b1b92da8e5b124425a472587560f4c1eb872c8dc30eac3708a570f42290c25a83d307ae128c2bc849b092224dc74d8a29146e188c95283ef149a3a9c501939f12b11b8625084b58ff612d44de452f875a1b8225aca5b0e960eb41d583c7096a290c48e8a5509c616142978a37312a12544ee89370cde0834bd1928d28e222ccb2a861d0c42231439787330fa514be2c284e3075a0f4c1eb866d0a5e2314392872f0e661de44be8203030a518c45f837b0772277406e89591e8a6094c6f47798cda24743a587792e1a22e4472820f078e595434983790c3a18843e947798afe1fac4d0452f9166518cbd1897d128224da25aca5b075a0eac1e983d70b0e1cd40c684b512762914c6b88c9113e14bc5028ea7149e12c4ae2895a8a5f161c52d98d7075624ec46288e10ef2635c46b849f0a5d235e49c98d512b60814c1246fb89625a22297d3a3145512d652d83ab096a14bc24a86fb0cda19bc51989d72722153c1dc89fd0676070a37dc6fb13551cb636d86dd30e91bee52d87350b0e0eb41d593910a9e166445988c50dba6392370c8c511661662297c7350b0e0eb41d58933272224ac36e852f118a22cc490452f8cda19bc4989895125112d60c687350b0e0eb41d5820d2f4622cc25a86db1af614ba25ad7a31166161c1d583d307ae12d45208ea713fe1b74297c8c50cda19bcc698a32896b5e8c45988a3041a161c3a5854f0a5e14b425a86e112361bec36e88c50cda19bc51a989513b51beebd188b911ca22cc10683c70e62231434896010db2191431086fb0fa6235c94683b931cd1b86bd188bf116608341e983d70dc21cc446286d50a1a055c40480d901b61cb2398c66d0cde1cb64fe989531cd1b86bd188b3041a1b7446286690cda19bc37083b90676235a370d7a3117e08341e983d513ae12340699825128d1b7e336867113c1138e1e983d70db61b74c6f441fa6ee3afa1d5c3ab083e297c2c2891f078e257c5318a5b3176413c45988b92766221c9a188e50dc2231427189e30e5a24f410693ed2bbe0364a388647319203e42ef85ff0a42104c247862b147a232ca77937d11821b7caf544e3923e292420f8a5f12be298c52d98bb145e296482788b7112a22cc44388b92686239445f885d0772625451e84e3127a1cb620f976b3191138e107854f2e365c64aa580db1c065614b0080f90c02113422785df006a1064030862b271e2db446581770352138a370d04f117223949a188b3110e107c52f8a49145e29642a7895f14c662ec48f83c70e521cc439686e1312a0ee451e8983127a5c64aa58e032c020a1430085df0fa5260e37083b9145e296439a8a1b0e52299c2eb85c70baa173ca1289830722273a370ca2f14b21cd450d87310e52413c45c88e51166221c9d9841f14be257c53198bb123e278ca7f89a1041e6364b2a85df0dc224f424a8a3d2bb64d5ca9154ff945e29643948a670e4a1ecc3b046e1878e4a3437043ab8756) (q (ReplayFast.packedGroup 6 0x13841a4834b132a2684338c38b131916664d28081124d150e015817b027226aa270c9bd00221bac3da86a10e350cee01583d107a60f5c93f9275082e4052152c6e30df500ae4a282a5094600aa152c2a50d0e0cec4da82092b7222e4472802b066213841dc89a109db516c702433b89da0cecb8883d307ae621a152c4ed06765c441e983d7310e0a9427089a0854b00ac15289bc89db127c01544e5a44a146435f433b822200aea20802a861f3164008402b80565c42138c7ad0e3500ae01580110a2a144c187833107ae09c419d89a1133a26bc4d589b506f63acc4b389b11d8a0df44e3433b80220eec3dc83b90675138e0f0923e84e30cc400884e107722684b4c827089c30ce44cc4271861e00ac00885150a2662bc4ce8927135e26ac4da89991322259c2c480d9030a1574c128f16805700ac18785d509c209c4012801d011a0f441e982ab133a249c4d28991131a020412c8ff71fea10543508ffa89c3009400e808d061e62541dc83391352639449389a507de020401585d507a609bca3e898d1fee3f9413b9036896b3ebc7ad444f883648aa187c30f06722664187833f132a0cc415e947d060510a610880cd28410c3e1988011077226843dc923f042e10a4187892701b22642214c0110f720cee91f81e128f60eaa187c3310772268419d80110f72364c187882112f228744ff815b136a0f5c1ea94ed138e5b8c4d843ab8dd60cb2187c331067626841eb83d529da00bc1e8801d029a0c3c410844f0b020eac09b83c7a2fa456c2699456875700bc00e814d06760f5c1ea94ed134220842c0854300221ee491f821703f60ee44c2896b12fa25fc0c589232cf2144c45b88b312f6226c9d984b102ba13b43ba86e3121625bc1218326861f00bc00e814d06620cec4d083d707aa53b41e9830f1d4e0eac09c83c7130a25f44bd86c70962460a1e3c02f003a053483e89c71e52168c2c043ab93ea25b44f789ed130220844f8430f8bae00bc00e814d077200941e885cf07ae0b2c12a911107560cd4187896d303e04dc89743ab8676282c4b7839b13c90cee00889a10f723b1a008c3ab128a00441a2833a802313844b389ab096a0044abc82b10e7a0f5c1ea94ed128a10a410483ab09c60f1cb6284e51406216c2a788bb0b390f1e1e385d7005e00741e983d702a20b2cbb1907c89cb12d40c980112af210a44a283ab0afe61dcc7044e384121e8c36e815b108d12d62708945085208241d583c7002212d41e983d7142225c427198990afe28542a7859d116e1ff4272817b0266150c28d989328aa1432272c94500220eac198834531dd13861d584290f46251400884b509c22844a319899116e285444d84e323ae0cf483b870489c7251425a815b02ba1c12270c0110e7a0f5c1ea94ed075610a43d18945078e0f4c271834509ca475c0ab98c90a3614343be84e089cb0eac4a283450852290c2a981c289c7004439e89a10f6613863b0801086770ee44a284b507560cc419e8343133251ec19d4429928a0f1c00884b50756291450b98dd3162626452a84e112720814c6a84e313421ecc272842906620cf41a1923f140a27c40ef966a89cb138c1dc84b5078e285c008802b0baa1cbc4bf44e3878e138449c98d5128a0814008989914aa12d450b873d31620eac49d98dd148a1e941a296b513e210a44bf96c5140a63b442a44298b0e10a2270c3c7002212d450b85d70b8e17542e7942512fe13841c889cc89c30f1c008989914aa12d450b942512fe061c4a28a45026e07f424a8a390b0e62c4c6e83b91342277c3d9821701ba48fc1989626889f113c2a7855d12f9113e4bf855714a9113601d93d8885304dcb6843c7802212d41d58025003a128c2bc84a109363a6c046952d1422283450c892d12960204399418b805e00740a689748023062c0088a6107560f4c1eb872d09423a9c4b084a314ca282c49f87a10936235c5184011935612d422784290ac21134270844f0942004444f84b507560f4c1eb8a570e5a19b475398b714061a341e3442989c2113c4d583ab0d8210a2270c3ab13561b04227855500223ae2227c01113560eac36087990316227c2c584b507a60f541eb8a1731ba24eca768a552f624bb4484958308fa4bf2008c18b135612d41ea83d700221554c6d8011135615543a7856107561b043cc889f0b1612d4250849b1d3662d422684e314ae19b43118f9f1f0111361ea83d729da15c44b84429893612d401283d1003a0f4cc5a84a109463a6c04696fb0b465c421e3c49b316900464d583ab0d821e640c5889f0b161d44c6483c70022637450288c714a22972008c9ab07561b04c6483c7004a173c21483b91342095441086df0c8a168c4d584b5005e0f4400e83d307ae4b34973930b28ae48342f4815105f6087c30282d1002249b2214c3c713560eac36083bb129a0d5c94a43c787a60f5c75387fb07a60f5cbb1418b8316165448f433b933a0c9c4ca418b896a26741d589ab138e156c2cc88b711f622ec3d1889f0b160f541eb94ed03160ebc36e96bd06760ee41e388c90e5226c21e3c6711321062e1eb83d529da26ac4e3855b1406062c1dc83bb1222070a0c5c90107561e8c4e389ab0ab6166445a88f12f621ca44598887116e225445d88bf113e162c01283c70b9e0f4c1eb8a1d04aa275433880dd2bb653bc464844f089a) (ReplayFast.packedGroup 6 0x542e0840c92e715ecae749718f3a53f22e3c6e32d11138e1a385c72dd20cac3bd84e292df1ee42718dbe92db0d34a2d496b802e501a4b3c0492ab925962dd8eac92c31ab42f387570c8e1b444769373106e383a20fc41f2bd5257e2f684d90eaa25769ed88fc92b74d641674959833e1d1c9ac83731292072ca7649578dd21c724aac7a70d25254e06c894092a3056c0ae87c8839f15d40ca81ce929f01d4741494d8c6618bc2ed494b833e1d1c07084c706e52526059865704d91fa6b6282bd02ca1fa24a3c71b128b110428c4943920222fc42e886c92830834a53493fac8e0fe2260c11b098124f639d87609277038423794ec92735c4c31895e6926f0be47af8240926b52c49d1493380b254a23e4c7c92b2d1d0e30698ca8c1f183cbc546fba70a3dea152c6fb054900460088742833300440cc493180223692497c0112a7924b600897a0828b00440a2492b80225eaa494c0112955249e00894f08c5b0044316467b802219ea06fc01101bd249600895bc9053004441449238022506a490c0112ac119ce0088672833700440cd491f80224f4a48ec011251d0596008816482d300440b44031802200c22edc0110bb500b63aa85ae803700b400d8150922f157cb00491182321ab441f490b83da620215bc2dd056d242602398c092031eacb8648d78d6a477a463c03f1e95227e2f69832887f083c21f48998b1a37aa44bc7ab2eed1f4609287d090b30044143802328fd151e104854690ab07f4b5d484788322e0a404c66d27551ffe1d78f48831f063cb8147fb8686550a3f4c785065d1d3e2f4865e86531d3c99a83288dbf1e9c36f4599a9ea0cf42cc88b68f6315e43b347a98f62543a3a7c74f13111d4639d87ea8e9f1d3c1158229065251ac4cd474f870a2592399c4d70a591cb632693568e53084ca9c432986522712382c6a10555174625082aa865308ac1148989073a0e1c4cd957d12c9008e01189b3131e0ca415085d086530ca44c785d18ba2267a194c98f05461c1411280290452006c394872d266a03444c49075134e24944dc832912c91cb64e28989070e266a2e8c72913360de44c444ab81b65732194c0bd2a8905f633694c08047128c24d8023131e023c4d1857b124a085438288210662269c4a1820501024ff43f487fd1e5a05f409981c50e5a265a047c4a1055d008e492849b131e008c25089a30e0a26244b281ff017a26e44d3866d01b655cc07b89c50fce1fb42bc888711d237fca6193a3135a14444df4023931e128424d83290b92174431d801b0046023c9af87052da640cc4d14329865212aa105c20b2e3512ae115822709561cc6b45851c8653006c011808f09565fec2e485d10c761c14b69822b044a089c19483490e6238fc4c9473192e6287c1c689e68e5f3eec82a44ab937224944cf89a3128612ac4cb472d8456089c11481e903d6541a394c22b04520dbc1b881eb0f0e3ad2382c0eb0d063ad237dc899122d19c637189288baf1a8431c45d58cfa0a7a2e7c3471b25171e3c2877d30fa0dca241c3ef110e225c2418775291916660ad87fd108605ecb3181332b8515c62788fa08a870dcc1b784ed8caa3562270c66d00390aa614682a889532bfc32e8b0087c316cc70643d7ac72041c9db806900ce4f021e9cd3116f2156469643d18f1a1dfc38c43b98dce186219dcceb070634a2187c1e319f5034e00c84c881234ce41b9408d80221d043a2862c805f00ec79e402b8aae15842ae8d62804b1484756401d8f522162008c02f01a600ac008894506761e9c00e830f07ae26844ca89af13565ea40ae91d712cd007619d802f00221bec4d0801d069a265200ec9450676082406995b91172239437d83b9134200742cc868709d90076a3e802f01a61a1c01580110dee00942e383d10b9e00741e983e1011a18ec048900f20223f84799901a811b0f5c1dc947b1342251419d830f01190f861eb89a1128a0cec06987a7005e00ac008834d069659bc4f243d78df60cea1eac2072976255a19dd8c900220cec28a89b4867726944da80d30d0e0044c4e833b0922128c4d49823124e0aacab783b8867725142518598851317b41f0418ba3824a4c13b9216805f25144c680d30ce20ee401782092b7222cc9d987a70316075c0ad815d0e62639c144827b2979062e10480d32b7222dc3fe8542805f00bc4da408d81a600ac00887a72cde53ec0ab815d14020d2c1d5402f802200bc28a84a9318900be008989d05a200ac0178025003a63440a884a3011a168c0c583d506761384499987b0102563cc3982052a690f562e3801d05a209042eb802f07aa0f5ca7682cd21e5062ec6880110946168cc4e818b0ae2175236fc20d2a191a363d395d08bab007401782d102a20f441eb8a27129e289451481390962455c8be84d9230513861e8813909c217540408935096224da2ead8831fa913861e883d307ae41048b1841722ad0cee00885d70b8e17541e885cf07a60f5c4a9895512b212c419d90410e2e63a4bc6418b802214540c5801d005e0b440a8989d07ae289c4a78a25026a384c1c098b489571ea4aad40d38d1a13844de89990956249c36f89a5128a00ac0ad958f040a1ffc9a180f927fa034cc4689a8895712ac4a2815b005626d4b12902e8df700aca8b468d8d1a1b7e24e89bc8d1b1a3425289bc8d1b16644a244e18022)))) (q (q (ReplayFast.packedGroup 6 0x1c08e8f88800f00ac10e800708ea379208ec18d09a6178c60f886b10ce1fe446f811c8b1f12ec07d858d088a2c742178f31031a5454b148f891c3e3b2c26f8c1f10c221ac433883711be599a2c6c4bb088603ea08ec18d09be011408e802b043a16342c793ad16fe5cda25dd4ad01f512c6b028f9c88ef09fc7924307a81200fcb0241f78b9a171431d41e78c0a23020c6c9ab01f616342c896691e1503ee07d858d03ee0cc43c085910f1e251ca1d40fb896203ec0f381f708ee39340c689631b7a001c099830688ef258c25880fb1b7a36040fb81e7023a11dc37b8717163a001c739841b130a137cba04477a87607da07dc0fb007207dc0f3811d08ee2c7425d943b0b26596207dc02b043a26743c489631aee047432480fb10d6206c13f8e7e8f13258c6bb81f703ce11dc003464989be36ca2c9c4130dee3a1a23bc717287507de0fb8d9f0962397c01c811d0056087423b85f108ea0f7c6f294f71f0911de015847704391496409936d1c8107de6cf802b043a07dc58e841b08ef11c478541f79356164a0fac5c50c7107be01c8e8683cf07dc0fa81e703de11dc209852488ef079c0fa81f703de11dc292d6591dd511de0f381f508ee04740fb859103de163c77584351dc23bd4a1d86f7135111de2588e471b1207dc0fa858d0b22079c0f78eeb0a363824a8a8ee70072047437b8477131e4e4c77a8ee31dc21aac20b974688ef00e408e802b043a2c7400384bb1b9e3a1c23b841b1dc112c629284b129423b52258c58d0b2219244a289990a4a04743c487810b1a16440f7878f0b1e1c745ea897915ee2bec57e8af909624e447b38af12c520dca324c525133204743c0878f163a1c6c6e8968717a914964cc858d0b22269c292851b12f216442c6851b1f12387c2c7830527ca3d9c26b8ace8a4b269c29289990c91269e3c789990f021c6c38e858d0b222512292c999023a1e042c685910f1e163c6c48ef5134e146428d84130dee1c6c21d8ee10076149470489a9ae4e1a9435584c31dcd149608e951505fa3b9c2929746934f26640fb81f503ce07bc77544b1823a16442c78af715f612c457c499d88e2363a4ccc999060e258e0158475043924de220863e860f079c0f781c1005608743c487810b1a163c18345938826164c4ce8f30831b16342c887170876145a0b0c2832825047608e81611ce60bc47c489a91dba38cc09289a705a200ac10e95f7287637dc38b800682c304744d482d10056087417982f51c8637ec0928161000e57dc6de4161823a0bcc4d3858d0b22063472f411d935226cc08e96291db904764d989a91dba0b440aa896313660b4449b823f02c200f44d78b1d134e26647bc8ebd1b663c8ca2683cf0236088404c811d297e244a4d7c2d127f524de16893fb0f1207bc4b1837513660b4411f8b1d0976269c4cc82d11ef237dc75e8db31e4651341e78053122624dc7d488611d424d3c27495910d4a0c3416449639366269c4cc81e703de26c40e089af163a05844d8825705a235946fb896327f636ca4b1c1ab134e2664168811d007a026c7bc811b079e08fc791944d122621844b187c2936726bc17a816093630b4411c49af85a205524d3c9a705a23bd417982f51c8e3824a508160935b009c13749a9934e0b7416d82d91c6639cc4d48ed4935700ac238821c93533bd49e38e72934f0ba44d389a905a252841738e329353269c1738160934f0b941748e72934b09dc6f649a38222500a4d0c33519b9267e565833f17ed25e60fb81f503ce07bc4bc499d9b3e105c785499b8c1a18ea4ccd3c71da9265e0d6984a932b594c2314993851a0aaa2c9c5910b2660524c8c04529250f76022814328020f724c7c5910b2610c4c0a49858d561ab44c28e5a931b1b442db9368930b58a4721498385c65e5a4bfc623167925f62f1804507c525ee08582aa92f33bac6cf81771c3d1dbe00a97e680571e2401587812eb50246be086f880570244015876f2ca100ae2c6858f005625e42a78555172925e62c7858d00562e442ad8b8a8d231e9c348476f812216342c7876f274a2e123b7c58d0b1e3612325c0db0cda1974a154583893a0aba292c6a50d561ab4a1a8ec8831b1c5c28d40918b1e25e42928091031a32242a88c82831b156c2a78c8e812307bc2a681e7038e071406789790a4a02dcaeb858f0b2602442ad854f1a8625ec10680db031a192c2c185a08c971e8c3d58d672f5234420c6c78903de163c669837f0c9633e2048c1ef0a9a079c0e381c5019e25e42928d472bae1e24048855115560634667837f19ea192e9bd8372831b164c69e80db041a07bc0f381c7016e1e040c68d931a1a24042c1c8b9268627a20c6c1ef163605740f381c502661e242c183311c4e25dc1b9876f19ea0634b1340918f121e040f7858f1a9e0e641c98387199234240488cf08a4b192c292858d0b22163c6458c8d09623212292c9790c9625f42a681e703de07143c4858d07320e4c1c389830a4a15544bf8cf32c9a56724c1c7890f0216340f7858f19a2343c67b80918b9e364c4fc80908c9725e42a681e703de0714a8a81c70b1a260c23984691e0e192c3ad8d5509b23de24c1c58d0b1e358c3ac8f7892ff1d647b2497d8b1a16442c78d5f1ac612c46aa497b954a156c55749798a9a2c7a4bbc15d2ba1047602f806102391d8e39b876292eb) (q (ReplayFast.packedGroup 6 0x1922046c7b50d321c34046496592ca5a2a5a5cc8516963222152cbeb17ba302c60482a5180d3b266098c0d0abe2cba762c27f04e6427275ed5bf16653ae65ba8b5707262d7a75ac36b025a0b3a5aac37907222d524b4c96906113aae5658c1317ba2f246068c0702b6597a750cad317fa0ce45f04e9d843a0532378c55d0ab62cfa376c6ed2f72176a200c6f108013a6e1da811c9a4b0a048d649df9d363faa1e9c3d313be34945be4e339c66468271cc2811c713a6e1398ffc9d0f005400f955504793a0e2e085cb2dca08f273fc047309d39ce012851e9cbf0a0413d8fdc9cb7284c0c98ce69c9b05941ab4e479efe09e413f91ae93db27b483f4e4384f6424a71fc273246538e613d91989c6709cc8fb4e1f8caa09aa70dc27b2129384e32a818c93cf279c8f34e0d9f623f84141901c9c1309fc85e4e0597ee545c6064db38f6a1c643c88db29bf741d4b974a11800e284408e4db38f6a1c64bf48db2947f0d6451f4df78dea05b419682f92d1537ae142827b213d3796204840b0b82590a6e8c28504f248626e7cc8b089e09f451c4dbd99160a1451c4db38f0a251a1b6c3b702da1bd408e836d0319369631884091d2e572a6cfd68b0c623ab26c7cac315920d0456b4d8997ae2b641a18c409b0b0da41814d81956a28e41418c8a9a0701e44974ce79b02340c1c38ce69b030e4c1bc8cee9aef1acc1844b7587160e5c1cc8b749ad31adc1814d658dd205ba53ac20514e9353e5398081165d351e54680811821253626e90268cb319642ed4745815e09ba3a0c7450e822532383c7a10e0d350e3d187991ad11e562f685f10f2a47d25c6cefb159d11ae235855f0aa22e32694c78d0efe1c72688c3b5031a2e462c78b9083e71e440f9850a8ddf1e143774d0f959630345978b71180d1bbe32c86ee9493007c5244d0d8d6250b2684d0df0dfe438a4dcc7b9137133ee003840e99f327341264cf7acb6130a645cc8b1f6a106c8684cf5a0964b1420d931699e31bac1a4827099d71eb44a24ce1a6a608ec00a8a2699bb19241294c8f840607fc5444c8ba182432c20c8fb299070c7c0c64c5989b60f1a60fc3c709be515a4d0ccb313422c325c8c7410bb52e0ea9386f10bb50b7ec3682df293647a25bcc5d304dd2dde26f90e296df148491285188803100430c4b1f8836106494f92a9099e4a8a537c20914dd107e37f841e963b288c8254b1ba82e3eda57fd19322be106c7ec4afb89aa137c86d4af98d622af6095942c955f418c83884d320cd2a9655284db09ba49f2552d27909be4a62533c4d92295299626f84dd2581298e307840c94c329848ae8fd7082e45a2530ca61083610547e64a619f9610648a94a5fa2ce456c20b8fd48ddf1bcc37785da94bb004452dc1990a91296613785d3059d194e329818c94af5ae4a744a55b0c24b12528c5c31bb1293e7f391e508364732526cf551eae106c71c4a49804e05ba523c6b32671291638787150319290e6ac85c310f5290635b8748947f579c28f4a3d8082283a51dd487028528e697494672056105481b444fa39228e42278ff69473105420b8ffa946f24ac38d4a35a1be5b9c8634a33aeaa42ea518c619123928be50f878504e128b639e8a1e945702a42a182689453029c0684a278b82094a512c615317d288e0bb918894431bd40b689631249287e3d68760943b094c49781650239286e3c2877b0e35284e50d8a1316dd286e1c9839116f920a605488292ad528667c5839107262cfa50bc6871c8120a60548781037201cc4144a1592561642509c39d1a05284627c840a941f178c7c74a0d824a00c2084c10901fa0472505c91d0ebd281e0b4850c940b04a40b74a039a0e0ce46704a0188da00b24ffc5eb0bde465a3c1c7910f061c72183c283060d073632281cc93fb1acc16545418a8227da4f1c9e313fa434c13a922c93fb09dc141909693f71a64b6a49f78ca6118a29fc53f121527d61b6826e93e300442a4408d876a02340c649ef81360c1a4f6c28113cf09fc87044618332118405a42dfb0da0bdc16f926693cb11842a249e3a0f6476413e91a493c346ac840827d23d9277e2af855116ed2776ad684192c55276e9ac813089c70af427149d9831a001c74549d790b20a7a4eac28d1291273e24294488ae310ac2b849cd80e601bc08e49cb8bc24d2a044c0690112019c3c042b985c60ae24e4c4df0f9e500414449c7804e05424e2c1b502390f1e1e389c5230613648ab49c5899a133c8b049bd815e04724dcc6eb2d0126d6109948e8e431ba4289872093675cac7f3494f8bd608ba003c007129d26c6003955c92cf001c4b3460f800e183a1ebc00707ad26be00396a09357001cb55453b800e14ea4d4c007307d269e0038f928ccf001c333499d800e58fa4ccc0073055263e0039816930b001cb9146ed800e1bb24bcc0071c35258e00396f48d63001c3584947800e5c024a2c00727ad24860038eaa8e3f001c38f46b3800e1aca48fc0072b3d20a600388288257001c095481d800e24823cbc0072abd1e3e00395368f13001ca30429d800e0a723c0c0072781192600394328b27001c9e54591800e247a2c7c0071039163600393988977001c9cb421d800e4e2a0fcc007271906360038796823b001c0fc40fb800e1ac4768402b800e253c206400781f612ec2c6842f088a3cc458e858f1ece) (ReplayFast.packedGroup 6 0x21b613d91a889c325dc66543d389c234e2177c2ef20620bbc1e98b9d10da26867fd8d0f0f726212436cba5157e405c04b9847010208ec2529017174a21b4948841b08e249da436c0970c7611c430589a085df0f4c2a691cb05de2f545e88bc915861e8c104949d117222fc9a1885d10da2f1c56884a523ad2b465618bd104122f245ea863f17a640bc824971f010219bc53d82a1176d0bbe8e582311b1e40dc8da82ef094a46ec56b8ad314d60cdc1068ad115890bbe8e58231206e18fc8cc8ad715aa188c98c82ed05de61a42dc9186a333472c31f8231236a40dc6c7834323762f948cc93ff26a608ec1509033002a1704711840ea333466411851d794f60a8c040933f176d472e1e998ad0d7e186c8e58bd123ae1a845e951d78a9a5c5c32e8a1f17ad472e35f81552332472a8e9c471206545668ac8bc88463025c11d8230a397025c11d93e6a0633de481890169a57025c80b91c12522106c93b8d2b04fe42da8e4c65d0d1d40c6c238bb3174a12943b5863f25212b463d182a30926388c5608acd20622b428ddc3431a8d46d682682ed05de3f9c2dc8fd2a06f40dc608517d8f7245f28d7d0190eaa40728b3c60b0c754566565833517b9343e55f8335173d1e0e07196a487a70f4c3c1809704751e0e1e9916722b10f4e3c191af27fe4d4c11c823b02aa005402b85c103921d9c23c8d0f090a116c81983d31a4e4c528d7d1af23322e728d7d19917aa46d435091aea36b2f5431f91afb0d20a04a234783a2ce1afc0aa878322b34f9c8ac51ab9fc20a0480e4783a3562e748d598ad1a52459c8d787b9247e078c0ef871d0dca1e0c35f96990d4225140aa8fa90556279ca708ff7053e37649e18094a35f34a4c5682af0f6a2514af751ad85023f9a8d5c6bf234b05548cc517d8f6a0aba8b3c4a522fa18fc8b393ff26a608e411d801500ae17040e484951a1f10348198d0ea2cf12948be91a50462459a8d2c4a50c7e363c10b83c5233240bc98c93110eb236228ccc2e505d247a28bec10b233245f45ce86bf02aa08c28ccc10b2f4e3fec8bec6bf02aa279a8b3c63f205e4a42166ccb905993fee7fd8b9ca2c71a84157515bad320aba8acd847202d448e3a08370a1a3046408d925c8b0704442c18092a13f09fc87549edab6e30e24f3c9e7050a27b284ed73b2395338e0ad8ce2a12f012c0dd81b7136128c6a1c8a30a0eb144cbcd4c6998d2070c6424e47a0ea391a84ac4c7078d03fe07f8c9ea127424c17982d924a1424e8e982dd236942063d3879b1aa941fe83e90c9035e418a83ec1b10356456a83dd80b0b0122760f4889ca0ef2feca8b8c208ddf1e34377504f97aa2f0c19e8ac2a087421428d4f2d808a525265cc1291e59327e10e8150878f32e41e384dd193d41063758718a06f2f241a18aca9d37092c1dc453f8a7e3c2a164c76d279104b609681291d360b22817cbd52f122f225f2c33517c93f969fe94272b753de65d994b9157d3b76a9d8fe51ef1194e3d98edc8c9f193c3294ffd8ada13127fdd4d7157d0a764c788770539363e6c78ffb068a5b327fdd86f18013fde4a28cdc996f0e741c88cb68ddb25141a746958d2a1bb27bfcf7f17fd3f96a9d8e7909b64c7a7eec92b31492d1e5a38c668f6f1edcb4b4fcd857a5cd27ddd0dd035646127dacb2f18260e245f54faf86ce592c1674c2b9856306461b9031177d3ea62e585c30c753c8e32a8f2304dd3e7ec2d92c28b23060430c8590886701b421997d89f2f1e143bd87188cf71e343c386bb0cf539ce2d18e7283eb17340fa4f93899a4c127c7cac706fa2b627c5c66f10953e26960974923c53e165d48bb5157e2ecc5cf96db164925fe4bf8b3a9f032cf4620838917e53dfe3118c009ef34b4426e92c89ecf0064a1e4b75917a4d6cb0c489d83c20702235c59508d520a644e88288113007c0444b558ac25aa24b0c2dd12c10f5e22183d692630ca4498437796aa0dda5a8cb7516a12d561c58b54939301144e449a58bd626926a1c92d2f49260e26f898293cb1e846a1419d833a279275ac7a328c525be1a5896e84871adc75a40a1848602827b2c5892ae13d7e01d95689eb7191cc594189844206222a3c7a30a8d36ae2f48daa9eaf1bd4aca4925ad8624927aac2f105e645427a5d12309be48d27a4d2c1258e13748ac4f33a4424b1c96289612491196619486589e630bcc16e91ba86570cacb618164993f134462c92be960b172c00f8250933f267c5e44927ad86249a4d0d281202e01849499277202e470494085eb082e1f12199c9a1193e2bf41998b04993f0ce419f8c9e9e5b04b408e4f258652037a5f4c7b50e352cb65968be9072a0dec5fa4b2d967e5de45964d0b98762ff41ca8b3899e73554679837d1a153c8e1b483088cb319cc32c41a1927a06820a2c14528a532e6a2b8c1f25710cee19d8cb89e2f05a427880789e1704ac4d44f078f3a5c2ca4e410f871e2ed2080c10f020204725c1cb8303192d0662b8b41189531266328c4896a32d44b5b8c709deb015cbf54eeb9a220b3a773c9cd04a13b8e48f826e9dc31e8c36296c128c52d061ca8b409dbb1cec0c64c91aa2e324276ad51715cd3b460a3814900612d1e63e8395168d2d461c7838d16a13b2e3628ba8896300fc2584c0997462ecc55f834517462ecc55f8bab1f2e2ea2324cba3157e0ce45cf40a18142))) (q (ReplayFast.packedGroup 6 0x595433693868c27579c2048e970c260cb212ad8a71661009e0a5802715420954077899312f64ffc58d8b71132625ec9ff802704aa03bc58d972d318e28145118abb0836288258dd01725224a4c93b91fb00be5cb4c1842558296264c013897b06020aac1438aa127fe095458d8b7199ea2dc258dcb1b1a572814511841b15752dc698b904b258a482c2f18a2096375cb450298c71446165c412886911ce2aee14290c694470a147db4a21af82239a502c28521bd1fa61428b1a84ab405c94892771bb647ea013c10b12f621ec04b85c127fe264c180814b05560abc01387e904aa0a4c14a8a0519ea511c6084a0580a608941808ce5029634ac256847508d212343b3882d00ee3e8427193a114420bf41098fb530d6188c7c047e9804e0c0415582af12f6264c0a587e9060228146c9877f053e03ac2564a05afe6029414f868309591fa643d80970b86014c9ff822501525b5c6ec8a050fd240cc582402786020abc4bd887b012e4ffc4c9814b089228140139485105a138c55d904b2466511c56b8bf314460d7417e926495774ffc43d85c100a608941808ce50296123c23a8abb0ece4e8451082fd042661ac8e2865d18762cfc5b88c26804f052c180897b27fe264c2248a05055e0aac0298475004e364c10998370efe275a013c99327fe0c040a58449140a0aac43d85c50b82014c67297f329c2009c0528abb053e579c3c3819b1c120c12502c2af10f6170c2e08053044a095405496d7291237646c98213123e1fa4993807502d22812695c27b246125ee4f389930216052c695830105560a1c0a5897b05a239242398e56949f0a045274e49a62e412c90591e70f9639242cb4e57a35a0a048e691e50122467a4bdc2d1202e4704948818b0f9646ec40891fb269e165c143897a93270c0431f849f06023c444c988cd26c2005c2fa91a528be10f49ff863f08260abc690826f136a423458e91891cae4382846c2851f6e426c84651a5a16e0a149494993860218fc21b89e70216052c18089930c7e104c168964f05024b124c9c30123ce264c43643278d060c9a4c9d1cd0bd23f9c15582870c7e104c4c9919f085a4754492cf7b2a362092180c6a10d7e052c4928301154309ac6904301924a1a84180814b093a348434393ff1542469451aca35050a33d28d2d769054637f42718b05a3ae2b2a550d017252249dc20d91fb252242dcc289276924b1a8418093ff094a0ca4672814b10f6014c2e080971542127458282a72ed2241481982491f421bd451089250196086a582c4a50f7a0a8c6c994e104a12a86180887b012e170435093ff029612748d286a3160a40cc5504b058d461a6c7648d93054e2414582829e9d931294a70849308192a8605b84a52ed2364c23a84930ece2a84a23827b1d9248ba8d2c87b0b86014c2528329015202541378a530fd2241284dd0c7163641a487184df2ba93486690828504f248ca690d09b04f64382550cd211a6a34bc55093e916f538fe8e0964f24ed0c06180814b1a5709ac436c86d050238fa436c86d23cd0c0618089e693673f9c20c91d4860311cc180432781d60a7a180c301054e19e424e814b0d4226ccbb489052066579c582829f1a56172c1938dd89a57124c20449b39a563812180c473094a1ef40a58d93092611d434d849d0d4253841948ce5247e07844d985f90eca51548d2873d123a0cb418086192c12142420549b38f7a12940a58d930926127416891cb19ca47147048b1d050226ca8ebcbdd067a30428e5d1c124ee593c3508d2a960b579c0f893bf0de60cb2135c28d1ec20a9c271826b160a09a28e2cad314d62acc56c98ab159946ee1468f61054e138cafa51a580a238240a380cb00614666bd482a6a17b0f140ef94229ec30a34b774ea59d4a0a347b04e43807601147e4467584c60aaa12ac67505520a342718e8704a937466e88e43217940c66728e09ad664d9c0918121021255aa369c6d31c1247127b5ccb9059d3b3e21b8ea380b25e526c4d8a50f5a3b3a675c2af054e040c14f46d385023daa366c10b1c8d16c636985b10d992d26add93371c051f2655997a915910bbe15185ba8297052c24e82ee8463036c751414b84622afc1188bb10f92052c1188f7905de104c80b8ceb25223bcc5d98b9d175e20449be8b492bd64a04211941324ed2d2610487a12dba2ea23e4c14b04623de417784130c362ecc5ce8baf0412025cb49945f0c1647ec94087fb16921f22675c097047647020fcc0fd03f12f96b3b82d28463052c1188be517a233ac6c789eb164e0e14c318bc499d75d146c4865d26362f5437f87592e2d2f960a5823123322f946c789eb15662b5c675813b159d33ae8188ceb231616e48f44ceb8dfe33ac9a9815500ae461a818c2ed206146660a582311b1e0d0c5f289eb072e2cf2818c14f231533ae176814f21f92f961cc8d888463052c5f2823117aa2f445618943178d2f961188ac3206227ac5938bcd026e053c8a44ac59c06036ca85480990122b5c19b8ac490130d0c5f2414b8d7e0bbc30d8635029646648d28bd1315a34a440495ef178e33ac1c98bd6901362b43dc876117a62b0c5eb865d101246d62478bcaa3535a640a751a5a34a46660a5815527cd40c65e98bd70cba4a4a687c0a913430a44b78414b973a26840aa814b23812b465d48b252f7a2e9a0a5c14b1739) (q (ReplayFast.packedGroup 6 0x48be28a8511081548b68798bcca4571ac4a18519fab6230fa822d78f20893af675e9888a08b4aec26792d0a0474c7c96484d3260d333e8229023099e40b2664cccf0aa233227c9c14f21e53af675e84d9233d3af67c992c699a7153c2ad8cd28d6b3af46104371a6b204c41b8836f0d6a065a5fccbf924330824c53520797c22b4c61b8bfd02b60f528fbc1950a89479e39e89aea3bf16ec1278cf90c2218540f481eb0a7e14328ead1d50261475e22093baa3ab4d649e44fdf9fda0b747ef51cb876260628e2cc2707122fb27f2c79b1fc946eeb678d769e633cc48f782d924d946e68dd82dd237146ee93382d923d104b609682caa35b0d1c2c151a5864e20b49c4519f899e4ada4edc9db2c1138fe098830887a30f444fe90f295eb2f5457a8345195d198671f8660a2ff2f14593837b178d44b6bb6947322fe134c8ae5039a0724bac954841925a1431605789f4935b19541b489ad13314286b5390a117a92abe5578afb95f6431486745618ac22ce24c5c98b17494386153869b053d426e5fb8c1307262e924ded6090e8e04c248ec91d0ec1039e003811d0056039c018494f815a26f2236c5af08da253a846c0192851413e4b1956a968f04944bc4a1394262d1a38ec4a10e3914ee279853a9fbb06549f84671973e2ed45d08ba9175a19c45d54f8f9472113c13b8ab48e3f5c5438f4f8182b625c2087cb4b173a043c5d1471b8dd61c6a778c1c508ea070238ec6a10e3a1ed4bc84e5fac164a6c3ac92968fd30da43f44c45a7fa311407c43e78dce0f9a519c2851465277e72f89de9dd3252423c4ee781022b226b4cd6914413b06af385189cef3f4c26f904c96ef2ddc8344ad195a223f2552ca73151e0e2453f46fb8df63bc2533caa52282299c8a84e139cee384c6ec4e839d06103254cca932a2e2a6274bc0810955395e5f98ac7067a2f62724ca8901022b4a38ec49d0a421c7271fd3f907bd388e59f8e09870a2fd26e5cb311af70e7460e4d61973a2a865508bd69a271acc182484997662ebc55f8b25176a21245cf4cfd9876545c6014b4b9696300c1c58bd696432ce41ce8c3a86832c8467e8341161933f61a1833f1a2533d630c8d1099370b7417a912c96432f54659834515f90d061a08b2096e31e1430c4b6b9752309c1c98bfa96970e641c98bc687c30f7c1f08a0e94d308341018a68963b0e1c5954b1b870a33f2574c39d070e2daa568d3f90e9d2aee2ac8d6095430e745934a5d9f1e2b2217bd01f05ee3f2216bc6b109850b5616a82ed05ae3f7a16ad00d05aa3fb2511cbd7164e0e245e24a21860658ec18548099012413a32cc329076a34443c286590d660dc24c9c7571911262e54180bd165d1fa632a87488dcb303c32e8c12896702847734027804e128c25946138c62184a295ccb90595130624d863e8967009c410808e8843106c0b04403850228e21f3c7850dca19621f2c40300f109963058cfa849747a48f184cf23b9052e132829e804f108435f802702961fa2117cbaf2a2e2e8a0a5c71d0842009c0a58baf157e2ec45d985850f4e08bc5d2862329d24a4482488b3292e611c271945b05422e845da8b9b1c4619bcb648baa845f009c5d78abf04121c745d887a70b0a052c117949709c62e84125945b05422ed45cd8e230cde2eac36d95dd2a81092e38e802717622afc5d7842114f25e8c45b88b31136221c260844927fe009c55f822f292e052c2718ba10966009c5d7871d176229e4bd188b711362afca4b88b3110e13047568bab0842112410482ab0492092c4c483e508ca0f9c2388ba914ba35ec5d644b3804e2afc11794970e3a2ec453c8baf2f4622dc44d88b3110e13047568bab0296138c21082d1175e2ec453c97a3116e226cb228c9b0db622cc45c88e517421e9c2c282ab050e14ac30e86210965151e341938901d65e12259c8871316261c2478e4917522e9c34484b329965774b82452ba3ca4124904868f0bd600e403e8dca845f127c38e802717622afc5d7842114f25e8c45b88b31136221c11793ff089213061f696451c062eac1ff8ba6845f009c5d7871d176229e4bd188b3110e22dc47d8abf202e01f421092910c421874774841304121e9c2c2814b05a24704117881126fa223c4c9842325020fec77e815d2b56326c2a3897701b6532c3ea86ab0a5613024c9c41302960b4471f471d88421afc013871d0fd32ebc55f8bb312862e8a38ec4a5004e0a8c24e9847175e2afc53c956717662e6ca7a80d92949108630d80270fd21a8438e83d9174a2ebc55f8bb104121e9c2d08a21116e21e42108495308d1c763f4871d092a1fa438e810b0d42009c30d8a2113251c7635081f71f5218fc013832902960b44c2382af055612b481287b92f521a0c38e938908ce116c8238a231fce10f42fa8fd31fba136c5a54a23af8a3b0481f94431fa51c7631f8ce505a2182c31d85f50e3a41347f386e903ca103c26980211a1a40fa510cbaf17622e9c10494c6940b2ebc5688bb093272b9c5748ae30f4e19b434994cd11d11fa6013861b175e2afc10486a1176256e445c88e512aa1f26336848f174d0c0629f811c804f009c35f80270602052c4c98a0513ce362421e87e921c22c748c48ad903560e4c3e447e98fd25702502c14b0602009c466886d119a042c15797a928960c2a4c9d293281a233414091c092f7) (ReplayFast.packedGroup 6 0x56d47dd51e78eea55d28f2c7ad0302479c50f517f8032539a86ec07502dd083e104820f15e537ee98b91e521bd324644e899d113a247a5bcc31916f131beb45816d16f32de408e49e3992231ba423c9e31bf6211c25a4b4f969e31b25a2cc4b2a2e315229ed1e321ba27bc977437786ee14f45a2917ea73b13d455e47e98d661fa40c6539983564332904cec3240128c6300860524111d7e3af945514614e5e30182469e4b3c9494651dda376063a4f6c9ed1c0947368ee91cca71f1d1414f52f18bd65c94bba51e5a5e2479296cc49f00b540fe81f95f325b12d065a08bc8a71b183c207538bae625d729c2d68b2b961042978c9ef25e1247619485f912392e4e5c98b3c8e0f519438353838816102400a9792a68f102c20480152f0527b64f68f7e92ff25fc597533f964a2ec45d78b9b0aba580a759cba317522ebc5d58ba11d662eb2842d08527414bb6b4d934718ad1e563ca93c4a38b47145994227844e01dc0184f65a5da3d9499f8b24a6ef4d64c31858094b31b9452c535b8ece51acb9f4a59965e303c6028a5918194d2e252863e930326045d651b188e21d9a52cc203314d152e25a91b1083637ea1b3c74701c2119c2a540af815e32e41b38a588343618c0d04c83852a320a5bcc0af06ce2de4166452b997214aa99bcf3725c74b8c96885e7259d4b8e2ef85e125a541168af82f525a53f7e2f3866527f24ec25a8cfdf05b20bcc8064a6f96a229ba7d7cfaf17392d065d28397165d29be5378b408a5714acb6783b498c341146b04b4598c20e045a252bb850a4aec777804110d61f9478680c5035645d295dd15d2576362c9684b63a3260bd499149958eae28e2058c12f016114f65b1917e816302c429e8994a4c737ec25a841913c5494e2f285e10bbe47d24d9d2e31366498c8f249b393660b84802841924a547ae2c9863ea1cb47ac87252f5a6261d5c98a52b9acf64152931c2e124c547ae8f5931d13de4bd2918d2312632258493149edaa2e27b2841c28521051dae5d9876b174931663c58760969b047465c8c58961b56cc5a6474d8d121d324fec43f13f92a7621f8b0d040a2a7290ccbb50abe2eba5ccc37f07322fd2265d34b164903ee07d969109952c6e3ec831b30152ba65748b1b17312c3621f89fd161947be3ce85a0a3af0de41c98bf49d732eb45d785511769386e70d90cc96e31d845b8891c996f01047d54a6f996e3ae24fec20d14dd0ed61da89fca3870d34157425f8c9a097a8acc0a501d941169a58399167d408e84696b29f5f2e841c18bb49ecb0e5c1bf8b2a9e2f2f2c5e89219158534fe1e483cb25392c0e5818b088de316142c4858b1a7d1586378856118751d763cc875c9d8b063430c80109d370544a94933699d341148114cd38f421e6c5cc4cd1a3860ba417291ee991b32346698cd70aaa33425f2c0592a9d2bae5f28f5494072bac501464b8f36192a632c3292571048e091980698b302bc7d746818d023a6a60fcc1f0a9a31624f7c28313dd258613d8960941b33a463249e58b2a2792329c6a123ad052e1d9865281cb03940a5429b8ca20a6a2a0c0b10a8108ae1158a0c9d5745647554a1d844e2872665c0151e2d24fe1e5893e93bb1e8c4ee491185c62442664c3af1ec9307e1ec8c1e98b30f6462c4c8d9992332a5c9cc330aa630e25a6cc93191a15645a64b8f93424c1a4f8c9f10b8a50c255dcabb17262e642a88b8e95d70d1457542559672095459d49e19d8a278205ac1e903e202d29abc1b1035e418286cd06b21d2135c86c534b87360e5c5da533f87022e82992c92f038d2d8e1cb837706fe2d8a674c38b06fe0e646744d67a11a4c9255dcabb0abe154c6b34b7396e60e5c1c68c6a96e72d341c58b72a66f0484286525d824a4972996d32924f94c469d0851aa4bb51e492e82c6a61715ec0e44ed59daa2b7a281c50302394c1e4d6818ca5ff5dec1a952ed964e2e741c28bc4a5d710ac9c44a69841229a214dc29b2d49340e99593331a06071a8e3d1c7282649f27aacf5505ca0ba417391049eab3d548e382f521e9333e66793f4a02b407c80784d3202943f665c82c68ea7633cb5790fc8c2320b49c4861089df1b6c0ae875309dd4ba68c2931509ae4bfa4f8d419032a27c2971d2e320993b3600c8eb79d6e173476647318e620d4a973c0192bc90c0627a84f306014b9636e815b27390ed61da82c6a5bb08540e04c3198621ad2801c41520054aa695481c8a5b70814a8652c38e820dca95fc14902d24a3295cc92919dd47ce3b994b48de31bc435a4d6ba572462c16d926695772aec6b54599841216628ded1bd05ba47ca95cc2f505ba44da95bc4c31df51c0e3d18702a553054409181c6a54b00ec0228fc0a547131c91583089adb4a343b749f1a86250642e689f099df07ac0f181c096cb271c0a88165024a0cba485c31906360dac485811c96b32d646778b6516f933be1cd838119dd25a68fb93f08c2316ec126861100de12320c7c18f12d127964f2879d0f4e35b294fc20d314d4a5e65c8998977719bc3368bbaa52b126c28d528fa0720bcc55a45378a6e26128eed1dd09a647a21dbc3b705260c74946c1bb036e047293fc34b0a41271e00b89c6a3ab5a2c8ea8ea6816b02d40b445ef8bde583411a525d8d6e56721b5c11d06d60b32924c4f105ad48d639d93e0a467309c599839b1799)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa140d5899724a217a40af88e70016026c04c886124b648549a789d502aa555c8fc927127970a1c7294997847e13ae4cb925109d6499a4cbc2ff227e4f2c85881ab24e60a1416883a7201a499c4cb841b082e49c47b89258932f17a489f815f001e026c4cb925b08ce49b27b8c5f50c1610c47b853cba7fe49444669271074e403417f913f006e49cc9e1827b242a290c52c82871bb647e29e1c8cd24e24ffc928841b27861be43238861242a4d3c5218a59050e165c8fc53c39e7a1d6c9a6c47524d90e9e9398ed9009a0e9c13d8285047a4d8c90a90b10b8602a46ec81052fe6064c4be81bd136125f6c0e8582874f4fec93993ff24a2268c93885df00f60cc416882ff269a02dc43d81050b8225f4435886510a24fdc4b584752fe64cd493681a30eb62a6c1d393c30b5d25f689f897d30ae607c20a92672c3649629a6c2ff227e013485881ab27fe49444d192711db208f459285c3113a4d349e3826f0e8a04044b553c7936a160a9a6c5df242a02640af9319882652b2963d13f1f030444b1b48d181324d343f08f80919f026446588d1119e4dcc3f18f81a7ee3b4c06383891bd9315e82692c708364c62623cc47189a315c62a8a911f022b6a65bc3df11ce32da9e2c045008241c29e1d4cf0415326e64d96ff22a14f06af385bb2e254efe21585208e371eb438d532f84920b3a62cc767251a4cbc62c443f8cde336a1dec43f077924b6194892ca56f59cc95b53b780be16f29d2c5f313354e3e4eb82aaa717042c0e4533f892259223b1c7632885426684c83e29a070ca468152df8c263a9a2bec57d0ecd4aee01f961f105118b6aff952f1bd915263168f968a0f142c283877d0f0a15244d44c998cda19bc64c5231a85a3af225dc6f506ad12661d98499097548be0888026831f173c0c75207864e12b2485c1eb03264e3a096c90b025916b62e285c10b5948160e48fbb164912e6088804d097103860e580e12b1547760c394b6a37708143254d65928a359287cc5351e1528eebd482ae92e3129404947938f3a1e4c4b848579172075ca6447e78d5a046451d47a5ab461e4e0eb94f2868b081404087a5068a215cae6448381b64ff424187e6852f0a5c3c950df8f461e7464b4f259e4a437a7d2d32b029d3c9617f8f2502160d341a390f91bfe279c9d54f25893204cc1d983310a9a437c1a682ff1f4a051c0df8f2502ae128c8dd89e717662ebc8728abea377437c1a690f989465daa875d0eb0f4e43e2875cc370f4230e2872c209293205ea7d2c499042e0ecc7d2814ca1bf0ecc24c821702a23e96081821c9d97126410b83b3193d126624c805100ae279c24f82a102660cc42528abf17622e6c5d2866f09462ebc104868d2e3e056c5d9834b173d12667d2849f00960a8402b8059002a04cc19884a52776437c55f8bb117362e945ce866f1d960d2c5cf815b0d1a2ebc24c922f251d3b2e5d28bb3094a2ec476596e0a1bf129424f93bb0782012c028805700b2005c00a813306625d4c1a584a3092a0a841d990df1b02298c4ce8e46a1bf12945658c0f17ba30340ad868c9f4b127c02882a100ae0d340a49753094a279c3b58ba909464cfa7cfc99d03193c362168f50925b24b450f4e878c8e0972741c757219d057e020815f2a2537de28c8a078dd2281a41cc5e7107220ec41b93f70b7e23b432f8de58c3a1b2a35acea1240d15862b086b499735ed424e8f1098bf4d1407a4c098126009a5a6c60b085a60ea596c7130d3a18fa58fc18d063626ba414c03f23650a6614c88288b7b00e42de4abb9dee3c3423d95fc95731a8449b42e385c63e9252cc28d04d6555a518ca31240a4b7a512c1ff0c9527b60408a8e92ff020476a431f863e093a2cccc0d159630442cc8bdc9237304c60385551815190648d8c5e88d7333c58f8ce8857b273451242a997fe070c61b41cf8662127c251849508d60d1c0e782f927fe0aa499a85211b3e3794819938a8553073c9ff849508d6127c25182f902160d1c19884a501de0af410895a903922274154852108ce60844f68f9f262e437c74692ba857b128c2358347039e4ffc24a849f05f20aa46fb851f1bca40cc50942a9894a0cc415486312749073e085846b068e128c18482bd0632073c59687670ae630220e7c3090632128c0e78c0888d71254251849f06ae085c150810b08d60be49ff810314b219049ff98630a4237f44bf4a59992214844bfd3b724611906252864127fe29646de8ab912fe212255cce871d0521266f590ea8c8312943b58b25175e2ec45cd92192c0511ae08583570542085c24a82d1094a0c2408183c1197247748dd82cf30c611ac08182b1092a128c24f84a50c82391c4f380af14b228446c0464189462122235c10305621254251849f08e2119432088491c8e2d341b484a513ce147c52c84fb031a19a4235897f92fe0e748cf446b894a03bc8728b21157211ac55d82092e3d4ede2908d2098130d1c1848e3f06364ed49d48c08a76b1484b65851aa1d743ac13c923aa46312943b59230a7572e7c5d98abf0b322eba9d2c025274930264f38c08a5c727b46fd49118a424122326d2e325a64acc8af924f244e0f34326835d12214e96252851f13da48c698b8f9f24612bf63be985c841f083c57e820719654e7e13682690caa4f324cec65504d91bbe999942113390cbe377832e9f77) (ReplayFast.packedGroup 6 0x4dfc01f864501361164a6a80c70a462dfa04fcebf1c823bf4af584812c5d021e215863080ef46b4a1b40718eb62ed2006c077237e3b6404f881110324dfc3f1886924e6021c92880471c8a3644209800d24b62dd480686f9082e49c493392590d4201c40619261099a49b423a85a321620a0c55d40c38c16049caf184f1098a171439f9815090e1632038c09f103221a403b91bf010e49446c88b75201a105c92c92670df249c42098e451db244fcc0f84db09e249b4c0a88d70b46121c3338516801b021c928809f103221a42348467216249b493380c324e200344d8900c801b0ca404f881910d2021c92884692162119c9368077237e499c0619271304e49846c88413001a01ec20b810d24b2007c0388ccb1bbd043620d841724e22d3492c4087810e11cc8584087a4e6021c03b91bf0bd6027c40a93f710224dfc232847124b649b404d939525761564be140c380ee46fc2f88d4b0df2364426d900d082a4b1c0369258813f01dc8df809f21625dd4939409f80ee46fc2399251121201dc8df828124e5021e03b91bf08e609fc858400d810e49c400689a320190036006828d242a01dc8df808724e2027c93982770cc60a4c06190b10466042c08680a700ee3b643c0830921e62e72119c0870d4249c2086ced90212610c08e40c3810e49c4006828d242a0a1c03b91bf11ee0b440614087810e027e006828d242a01dc8df830305a609cc5ce409d88566102043c00d051a485403b91bf04e609d403b91bf021a4034006828d242a0a1c779881126e64df445e809d24b203fcaf980871dfa0814aa9409d80ee46fc086900d001a0a3490a82871de620449b988bd24b608cc13a90b1015617941498ed91db63b5c30b887724e6191c12d800b013e02742de867f01de08143c0913f02e2202a13ac077237e1794006828d242a09d4414881126e60e9c939423388361194928410d80ee46fc006828d242a0a1c9398e6f2162126475d40ff8bca3bcc20c8524810f179420c80610b79003607f8077237e0034858803f0a4e49c42f2810d010e485487992731f3a234440a40878466403403580ff227e0034858808700ee46fc29392710bca3c6c879896b035603bc23b40ff81fe4034119c52724e201dc8df85bb24b2043477995f3102603bc119410d801a2f7207fc4b11db2012ca2e810d01fd12c603b830905a2003485880870a4e49c403b91bf0aa64034a2e80ef139e12c22a9c2d10a4e49c403b91bf0e4603bc2a9472385a2149c9388077237e1f2c4098233a6da08ca2a9c7230aa508ce293927100ee46fc2f285bb24b20aac20c8a16801b01dc76c8233001a0c0c1848051054e3c945148347077e33e2006c0771db208cc4cb81f9227e00340d7934c932f0b4487981f983f2359a119c0771db208cc16990f3037206d41538f2519f22734155831d092626aa119c1a300ee46fc76c800d037206d4515921504e608cc1818b9c84670a9c5ce834719f10036737900d0a4e49c403b91bf0f96204c9b680b70bca44fc184800d02ea16ec5db8b9d24b20a0420c87231c8235f475f400d80ee46fc02185e50f9608cc40c800d0fb6021420d847324a1154e2dd92588a4f5374039860d049e154c329926681871834293824f29ba030c03985539b7e2ae4933452780ee46fc93983a709334dcc408977481871c1403b91bf24e600e4077866300ee46fc14185eb016e3b64043830701861f7c9b983a729ba0a9c03782170aa643cc08e81b709310e9e143828d132d021e04d809924b6275490a407780ee0e9c04385272d3236ac5928fa1216206ac0a7913e9f4301dc11c45278a4e36ae03b823917bb42c44e7c28524e5149e03b83a71ef24902043c077010e0554938408780ee4fec1d3871d074e490403b93fb201a08fc928841b0bc616e4157913f01de05dc04343f387be2344432407780ee0fcc928843524cd13ae220802687e749cc27590b100ee104c2f48b75201a239c4328035074e49049338441050a2344938921501224f4a03bc07724b236ac5ba900d074e49041f992710832180402d92510df2149c5b68bdd0dee499c9d09769301a147a1f9cfa10bea01dc92c8b75201a49cc1d392410bd2105c473886b0fba0fccbfa913e87e7105c1f9407796ea40341d3924100ee47e49ff89cf24a21c7404892710bea459a7d0c05b24a13dc63059354939f01dc8fc8b75201a0e9c92093ff004e4944218809124e101de5ba900d09d642c493983a700ee273a6d5cb75201a13ac8589273074e0174030805f24b247e44e7c82d0c2e4e84208847b1f42104c4e7842324b64944b0798c296eb5a0c93349b182224e6a4cbcebb2429154e85882851db249b43ad81b10c5a2c9490a82130ddd13ae0858553132e014c93983a71db221ec9ff82af0b8649446c98213060a4c9c0da8dd913624854806827b09d5154e4cb83a724e6014c155828727fe494415780d10156496cb6b8a29016e4854182836f104209ec0998ba1164a2ebc5ba8dab06c61e9c2a99370932f0e9c18283a7044a3b644cb81b50372051c065881d0e39265e939944b242a09eca0a93ff201a4944275c03b27850e9e1d3900d09d6265c9e69271047e494420b92591ee2499a9e6c99709d60e9c806841b2799265e9b18996a7a729648fc53cd847e49424cbc99709d608e24cbd13f09d60e9c80692732162)) (q (ReplayFast.packedGroup 6 0xca499246b786524b0a1b5c6b706d520a6672904e90271e1c4d647c58652448a393c521181116f642b95a28ab32ebca488bb28aab01649a4452f8f421e6c69a44e9a1b213a404384d121b513a626784dd20cd10862678fd087f343fc1fc910509a247821fcc4cf09ba43ea1f9d357217206ac8a542adb14e32ba123c34b054d06a61a682ac831325fc54c40ff8f8a3bda043d18b048e441404380ff14b2445a07fc3f3048e44142109161232e5a0c7ed81a9232a17d40c480ff082e14ba1f9c42122c2465cb418fdb0352465402f85e927d603bc0c48247220a03fc4668ab9055e055483897a91315021e0c48247220a5a0c7ed842122c2465c2f480ff2256021c88b81a9232a17d4466863b20e2182c13e916d082e0fca0d4c05f007617a437c841b0c062184c2793eb089a2db49a7868b040a58cc7614091882e2492043c189048e4414b418fdb0842458407f8481232a1be420d886126fa4dfc043916d00c2180404840878ab2021a0c4c247220a5a0c7ed842122c2465c2f48413088210ac473919522da2184300806126fa02461fd83f9232e10848b085e911ce21949fb886b0fba218401d83c91c6238bc5078b6d0106113434586890db6036c102815d2c6a0cc40489117035215543228f0103122964895418989d2062439394448aab465c2109161079238bc8bc888d13aa44ac32381888353465c21091610bd20f2432d8a59225609f427490710d4a06a44094247ad063f6c2109161232e17a41238413088210ac6c8919522da218c30085bd00c24db4b27888322a20d0c2264247a32e091c21091610502504a123c24722f210848b096831fb600ec8cb841b082e46548b6860b105241c423a9191139e19142f491b31496204440a937f27ee3c041e3855509e2114c23d84089053465c322842122c217a4141809b039a20a497892bb232220443a581a30b464dfc2c085232f85091eb418fdb232e10848b08247232a20f420b916d0c161214204846908ce13c48388c1f11430a0c525483d884245848cb85e91b2221ac40d84691b2a41c2123d19708424584123841b282609dc4ea912a8cc3106c2f186608ab311ec2428e9922f110862108437147611948bc84712322465c239907113fe0732297d16722d910862978420839b026cbba81cd0c8a0a0c95d855925e11f16442881b114114be8cb847320e246549ff91050506177c779881126fe14ba330d3eb00163d7a07fc0ff22561f1433090708f8b465c41e8fdb149245843438f5b08361f12330ca71220a465c07f912b0c8e29248b085e9107a3f6c01d8687119a465420d866094e3465c07f912b0c8e20f47ed868704ee35c207fd197107a3f6c34386a1232a29c488282472fee45b414080fe94e329248b0883d1fb61a848ca841b00761a1c52c984f222d29263e2919708e641c4524912b27fe4414141883d1fb61a1c12380ff2fee45b2524ca4908e641c2524d1970c8e09f452493ff220929268cb883d1fb61a1c6b84a3b80b6441250bc0492f3920f6252883d01251f1635091948b7b0cc41408061007216f48d987c52a3203fc10288110f4258d4be34a0d8cce164c01343f3a78a0fca41ec4432315204e23491788cc309ec33047dbaffe22122f2c467271106a68a883c900f600ec20d86f90122009c430886b222e4df49bf8a5922560884b0c80a31d32148c23d808722da180403083fb0352004c273883d230510867ed96832315091e88b89cf084241c4123847322c110864e78039114220449bf85e5232e14bc21091608a5f11948bc864501364aec978845908e215648c842478c06017c01c88a110224d3c123881326da20643ed85e50836220c0418a71276e1e8429749cf8502465a3e3c0610f8e57aa4cdc273247919ee33d848c815702ac811481d964a322463f8a9727d23212055c23905fe33940da81b901562072283c031000e05a47428506903b259c01340ab919a08e417f80ab103a294c155481d81560a9a3a4c71d055502ae11c8147037206d41948ce50156207411c82ff0e3a28ec3a44897912e574244cc899265a4a6244cc8992516134c93c4899a652133c93a4749865208e467281b5037201440558929023a05a4192d2950a3902ae1948239037233940da8929023a06fc17e80a9015655f4192887b0b8617143b38749273a47da192c0a9065208e40dc8ce5036a24a408e82fd05fe266c14f887b0b82566c9d0832511320abcbd489b19042146a44ccbe91132146a4cdc0a9065208e4494814705fe014414a880a932f06fc3b3492395b22f9c19e8c408f771eecae4490999ca259a405c7cb1b26294c3bf938e8f97438415740638082018a3c0c1af0e47136c022814328020f8a29fc53f1e1643e408e87d902da09bc6ec834f252e005c0e3936126d60c22379cdd90e8a0702373ca0d19561d2c62483870726328a342c0ad053626742c9467f832649741b74663a57a4b4c26b915e8be30a4434245038a06063224cc4a509322b22170d01f05c23ffa2c6c5ed0da1154e9cc915e825b1acc096419983321322293c5272d3e2c9a293c1352db114960fe95588963475c9b2449997fe2fe45fe40e58bb6248c07244818bea266a23bca49129d0c7e37386f306a902863c2877d01420c7a1d3c70f0a3909d63be831b0769096e3dc834b310908ce4968a2e821b502440c87e31022) (q (ReplayFast.packedGroup 6 0x44d446a88db013601049bf886908b20f7c29184c3226e13c4b4191310203105c7e3400585fe079c9ff80870eae01dc2f382d1000a1b4447988ef10d24fdc332864520ca3bbc8aa400583ce4ffc002854d08f1001617f81e727fe01dc04382f905a20cc40029065226645540a98041037a44848b885a30ca645d4b418fcf0df2106c430886b14b24d3c3ee910f00be3b0c5d7968f0109001617f81e727fe01dc04385e70eae191433288d526fe5f4417c82d10202418c82f8005023d040617f93ff00ee021c2f387570c8a199446a82f91cea11ec23791ad02223a54a3b940b0ab244bc8869153044604022acc0411e7a104c049446f85fe079c9ff8077010e179c3ab86450cca236c43482f90662156423784788ab344bc7e386f9226e194c89d446f85a2179c3ab86450cca236446f86cb0dee236c43487e3079a088c0de87d30bf61b642378a590bfa15647e186031fad156604d8035018e156437c8603221915668ae98590b4615622fec5f50bad11be3ab85e7223a17f465b846f082654fa2fece0122324484002911c83cf11d40f3400587921ab411187570bce191478088390fa6235446c85fd0bfe4dfc46f86d10d96134c37e861d0c3e0f840018005104e1164c2983af06c2243c57241bd8eae179c3238ded11aa4dcc41b81bc88df44ec8ba912705770d7439641e78ece0bfc043875700ee2ed20dec6ad1c1d054e8aa84d922e504061e581e680ef01dc17f808705f20b4414293ff19ca2964080910d20c644bc52188cd10f61ab4143915d0b8617146ec835b301606f47e58597104620ec15d8153022a13248ab410180ee2964672828505fe021c17c81010d5a417c8848a43119a21ec143913b0b8637640de8ddb1f8d040603b8a5919ca0bfc0438757050a179c17c82d10202417c8848a43119a21ec10f82872276170c6ec81bd1f8e106c425937482030bfc043875705a2088c080803b08de106c42583e091c31b44a27891288df0bfc04382d1020200ec4af807714b24ffc3ab85e705f20cc447688cd10f6444c8c685c30b8a3764c05846f0c0a45a44ae8835a25a5f7cc2c446f9bb20d6c05480870bce2384896846f106a19148ba48ed85fe0a1408fd06d0ca641a2080c28500ee0bfc080811f1dca23347d5411f99ca0bfc7eb906d020a25ac43d81bd2cb9040603b8a5927fe0bfc0438757050a0be41688225023e3eac82d804d1d2a180c2e185c50202065e088896a82033394137980b11c22abc0cb84c3099205a40808f6691c30f242f386d111da23cc73e8869000a23f208fc3c900ee296467293ff05fe021c3ab85e705f20b4443d80a90b861714137835b301606f47e18603023e20d432284691f9d20d61e49835107d047e043973d1fa21b4408f8e7d11d906f617f81052dae064c4be81bd12cd01de13d80768fa3179c26c87550da101de17f883510f6170446687d127fe021c2f382f905a2446488e875704461ab41e488e11f8a01dc883860308d2448432285bf11be1634b418f4a91c30bfc04382f922321ab49ff911d106a0b4401d895f08ea4492425c3c90bce196c37c886110ce230446f8de4906b09ec142905c8fa309ec89346e59fb2402c82b89c9205514ae18e8cf88a4b2f5c32e8b9c887f33bc6484257850209ec8d141dd893e009621f802503ba5e9a10bcfad050a3faa0eec4a30542129424a81dd181e2eec5d282170dca4cd45a042179596212c60641dd9e4a0a841d98217004a1ee4252849502060d2c295810b022223845ce8ac317961f447238bc302b62edc12b8c912a462c9c41a81fd0a4a07745e2818712b22f3a3e8d3ff02aa1f42470d0f327fe05549a9823b002a17042068853a0720bd453047d1aaae4d4c11d89751b9d10fe3e880258946009206ec2791649009615084a5087e2efc21f84a5187a10fc2528c3710a653d44598887116e23ec3fe82090f4610fc06e84950542129460c8c2b29de0fb44ee802517c5214e21f84b5894a2b5221fc0dd096a188c3d0849505422eec9d188e311d2226c47d885311c2305c5698bbd2cae58aca778c29087e2f82470c2a1092a2eec9d188e127665c7c1049751157e2b04566898b2e422b1a25ac0dd307a125408581110542129464c8ad721d630e460d8bb317820824a748cdb11664ecc443952329de095c1f68419096a4ffc6e7443f87da009206ec2a1087e271424a82a1181a30442c28c0517722b2c1d880dd041253d445993b3110e3bb4a9194ef04ae09644a88beb0faa060ca1149c5894a271415086e5087d271624a810b054212944e28d331a5e2c5469a8c7b19320e1c1048ced296a15342af952116f5271660982a1138a12946068c0f13fa23a445d910129ea156c58949fd97b62ee24e7c1550e3110fe2528c7715c231e4621876b041210fa4e2c4a518ee2b8463c8f8b1885262e085811113160f043dc89ad8a42009a4c5cd931e4a26d23e8c34d2f4d1e4637b85b088c3042c0554029805211823c5c7d1148d039601480e4839b17ac0e645f18ca217c22abc55723b90af63c882bc86d71e2c1b548138ef6204a044cce501110f5e67283d692ff2674a7242758f1a09d2492c06f3051223654e859513f9220e1e68d3e81a301440688695837233944e241f999ca07e21e8c2d107a10f862ef83e08037006c5b2453b8a763432230c01f08c107ce0f98694907b) (ReplayFast.packedGroup 6 0x1fcc9a793f7272a022c52c92032602290a2acc759000a13742a68767184d002611189830fce1ab400480370da240ac810902911be25843228ff50b7e180c52c8ff08a7f06bc0024537a33e304a0f6c6a103d9142e35693d4898300f41e941ed83da182c2fa935c83db17d443d81ed086e016a1e9c037008a3eca1d9c15d19c507b635081ec83e7235c77d41ed83e61c4c386871706920d340f685f5076608f4a3a8ce5054e005400c80e3093e044c7d4976123d6047414f816f0a7e22921d9d1c303e70ecc2fa863f1e2207cc0f6861b05fe0f4c2378937091e08f400b826f1a422812237c213038110ce3d389c087a718fc24f82ae876718fc24f83b3068e0aba1d9c63f05f2602c0f6836f07a607cc17f83b306ad0f4e23c848f2c910ece4da942f20f507ce0f9834d098107ce25182ae83db07b400b936083db1a840f681eb03d2077c2fa861b05f20bfc112833107660d3438b870d0e2607cc285864f0ba63ea455e84790cf6127c24d8efb0a9a22341e943b383da07ac0f481df0bea186c17c82ff066207d431c945f126e18fca2895cb093e126c2478abd06ae3bec5c683b3078224821d9c54108f215341d98c231842082466d87751edd0ece6a98d571a76360c55441f383da07a42fa82f905fe0894198834d12561c5c38981f30766164c21985db0c1a27d4675443383da186c0fb86b10e7e127c24d848f1df6486c44684790a9a0f4e5fd81c31aa2070c1e943b383da07ac0ef85f5044a1e1c30397610bb6123c35d80b10a6e11e21d0d2e909ba1344982439facda4d6a15bcf4914ca136c98a425f835e06ac87441e78eae179c4c641a183ce16dc7ef411f8bda04643568e3481a7013403693ee811748a413d92d280ef022c03b8105009a08f42e285c31dca4ffc99b91ad28ee001417c82ff05a211a4b418475012650542c1896b1ece104c21781a3042625f4abd819504de13241e38a3121a23cb4326827b2441022e03b81052d060bfc9ff8475009a08f42e285c31dca4cdc00282f905a2024ca0a858312d63d9c20981a3042625f4abd819504de13241e3811e80ef160c1df83b305fe0be402693ff047a170c03b9319174a0444045806900ce04741e08f6712d617147729337000a0b4424796830936034c0d181c9136a3a341378efb023f43447968f3281a7068459281ab01a604dc40e40d394da2bb457193e915cd021624e897080ef52b4088804d047a170c9ff82f905fe160c4b5807704de123cc0593c730c65924c66847880ef5a0c6904005a7fe0bfc043800505f244f43568085069a160c7ec811f23260d2437b82d122be2bfc080974100ee463c269870f0e2a460457f91930bc244f4153828708ea119c12f85c10b9a263c11e853501a5097e8af8fd922ee32dc4309373269e097ca0e41018bc20e82042c39f1c9e0e7c029823d0b820bfc002811f020211a48bb915f15fe10cc05b808723260be489e8fd9007617841ef886110d6218c9b9934f056e1f749b6830d04be445402f89cb309e165c04286fd25b5097e52c824f22520a1c1ae80a304bd10ce17f80051c52047c08081cf073e021c8c98fd91c9e2bfc8af85e115064624215916b00c24faa1cfd3ff000a0bfc8378087023e464c2f081011fb2457c57f8433073e09ac88a8603196e28f44308687269e114698082aa873f0bfc080811f000a2bfc8af8fd9006a021c8c985e105f244f4168839f061a0adc228439f810e17848af803507be0d5c89e912906ba218413c9373281e45dc435885107760e7c0d88467231d10ce17f8101023e001471481ce856f20dc9a78ec3056e445452c912887431d6426c88e082035a0c080415394a221ea08fc6530203001417f918880ef6184ba0400585fe021c16885e700ee1d5c0028101023e0f640a9804112be079c1d085af11b6236443488df07be1b2c20986f7086617d431e846f1b4e182430584a50ab2024cb038a5e88670bfc043811f02a601043ab8077074216bc46d886905a204040f3895f000a10ccb4184671cf21be47ea443385fe021c08f815300820b44080895f086600121d0c2ff010e047c168810102a601044af8005074210ce2339184874317f408f815300820f6408082ff010e1d5c2f382d108660e8437b834d0d96160c4798a612a9110ce2fe811f05fe021c16887570202054c0f3804112be0014219842b08ce1d9c73c8fd50836304a1d0c5fd023e0bfc04382d10eae04040a981e709a601041ec8005089601dc2f3968314c23cf41ef864710c221ac431937d0fba21449b683a1223e449c7e2809f0cc10e86343875705fe0b449c081cf283e0e8415745fd8d0e0bfc043811f05a21d5c080815303ce01044af83d9000a179c2fa846f07be219c46f86cb0dee07d431c86090c1624dc2acc08723fe461429992b688df104c31f863b0e2e52b4305916483cf179c368944f1ddd054e08f8101000a079c17f808705a2119c835895f00763eacb419068823f0bfc08f81e727fe418a08fc00508ca0bfc00281e7010e1d5c23381c90ece41f459f410185fe021c17c86ad000a0404232912e820316dc03b82ff010e179c3ab82f903ce1ab482f866511b621a435591350d4a0014020889f07be44e489b84132c6260e4278802122625f64080400583ce0bfc043875700ee179c17c93ff000a16dc35286ad0d56199482f9133225e)))) (q (q (ReplayFast.packedGroup 6 0x54bc56e4063801e07b403b800505f20bfc9ff807900fa4b4496990cf0356018c041c54d0eb61d9c23c81c9093e127424d848f089629dc5cb8b9517021a24345958480fb07b49ff9337000a0be4006811905a21e0403c800505fe01f487481c92642097c2c1407d85a200140f682f9001a088c08c808327fe4cdc03c800f0826615c435808b10c24d3c9b98077093e1274233807d21de435c05190a314b21144848407d8826615c431936d10d61f943ee886126fa0f2401b81ab00fa0f74009828509aa026c06292f30856027c96b408b879200dc876878103564c7c009809b08ce4bea03cc1ed27fe4cdc00282f9001a0464168847500f2022c3c0931e8117003c20981ed27fe4cdc002807930ae21849a781a508ea127424f808305f2003408c808b08a24832045c2d10f0101e60d2846908ea003c24e849f00a607b49ff9337000a020c01b82f9001a046403b82ff05a2089496892d3259a4ad40d7875b0116050c15d82b7245210acb6b830f312601e4497981d055d0696234847503da4ffc99b82f9001a069496992cd256a1d6c15d8a59245106962348475001e127424f81ed27fe4cdc00282f9001a104cc2b886126e6069499092f90146296491c41a5800a0be4006811905a21c8c0d1887b055e53842e0982c81070be4006800f082607b403b800505a2415c041902d086a4132041d0550bbe0464c2b886b0fca1e04828847508ce3efc041903d050a026ca8940a384f60d740518e8682bf106cc274117835e06ac87340c7844620fc1c287d2801f01dc002805b022e003c0af80c70356001403b805b022e003c0af80c7034607b499b82f905a206943b392c9259a492c96590c90eae088c3568469255e0f3432282bb1072488c17180a92dae0d6c1c2837b18e20a8413441a5800a01dc02d8117001e057c06381ed266e0be4168847508ce433c86690cb214a430c74182230d5a0f34322883905720b8c18683850fa6180c300908b034e43020afc03d006e0f4c23a9026818f0be4002807703da016c08b800f00c64cdc17f82d1018e4b2c967902b249e11d423382230232433495983cd0136004c43a88d311ea4b142d1815f034a3754285805f00c20c3490092a7034f184431841a58cc61b04b10902b1d7e4a9a0afd2c50d5a39a436592bd0dee145c27384f12bd64a9a063c2f9000a01dc0f6805b022e003c031933705fe0b4406392c924961d5c11186ad023e11a495783cd0c8a0aec41c922305c60d6c0a9411fa19207242c140c788ce11d417c800500ee07b402d8117001e018c99b82d10eae031c14290cb1f66429470d90c304d6088c35683cd0c8a422c41c805f0c060b8c407835b0fae4f2c6fe40c785f2001403b805b022e003c0318757164a4cd45da4063801a4b34969902d0446046423a8467006e433c95a82851e9e0f3404d9229018e29643ef963d2405003e08b805b03da01dc00282f905a2003c00682230232069403e806308ea047c98f9051019a1be4430934f308e09ec91c8a4314b20a1c2cb920c80c70b44002807703da045c00782f9001a088c08c805b034a01f417f80630392160c874406385a2001403b81ed022e003c17c800d0446046402d81a500fa4cdc17f846700c643b47df86f9083621847968b7726fa2bec2d1851909ce13c4af590d480c7001417c800d0232088c02283c903da4cdc03b82ff034e40f4142809b00c6544c0af973d0fbe315c81c937f0f8613c477b805d08f6102a0d3c00505f2003408c822303da4cdc03b82ff0662069c97d828508362e920d3c04507920b4404d801310d6221447e88e7056a1be477b97c318ae40e4986847b0a4620d4278967c80271fe43f2801280fb01141e493232642415c37c847508ce21ac87792fd0ff21f9404d8013827a004c03e80c0834b069499081ab08ea43ba0d2c1a3001a4cdc08f825f08ce020e02281ab034a069c86b90ed1f7e37d437c841b10c221ac4329373269e1f749fb8da121462964848805f1ca63b0c18891cb0105047e02984750ece4c7c828841b02163ed451496d706dd003e08b800505a2137c9d8886110d6219c41b87f911be003c23a811f0ece07b403b82f924d249ac803841b0eae304a007c0052762219c46f886b0ff2137c08b82f905a214c42ff87cf001e42bc85487570f22581a007c00509be4ec443587f905a201140a1800f0f9e1f940f69513050a01dc17c926f2016106c60345ff800a4ec443388df10d61fe4430883709be0be416885ff023e18260d590ae8bff0b4417c800503da045c29884672762219c46f84df008a17fc30490a7215a1d5c32285b115a21bdc343977c8c1306ac00245ffa76217f643388df10d61fe443088370ab3137c08f453f817201f40094531a76221949fb886711be21ac3fc8861106e137c08f926b215604fe14281e6822f07b402d933700ee001417c82ff05a215343b3853f0ab213040e48479089617f426d83e30e4621ac43381190236045c3fc88df1156003409f85ff0eaa1f44bcc85b10ad61aa4298954d29e917fe937900b0eb2106c5be45fd898215343b3933705a217f426e85ff249e1d643f345ff8eaa2cfa2fed0cf25a6160e1428b248ab314fc2a6876703da016c99b8077000a0be416884690ab2003408c872325a24b4c81692b50eb600dc045813d021627b4609408ba5a61d6c03b902d0fe2) (q (ReplayFast.packedGroup 6 0x5bca12ec2052a01095e4ca9038848f3394b1680ed193d090611a800d05ea44bc7e3841b227508d616d82dd010d08967bf8bf684433394506421f8f0a2e420f6c1fd2541073e25685ab0af6053a0d3c1a703da069c14881ce83db339438982fb0b262d1c39e8ce505f6049413a878b168e2c6c3f441a785f6049413a81ed043e0bec0d383c106a1087e672831916f2253ca44828f01ba1a7c78841ed877e0d620e7cce505f608a4153868506960efc76590fd011a0aaa0d3d3390f161a640fa41a5ae3e188c8f341a185ea1d5c0d04175850a4da2001c35d05b217ac3ad8647074a21344279373102e0974001823482e300142d6824082c70c24002830482bf17a49e788bc82a718140328047043e17a41e48d911cfe028ca09964f10c2196c13b937d269e230445883fb1ef6565ca9183370566058c4198312829b00ec0af414180f6009a09ec4d9010d04ee2f9860b084e18ea08fc33f18cd046e15381dd0555045e08b827f050a47d208bd087050243ba009c013247a09e48774101967602f45d840f3800a08e206ecce505363e7a06bc213069d031e5678ab302762b0a060c6ff010d02fe5018b03162d027e0258447013d028e2f19564813f4b9c0a640998eae5352045c08b050209cc894408ba20609ec8784083848e093203ec2572e5101e65958b37166a4e4459c405f800a08fa01ec11720de06c48c7403780fa00dc0c9805f2afa4d8c0028239047633bc4da93410b5a1f2a01bc05f244e001411c90cd04f2017c9138331000a018c9b1807d0106022c92793c9013e0d8c96992bd0d56457c08d8663034608849678099007a3c4c01b87f10fe601749a7888f0fc212fc05f80ef01ae615481580f300f21ffc5e1409f8cc6329a045c08300be489c0028de681074d8c822407d800a017c9139363047243342a980dc80f30c3418b920880bf4d8c02f92b3000a08e42a99045283e01e459381c9136a15fc5a5405f80be4b1203cc00526c641145ce405f800a08e4866809b00c64b3c02f8077205629649b1823b26a6555c90085530bba170c00b9045050e09bc5939375291e26d43438211055d01de00293fa80bf00149fd841300c628e402f936322bd017e8158005047243340d58133006a296411d93532402170400a9045043e017c20784f1006d018e0028154806f4af433183cf02363752009c27b050a428a007c5f51ee10026252863f039d00160028009008a018c009875709be0b44007841303da3cdcc2b886711be16342db8ad129160be401b886527ee079c142807700fa1a243d086870d4e1aa413d82ff093e126c041853100f24842041c4751b9237344628a8711665e8c610407da15a11d493440778eae522c02284df30ae219c46f858d0d5221949fb81e704f621ac3fc984d115621440d789910ad6250ca7a8365074500de2fe98568027003c20981ed00123cdc002985710ce237c43587f910c220dc031807705f20b442ac926f2016004c0d7860908ea49aa009c41330ae219c46f886b0ff2218441b855926fa137c02283dd275a0454932925f002649ac01b807d2e4e1bdc0418ffd0a35020e27384f12bd6495a03ec6a50d7a3a34a168513170d00de47086a51d1a13242b98b888027137c20983dd022a1d64080808b2f31002603181ed00ee001417c82d100261374004807d266e40ac9278759035e00da03ec0130a9a1d9c031800509ba0bfc3ac807c806f00dc3f340098026002403187550a9a1d9c00284dd05fe01f60d78b891c9e0722004c06300261d542f3800509ba003c0f6807705f20bfc1688009035e13043f3808324990026002801305a20be403b81ed00c606bc3aa85e709ba11a40049001006e0504923807d11b623643fb88ad11be050c2b48919022a022e29186a5099101f617c846905a2001403b81ed00c6004c26e85e7001e06bc3aa8009248a191424e849f0a9a0bfc9b4827b241e01e615796d710f6084c18798930b86247c37940138026393c03180790bc2004c00282f905a2022c92592cb0eae11a4957807d05760d6c0a99222811711d4009407d8c8a0f3411186ad10720b8a03cc01303da393c23a92c88027004c03c800503da06ac9ff90ca80f3004c00782ff00fa018c03c8757000a06ac2f082f905fe0b4483f90a504460464356846721860f3432280c71072180c30082b921164304186882c80fb10d42388fba80f3001408b82ff08e2154a009c063001e001417f8013093e127424d848f086a1194238876703924c4c3ab8b81172e29dc5ca80db086601e49774013800a01dc26081ed266e018c00782f905a2004c85290cb1f66432423390cd0eae431c35681190446104c861842b079a1914860883900c2180417182b9118616fc406893f06c20d7c9fb87f510e611fc23e865f027a57ac34581751991004e00280770982018c007841303da0be417f82d100fa4b3c3728f191e3a4b2c92782230232119c95983cd0136004c43a92c508564a9c03087c71dfa37543e187cd08fe135c3ef87f11076030409e82e3057203cc0b8835f100e171a03ec00503da018c03c807d2562119c964407d800a018c03c828503da4cdc03b84c10eae18b46c58ce5001e0be417f849f093a047c23392452556088c35692ad08564a7444186010fa6190c90e82af29120aac59283bf07820a442ba8f0a80f30a14322809b26d2) (ReplayFast.packedGroup 6 0x42f681231ee6134c73284bc82470fdc20b8dad022200042f68289035a3e442d1842309be38acc0295890096048c0dd82e28847161c2c281cd1a9a14cc7ae41ad8002161c2c2889f09b2219c4558565034606b4c028e2a87ef010400085ed0512162c2c385890b0a5fbca548f5d1ee6108c7c8889f09b22184433937d11561b441fb85651b5a01740d681112b1238aa211c5870b0a168c2998d2c883f11947a94289882600041448423086a110421584431e3a3be499b8f151b1a162420f8edf2c3a21d440d84cd1c964d8c7058005050a0bd45ce44239f060a2420980010b1616242798423088a10dc21c8f3b1b5201841fb887110fe3bdc2328f58888b108c209858b0b123be478a84451b1a01841fb88751036009c01a806309fa392a211c423085a3c52279c28908263c2421184391e5e3674b0e887510364ffc72e84cd85063bca144c4cd0512104c00085ed2fde01042798f5d1e7e041c26c84671f2113ce2f697ef008203fc430886726fa22acb0e8f2708ce5f6c79a44cd8512010420984cd0882110c79d8f9b1b5203fca0886d0899b104c00085ed2fde13342c585850936123c69c4289882600042f697ef08560a2400084cdafe2119c7a64289800217b4bf780410512219c7c18f4d11565f542338f7c86270c4c2fe944309e614d40c644b9822235d2229cf270da260146cb42458b0e1614be641cdaf9e4f446a541618bda0a24a0288630b6a4dba083c41505125044b0e4049903622ba007c4d909be3882000cfa70002003c2158f86801f00040248f63090a003c2c585870b0a347468f87a908ce348c3ad8f948093003c0248e71020e3c842f497ef2fa237d443f886530ae042c0558086820f00040248e710846016a007c001009239c4209800f1f46104c0248e7102c236c420d810682c3104c0008049097239c2000c0491ce23d0c000841302c23e8c20a810682c33d0c0008413009239c44d18db1082e041e02d8f208003012473881611b6207349be886100020fac79081071bea08de02080fe8003012473881611b6207349be88cb046e3a7c3028fa30bbe000443a87d7048a18a41438687023508de0248e7102c236c4026806b27ba110c7c34001809239c40b08db1039a4df4430800100ba569c07f8f20839b01342c5858907ee587402e8fa3088a4f72083c1611b620124738858b0b12041c0558087039a21849be83f72c3a017411b8fa2839b011407f41618b16162403083f710e221fc0b084531be905862c5858900c20fdc9be886110e221fc01a8ef71ec603fc2328f2081ff17a41ef4049809203fc79081611e86105cc2486d082c31b2c6fa80ff1e4205843658df50b1613340e68f62899b012407f8f2108363e8c3058f8708261b2c6fa8283090a119c2048f9509e2292c2668f768d971b2c408937f08a75f4422946d18b161624030841707ed1b2e02480390bd60a048d940ff81fe11cc6fa41cd8fb63bda024cdb10092268c7d140ff88e211947ca81cd1ec501260248df5007e0a0c2c586cb1f2a119c07f8f628d9701246fa85870b0a1d6c0d885672ffe22ba2ecc6010b16162403291b30bb20ff2024c04908e63c82024c04908a711a47b140498092041c2c585870b121914229887d26fe21bc4308d9108265e749ef8f4300ba01ac1fe86051d3d1af60b1830b069219920bcc08104ba53e40bc46a58aea1a9235dd00f28263f82359c007081505fe0408205116e22e43fe934302fe075c12e46b1893a0aaa355c47308911a9e0038f508d4b421428c46999632604c5c243798d322ea456784a318420e4c613837917da1cf450f894318491a7e45d89008d3307745fd46858cba52d233dc5a708f9199e2f594d3236510869f9808708423f521d0c3a125d2021c267917a811f128c047452b99ca14aa004cce5001119966728f6a8a0f3394283450399ca140a330cce5193d197e6728e9c88ef339423b40c399ca030a32dcce5129d193e67290f88c9b3394377443f99ca10fa323cce523c9190e6728b1e8c7b33949c6463999ca2de2096cce5025918b66728c6e815f3394057461f99ca320a30ecce521f903ee67280fa8c1f3394762460d99ca2e3a304cce5260d0c0667283008bff339495f45fd99ca48aa2e3cce51ad916fe67291de8b5b339492445ab99ca4a8a2c9cce525190f4667283d08b23339494b453b99ca14ea2c6cce5168d0b5e67282d681cf3394073458399ca204a2b4cce51a2512ce67284b28ab3339468642cd99ca0b322a9cce5212d099667282648a6333942c8450b99ca193a26acce51fed13066728f0a897f33945c1447f99ca35da23ecce5142111466728cfa888f3394531443399ca3372213cce514890fee6728cf887bb339450a43d399ca27321e7cce513b10f366728a1c82133394084402b99ca00aa003cce5000d0e96672860e874733944d7436599ca26aa1b1cce513510d8667289a686bf3394333435d99ca26621adcce513090d466728978866f33944b1431399ca1ac2188cce5128d0c26672892085ff3394359412b99ca04aa17ccce50f2d0b8e672878885b733942c9421d99ca08720c6cce503190476672811c85b3339457c42bb88b64e2215ccce5036a3b440dc800685630ac40998162856b16e4002923e827b136c09e42b399ca5b3c358429babea3ba213bd8470ed63de480d425f83e2))) (q (ReplayFast.packedGroup 6 0x133c7848e0b00da3c12030c0b100920004061806109b2134c00797f11b463da4036d637300a01a4033869480c3030c058804900c23e440838e2101563984023806c820f01247c8804500db01740914061800201b402280611b5a5a0c7c1406d818602c40bc813f020e011c03680ab1c3a5a0c6bc4107800201840838e2b1b5a3e0c6b98f3e827f00047cd813f008e01820bcc0b1018605e4466806d800239b472e8df91afe5f54b1b8e3b114e01b471b937d03a239420bcc001008e01847158dad07ae3e0a09fce250156399a061c0010bda02c4024800b1be637a46ba84d91c2e5f5403288a711560114023937d10ce36ec1ed84132f6e37040e897dc816302c4085800b097102c6024800b0162002c00080c3027e13640858de8827f00ec000806500ba0184091c4691ea501862f680608187002c0858df28163042c6e9409f885602c2032c0010bda002c6f98de900c34264bea405dafa24f4447e40498016000423a84671be6374c6ee85e70c8a5f4443e937f10de218446a80491c8a0f8c1ed8dbb007635d47728def01a610546eb4049801637cc00084d31bc2378c2d180491b761d5c9b481d904f613c46e38dd714b207446e04049801637ccbf180008017000402e85e700c2002c02097d307c6073443388ab2faa01247a384671ed10126030800b0082000402e85e707c621849be81cd0512161c2c48585009201942338e151e9a168c6a68d490aea13c422940658082179c1f1886711565f54435881b10c24df40e68f53118e01947be40498002017403080490015019605884671e6a398436881d11b4638b474940498082179c1f1886527ee219c46f82f5027d002e030805d05120004032809f08ca11c4005813300b60122005c065013e11c42328f530186002c7a640499caa3d4c70a97d500923c7a061c09f00ca018402e800101863d1c25e889111525f542388f528187119404fc0651dfe018402e80010b16027c78787552faa22ac46c8dc51d52030c99f87a908b634f2061d80308b65fe204fc12300cb0184000805d0b163bdc44088ab2faa0a240328f0f0b16161c04f856d092234da04fc5870b0a35342b987571aa90196238858b1dee220445597d5112612f47b4806500b63982032c58b1dee221440d87e5007e0a0c78f94092c2e388416881a30aa9018602e82890002162c0308065013e5fc4787805b08ca39840618f52813f019402e809f0001048e2338efe81873bdc442881b0bce0a0cbf0409f8bce162c14284671e9a1d5c73a4065800201742f3858b00ca048c061809f08ce076c77f409f8512048c06185a3000201742f3858b00825f4c26f81d904fa027c233817903b6385204fc5a3035a3cac70c809f0afe162c2c3858508ce12542b98f47155a2e2c05e8e74813f168c0d685870b0a34c46b18417082a15d424a8d9b013e3db213ec58b08ce13c47a381db850a39d20ecc5870b1216146af85731ab507462c585892bf505e600084df0512048c06185a3035a584c2788178835b162c2c385851a8a15cc6a041798b46119c0d6848d030207440ec81db0b0a34c45918179092a2ac20d6c5a30a4207440ec81db0b0a040c24583130f5a34c459181791561030e0328061000201742f382891e1e003c02097d31ed2030cb418da28187030c02097ef07be3d4c43080b126fa1b4479a412380021d5c02e40c3882e106c79a8f8d0d42030a032c06100ba0a24000805b00ca1b1c238858b1cc25024408937f1dee107a032c28900ba00042f3806100b6162c23884651cc2048c7a94061800201742f382890b161d5426c84cf09ba01840058f0500b6119472c81231e8d018626c87550bce162c784805b08ca39740918f4c8017017400087550a9a179c14480b70b16002c030805b00ca37e423281ac80cb016c2c5846530021714af18e5102463c9a030cef9016211e2005c7550a9a179c2c585870b0a0194705800b1c9606c42b388a726fa4dfc0308ef71dfd018609380612d063632030c0610b16162477e83fd1e2a181474084810d2e1a7429d400b8eaa0a0c01f87770b1607440ed858904fa3c543298edf05da5024a6a8811102a16cc2db937d27ee17bc1fa83fd0b5e002c0308935060d09f6141803f0bce16242ec8e8104fa57ac6f88d8c84fb00fc43a8245903613f2032c46500b6162c0328df9035b3854091c2831ce9019602d858b0b123a8cc0085c30b8a510c3b681231caa399c77b8e750c0221f413e886f1c7a0ff448680651c6d048e2c5803f050639d47ac85d91d1237c46cb86af0999017614480010b16161c2c481231e3a3e0c0d684711f22133c26e8f731c5660042328ea30b8a3d747cd95e30136115479f887d0c0221bc1fe95eb00ba3e046d641ad9f06048c78e828905c63cfc2328f5d035a026c000858b0b0e091422a8e2b11020164449935f097a1714bf242e387ee3e6c0918f1d08e23e4417180010b16161c2c485850136091422a8e2b110221f444988ab10de12f42b295eb1ee6068cc028dac848b026c2c5858704890fde7c181231e3a162c2c393931c5611c47c884651eba026c122d7cb04890b8e2328f5c835b11c47c841239f0600042f6828902463cfc0d68f7309e202c47ae81cd09b2584c7c840b189e2121420586f10162169c00341ad800217b426981cd097a3d74449846710ce227c7c841238082) (q (ReplayFast.packedGroup 6 0xed61978e42848b11cc8a083b521ea011c8a5914f010e0f8c122886a876b11cc8a0914f0bd223348a680d314ce5dc42399141119a4534069914f08d24514322914b010e1d543a78687076a08e2069c41b082a3f240699142876b0b448a7914b010e1d542398a67119a45348a085e907b6219c46f85b10dee1d9c29b436b8876009a1b2c5e91f92239c435881b050236e2197c44322910bb620991411c86453c07f886527ee219c46f82ed04720b44043830526d2079c322914705ca299a176c4132282390c8a780ff10c24d3c43285e9004e3f2483088d122362964885871d05da0bde143811a85db165c220914c85d7084cabd42e5b08a451214dc6c7010d099e1688f92843f0f1c10f809e849f010401d80471f59090e12182e505ed090e7f082eb1f81087eac084f100421564388851682bb174c0f481f102d219941338374828b129c28d41298686341a07dca2f01a30ca40a240c782ba59d2050c15d040a0204241408396762cc4539929f1671019e03380690b8d01be2f284ac803b128c30384a52ebe0074085806f0be2538c0128111004e01ce198822e80df0094bb9401d892a009408586530946516425285f10c0e5d7c0fb806f094a07dc30d81811c8e01cc3c38669094a3b04510959d26b22c3400e8b4e80e73fec5a2406f8f0e0b4416981811eaa59dcace8a6e803b08046ae8c6b15ce2da400e8339067e342c1988c5b1b6e3152036cc4d1982197465f406598be2222030c527018d012624e84a501260d94024847308ea124c23484a1093a1a8434d87b5094a0ca4198806d077201841a689b9077e08e43b385f900ca0f9c32c860f074601bc7c79039156a0bcc623406f8ece2f246058c0d18261544798406585461ed425280a9053613b46ac897f0b1e109c2e986e9206603ec75e8c0680c31a84024847308ea11a424e869b00da0ee43da832900ca00142fc875f00c201bc2139033213501863da84a5065200142fc8349054e0f9c3e58cf503d6078c074806105fe0b3c713908c80cb0124239847508d21a84153869b00da0ee43da8329047217e43af806500e60f9c67a86e680e70ca417f85db00de098c3214065865208e42fc82a700e607c414780e9065e0192039c7b5094a08e42fc83b90f961bb4037c3290f0a087c709406d809211cc23a849308d21a8434d87b5094a0ca407985f900da0a8c14683e700de1a041a48a0b1a221b9a037c7b50d4211cc07985f908d2012423a849309421274252869b00da0a341f38719031a0a4c1518329069e01bc3c582ff048601cc08e82ed019e032c4ed8df680e71d9c198812900e6624c0b7895b09ea30c41e3876918d101be0308163003e01cc068406d854e020c03780a1069a26e41df94e100e61d9c0c68f61049e01b41b5957d1fb901be037915886cb127408fc6a10d461284272410f989a047c57040ed868e3d5a024c47308ea124c250849d08aa03b401080491b0e012422a84450e1e1c5c23984750926128424e80ed004218c4087840709e20d943da83292d161a6c11c83510bf234421b2c47508e60f1c3da869b076a08e4916410f888a1284bc3404988aa1114387871708e611d424984a1093a03b401083290a32101c08780490edd043e00285f90f6a0d240b1810f0d360bfa087c3290ce63baa076c7b508463d4438c840d0b9a102c27880ed06920d343b3806126720f1c5b540ed881a17043da8f510c4a111c20584f110f613e424580ed0ece043a076c4a513720a8c1df80ed06ca0f1c1218a4d1799122e1988e0513721d9c75540ed83f2361c4e381b901da087222ac4a5142e1c72222c49d09261112229c69b031911163508db288471e14374863c883f3ef41408fac81cf4ef4073958900ce034201cc0392df90ff626784d1010d097e286848904bd0fde914921f09ae44721fad1d923a2105c7f543e38bda5d3a1ebc54705550cae71c8e32860f279c90242ed8b4e086a171c28f04d10ade191861504a600841ae4289a68a5e8a13ec00730bd076e14896de83b354ac709400180021d320e8c0012c4d07360009824835b00043ea41798002232209fc001118904f61a28c6a824708ac1954107898a57b426140e780d25622061c3d304a502c6244811c813f3d2415b813d230901d650d84d480db14ac1e9836480cb0d3c030c32902c640c40658ed080bb04b4879404980ea008402881b50372039a007c7af2bf1002e19484be8003002c0078049000211c46f440018016012402e8db51be6003c00084dd2f9211946ee405d8092002c02e8de11be6003c00084711c2e37a202ec00f001601246f980010b0e16140308dbb00ba35d423884651bd237743aa97d11102601445581a30acd0186024800f0016016c21a8de280bb002c024800f1be6000401c846508e237746f486450eaa0a04333404988e6003e0058001009202c4030805d001e374c78e8f0f09ba382c0558e4b00ca204427f4065a6fe11a4be88efe801f017403080b10092002c00084d909a6003cbf88f911bd23da40558e6109fe20449be937f0da25f4479a809f1ea50176024806d00c200ec032846901863e4402e8f52818700042f683e310ce22ac2c385850eb2158a036c049001600046e98f1d01863c3a030c049001600040308dd31e3a3c3c03680c3af9211a477f406d80c236340248f0f0016374c058800109ba) (ReplayFast.packedGroup 6 0x6d408481b9000e00c419b811d01d2144c07e83cf0546481a1e7c329057206e4028903b048d097e02881b51b5e06e419b83290572047407e968b069d03f614985ba81d306fc0da81b900a2143c2888daf01d254a4330962d01fa00c4abe853b09ee4bfc0f8857d0f7e11a41e7896904bd14eec328e9a81d3032c074446b94723e3c81c846b132503a619481b5037201440b48ed1023a042407485d08a6b0b3c0b1453393e247da1e5c3cb0bc2217a0dec2dd037914aea23806a8a5310d48c44527850a39ea1e9c049094215bc11c800507f90af614983d307990ade24e8ec8853b0af414e40dd8efa0ada056c0ad01b90f960b583e486031dec18044c3812e326a171c105282900a600b802883d700142614047815a0b8a01cc047007102be0f580ae8877129421d418f8426063a284c32916e10f4682083d08a0b0f2c3e344b384f6233a211cd6503190d9e0cf836680031a2c000429d853a12ca180c7870c9d0b6618082d8815f077c05743bd8cca058a0bfcad9151e30740508c2e801f05fc5d9800f18721ec462084a10946124456b8c3d151a306c1028d470cba3f920bfc00f093630e2007c00f188205fc59e839d1765003e0078bb287233abcb75400f82fe2cf4284800e81ef52bcaa5400f801e30f40bf8b3d04060e4454680bd290622d445c8805268603dc56b81d507790e460bf8b3d0722077460043bd98c63092150c331004d07663d59463117e21742ca83bc801f1294546817f167a2ecc05e82030b2a124c60d954b268622e40078b930b3505fe0bf8c0117664cd41c98c4082ff076461e817f14a507661508c4113d607640668f252cd907661508c410afe51544f587b30f4e1a1c1098bb30556241c61984230322064c0ec966d056a145c28289e08a2f0a441378739031907664838c33055615fc5d981b503b20a3407985050ed1108e4df81c7038a033c0658423052624a400d8354884704cc19889bf023a05a456b897718590a862938bc105422a341068bb30cba1a1c2ca85170d0a52cc3368c1b091e108c6084527976619741c38bdb17e623a40c988bb0a4e2a34aeb8ad70a9a08242cf45278cde1b7cc5e80b70a9a548228bc55b184914162a78c2482ff12740bf44ff916e22d43fe880502f6074c0d9417f86622b5c28284ff167a30442528a8d040a05fc2cd85098aba3092282c4a1187113fe2528d4718222a342508c390f264cd4620400f8ae6003a211d0eb187213cc077842306621c9a07ac10101e913ce56a8ad70c462b2a276cad51516020460744d5af7e2f22268c7b330c655443b044cd80b2197a20fc0a900a9085e20f827f042d076615787b328aa50e40e4830f03b20a7a261c04d004d12fe23a8764897b194432a82da89732a6c5768c7d192a190464b424fa30a4c548f195a1258100d61278e6b1fc600d483c44b182223d9a162c9f9058a4dac57e43d587aa31aa253c14f04221982245c017003e271c4984483881a144c20842b38566132222ad691025510ee33c86772d210b9e3ce843105ce07742118a7885cf10c4173843b14f21116252811a88770a8453c42e78f3a0204ae388b9268609740eb82e714ad10c63ce82d108623fec211443185a23fec21897ad174510e6309908488630e3c63684a51525108e0bf95c684574bb464340318652512c05481b5037208ac0188a2b051e0872033c4430096019c9ee4407880e427c8f844078502420a1f9cd35073a2dea1f3c60b07cd0ba60f081f12666197a0c5d2a9029d05f6290806a82bf330c0be8cd48283053c5858098819303240a78098812f0ba4173808680d7050480b83f300d6569c94983fd24ee025c0a0901707e63a548e0804700d604441558287051a485c0c5840727be11a4209815f2509101e04b8141202e0fcc74a811107fa0aac146818b242e0a1c9498743252249dc8e08047216e3aec9b98d6e87fb129424e8c0887e70ff48e08141202e268c948929323f60fcc2098439085e49dc0a9928087e7050480b811107e50ff60a09017012e3a521f9c1410126405a15dc2bb09590f9e218956285c30b847f0436b87d60daa1f0c51112e5011602392a48087011402194a287b70f841ed870487c310dc35083db0e2e11941f0813b27120f8e41084ac87c3458c1edc43707b64e4c2388473004a072453743dba7fe1c5c9c9830a8773129409d43b5820a24221b2c6ff1bd64c72097c12f2d590cbea448660860b0ff498784dd23010176168805d1ea90bb61e087c085cb0bc41798086848b27942d0416194323dd207fc4b126624d9204ad08d012a275a069c5090a0a05ac786409982c2026423891408133453c0b0809908ea418204cc1610132119c8a2409981a6191487a80871eaa0262069c28500820f640b082451f92268c8a680d301fe219c43293fb11be4fdc043830505a21d5c0f38f0105ca451a122c285008217a41ec807b05da09148a685f50d4218fc31d97611f52182c8a1841701fe21949b081550442234400b911b060a0da41374245850a034c5d2416182c241848a7828502c20fcc0e48b2482c30914197847322820914209914f02c20d9487a4161848a452c2399141065e3f24209914f076a03fc43388df10d61f74430937d119a45343ad83e10d121a2c2f48e070472009c168808714ce10ac4af973702c2450c2da86d70d5257a4294880102f1))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc4198839123b50b0e07a8c3f266a5414b994101893613b207acad5184630fc99a8b3b026e0af45458205058630dc2ae831f03be0be407a800f0b3a22dc45a87fd100a05ec5f1966b17e206140808c6281eb4cd459d8c23058630dc2ae82bd15162b54102834d046613b42cd934501e90be661f933516762f4c1c08bf10e7a287c61f9335029e2b546118b3b026e003cc3382f901310c7e61f93351676308c1618c370aba1ecc56a8137247e0cc417c800f06965a3c5f142f9866230fc99a8b3b18460b0c61b855d15aa04dc15e8a8b040a26ec4db87a30b3a4394a9884ff02b6056403f84ed017a2f8c29f834710d623745e9814f0b5e3b8429486f922bd0b0e3d88c3f073a2ec215ec2bd03ba2ffa15ec2bd058616546118c37093e146429082f9077612d42a6831f16760e341bd813717a62fc4ba58be323b65a3a18fc57f063e30fa17cc2f916760c7c99a8c3e863f0e4c5d842f98ece0e5461f42c3a45e128c1989517186d0af62518c3685730b1c21d861c8567148404f42a58caa431214cc9e71bb221b213ed43f004d09b63dc922483330a1485f412b823a04ac0cc4265ad064c6a12fc52b048f1afc00742459f82137c7f6420b85a22baa0f6c4bb0a3506e6204840b0b9a5f5a0d9c1252b3105c60028171002a3b320d3c57529a1061e19e92e482f70cf40f64177a842000cabd416582ca1bfc829817723250596043817720ad03a622a82b2818f4fec38e40bb868a2b4a05cc213032a1ca400181c481631d04110403180562c945d7854d00622e8c0e1837b02c23fec5d08fcd0c9100c6015857300562c945d78bb52b1a22dc44a8031173a0e0c5d08ba906ce12bc5aa403197522ebc0ee802b00622afa055c467301100c65928bb507122e842718747033e2d0cc058f85173e0b0c1a6815b10aa01ecc2380270a26119cb51402b964a2eb40158a79157e2ea45d784a517621e9ca3188b71166226c45180b1175607745d1822f06f63fecbac86492e962e82015c581164a2ebc2a680ab1762520c45f885d00562e8c105837b17421cf450f9758805715345d78b25175a16040558bb1290622e49a188b3114622dc44d80c7175e2ea45d89483116a20145928187040600ac0d988b31146221c45b889b01de2afc05880e90242123c05c84b7006214b205ccb25017202ec5d88987174e28142828e02824321540eb894081d31dacc238521012618fc82440c7975203bc55f80b11756031c5d2984704ba075c42a40c79312350c50f40b18aae1dc406340ab8b022ebc2a680ab17462c941c6837b173a2e8439e8a1f03860cc436782a71b6e0a34bb240ab964a2ebc1018baf0a9a166c45c934301de0a8c249849d308e3112018c73530c62e82015c137157d001e06c82a31735000e08580070242032c19481b50372014424e849300060ae4015863106aa0c7c00d4003800e014424e847301d206fc3dd80b1015606e40da83b503460cc48198daf000628ac1518e04800f06fc07481b9036a0ed4058812108e65e0423480cb0652068c0288daf0062123c22482b9000e0d54a9481651cc64e12018c0ab076a0144256800314564e240038030824303a40dc81b5076a02c40df95cf009204840d381458d5612b2090c0cb01d20ca40da81b900a20ae40038daf1b0e1984a94812109125d0c2088e6304fa572c1a787b90e3102c606580e9065206d40dc8051028a1c340bd870902d210b405886a682f7051402480e9037e573c0da81b902f612b413281a788d24e2408d417b81d202ac0288daf237201240df95cf08e606d40998331125a1adc0bd834d069209140d38ace848b0ca40df8ebd08d227c20d3c3b3112e33ca0bdc1332a523af46669081198e138457b414581d205ec0a280ab034e0d1c6c381250211069ec1e841301d206fc0bd8dff028a11cc05580cb037206d4194805106aa0b440a3899708d23e2428385331d7105ee06581b9036a0ca402883591c9a051c08e88592be1051635080cb00a211cc05581b9036a0ed407481bf02660cc44368145197207d431f826d1bb2126c14c8031034e5224a17802107ca04740ab9231159e05ec5518aa92ba62a9a0bdc20502f61ff445b82451841051625e8dd90e26014423480cb01d206d40dc82af0062069c4d094892f52001c35b848d039d04268dc8b9c81fb069c92e400390da611c8258fe7208e40140018ff881d303a407e8049028903f607e80e9064903f608580fd01d2097c28c845f01961c3c38a80511b5e123c8e180ab132e06fc0dc8051048e19f448a8e13055e25bc084425f836a06e417c80e901fa174ca1885c30b96032c05589970e1e1c5c38a86f700a236bc0df851508a2600408d91c30f2a0af4143867d122a384c235833b199e33a4152984681fb03a402880fd093636bc12f42a5865601f430193790145097e19481bf00a211a429980ab132e06e415797a912de0cbcabe81098ce21da45cc8c8c81fb03a405589970e2e01446d78329037e06d40dc80e70a3211cc23489f10a66124435991c30cc20abc4b7948908d655f448d82a481d30ca402880e9019605a2074c0e9036a06e4028811d01fa049ca948859021246642904109836a014407e81b9023a049c42c849d023503f602881b5021206e419b811d01d20ca407e8a070a42097c49486b084bf03f4c32850c81fb03a49df825f00a2) (ReplayFast.packedGroup 6 0x774019c08f0856146429084f9043e00cc15782ab095a084c93f8487091212148d283f7084d00ce047842b0a421a1c12297a900650916047842b043e4d8c0018331266a3ac4117909b042e072ca8b8e48843f023c215852122fa14648ad86a12449023e10f808f04661efc2d1842b2a420914410825b069a1444b16840e84b7023c10f842b0f7e08cc2d19521048a558c4108215023a06540c881dd056a60f4163838d05360a94723825b0b760bbcc2082ba858f10acc1e84871d161a6c4d08e8f002a046c7238daf05770a1c19d429b904210ac3df83950319096e10a811d0f0e0a9414f85d0848b10ac2d1857d0b9a0e94af193f123ee0654242867a843f023c10f82338006208210fc5a3265507de04083a2839f02a468782a7133a0f040c641cb95023b9c5fb41a189be06820c3cad9071e2b0a094c12915e9049eb049743058d03f621281b881af04e414d40d180961dbc9f740b19dca018c04684eb0c7d02363dc80b1011a48fc0f081e301a2035c15180fd02aa1204baf976102c60eac14f8583061103f604680d701a25e9c60482a3295a1ee491f81e32d322084058830b1eaa13545ce89df042e0a4410f40d7811a0344a5697a70e91034604680d10f7248fc0ef86b70162130c0b182332d32288a068c0fd011a18d4bd380b101a2035cb04825b0a26131a07ec08d0c6a18cc31787b9247e077cbd380b101a20ca43a0837501fa19d44e840fd8c6a035e22080d6811b0774046400d846a0032046c08d0c6a0f3c06880b10e2e0d2c1a6808d0c6a018c07e892d1df6027c0e5812730161adc0c998cc824f2e74031871710da12f414c40fda1e6072c06bcefb079d02361a6834b0e2e02c406887b90652077403180d721e6072c1df8efb079e02340c340d781a2018c0ee94ad069a1c5c05884d501ae295407e8c4d15222b6caec82451fa6568482640fd850209141fc40d783ba0d3426a8063295a31441e789df042e0a8c25e8d58801b003417a912e816303443dc843d024e1c5c1a5834d029e58b400180d701fa5ecc35081dd079e02c40e78fa90d421c5c08d80eb0d060c9c16d95a5060247349818281021102c6093834d029e10f4001834b01fa271c4d1892d016204ec7238fae827712f41374127934613ac21e9699029e0c0c09297a70d420f3c41080d10f7207dc09d825b1a52255c09382cf1b1216ac1b3858082771a840fb8fa910425e9cb4c843d029e553c0288303079e268c3dc923f03c61dbc9b380d10e1604ec08d836b314209bc72383eb2bc60aec4e943ebb08e00c4667436baf66183414f413b90421a84bd384ad0d06046a058c329016226843e240d181a21c5c2388dff086e077423286a1095a046c09d9388835f0a4430440d1a7fe17ccbd383eb06d6009c4fd939301a23d54185809909aa11c480f969920321d640d7876716bd10ee32b85d4843f1104256944b08ea11cc0ec821f079d0dde0a78376866b0cfc19a8b60885b19bc37d4411adda04dc09c8b5c881721b46ac89e6881321b4afa89e684d309a48f143f99fc60a0481543f7854a04721eec66d07b90f8e06d866d267a5362021c04321ed0f763d08692824f48c475e8127013d0f6e23a8766877b0d1c1de421b8b4a086a1ebc5cd0ba617141ee8da6879f0f3c5d483d716660f6c1a68a8701ea0e7405e83e310620b0c1198c2687c70f5c07c854d0ece15821edc3d716662ea41cb8bcc87af5ea45d48bcd266a0e6461343cf984203e63d88c270922305407a8acf079e2a1c24d83e109220f5c32e82050f36036cadd88e90fda0b0c07c43d798ea32040508c7e879f62a43d89232876763349dc43a78dba0cf438143a3841a53a442b8a56872b13dc1d343918412336a1c6c2fb0b190e06a709708837313c40dc41f9800607e2176c71505d90dee76e903914c2137c26e987f2072253453040a38c06028a1bbd0a100c2021a19dc093308e1dac95c872e866f310c63b8ae1152a31f406c8209294a47ba197c3470b310c961a6803284370efc10d431f877e0472110c3770e7a29ba068c33104420c7c068873d055e04ec9d283d707c50c7e19883db004d0be66478a6914e90b9e1fc828309d10b0e6038a8701022b3a15cd21304f242ba134c2812625096612c90032011096620b841b24a90766234848c83a300cc080414d93ce00da080cd6118c2132a01bcbaf157e2e745da82e7174900ce07a804901ea1a6c07a81d92ce2294c19881d104261ed4151848b0202523c134846f032a10fc67786f709820ae49a9823b27f6017c0318ce10066177412c803706fe2fb201bd12d155e5cf48888603029a189c01b84b307ed09665e28bb7179a0964896973d222205341fb42b984d210fc7234269957e2e745d481390571040608085b902660cc41348e470573153415c41d194a60cc415196710426129402481c7039219340c181330b72391c5cd8baf14f22e7c55f83b101b208340ad81d0857b084c175800328410ae65d78b9f2d1e2afa0ecc4a101e9061e15c83a2820319fcb78878b273d03d607a810117a60e645d8410181ea2ec40808393070e2ffc2718bf08203040400782bd055e2ec407a97a9073a2cea080cbe301ea0af45458ad5040a308c3cc86c10e4a061c0808c3681eb03d45ff8c3f266a2cec0ec838d17a5076607a8bff187e4cd459d8c23057a0b0c61b837b03b2)) (q (ReplayFast.packedGroup 6 0x3abc21185172a21018e0ee9335072e0cd200ec063003a125403681dd094a2ffc32e81dd09461262036c1dd180500760318073003a0cc400d800909460444252806d06720cfc103808f19ae3364650849f092a03343098cc1198a19b4c538391050a186c645408f8726018a036c063003601b41c98b0080db0e2c031c01d003601b40318adb071e2bb2031c4a3003600740368063094a2ec403982110662077400481112c220cfc24f8495019a043c3098c4f0cda1b9c1c894210c361a94819406d83ba006c2518c4b18d62b7c638849f0862043a031cc55067e2b9a00ec1dd003629bc0898103021600740ee801b09461294373948f123e04cc0ab806307160e645888d150d1a3462031c1dd0946023a00ec10b01a6006c24f84a3003a194c031814c803b127c00d84a5016a01b400e80090222037c6de81130206125424f8009022211f469540df8036077453781930dcd034e24f801b094a02d4036801d001204440858a3302aa1b4a05ac01b03ba128c10784a5092a02d40af8cb2816b125400d81dd0946083c2529517055a32d200ec1dd0036128c5a2401b816a006c2518767006202d406f84a5093e007431f8a1f0e7a0d243298fa9065206041eb810b0ece3abc0028e4702761e0c089801708ee1af48d3849501a5007606f849f03ba042c07f80b51d5e00141988151003a370a0a8c2d109461294077852125c503fe05a84670ecd037e24f80de81fb08dc4738fb081c71bfc00740df81be02d4a2d80090222129431f80e300d62414bb49033092a184a071c4a30a42037e05a801d1b1102fe5d7865d187502d600d807383ba0582015c1dd1745006e99a81dd0056006c19884a3094a03d467e865d045d00ae01581030036084400487670aee0de40398593016a4c0ca0c830102da287c12240b589460074ba64073803600ac1bc87670aee042c0028009113a295471f80b4805703fc22280e30422006c0bb8009021632f4a47830106f200ac9814023885613e4b09401b8206042c99a821102221114143802700e6008ca47801b123d02d6251801d03da4ed2015c1490652051c06f849f0055006e24f801a8057006c2c9401d82260074678802b12da1eb40c08009094a287c3c28a1b0e7a0014ad78ceb023608a428b85310cb613e423b401d80561eb40c084a308821c5c1af873d0206044c760801c805702d40c0933506be128c39d80bf00561d9a05fc35f0e721294752844109021b3205ac0b50a2628bc4b6818109460014213873b0e7a3acc13586cc816b044c0858cf112da1eb42518111105a14645b785bf066200141468e0524c608ba00ecd690b2210f40b1401b8292128c28c816902da07a409981130216129400d81c7266a153423380b5003a098408d401d8662055c0ee84a3094a0aa435a868d14b9006e25181490a321484085801b003a0d7c05f816d05d235a42338d85016902fe0a493608037128c781852104e2006c17e8b6f264e01ce0ee80fe8037128c290851902da07a450d801b02260fec061828d0b9a5674510401b8946148450d803d16de3c0c138851902da13e40a4811303ba002430c830302ba17e42ed82c501fd0026251849f08e611c400d800900b2600429085190206044c26682e90b92171408e8191025e00cc503403d803a5c52012c4a5017e341468381a519fd002696c800908e211cc0e4830b0ece07745374009894a046c088847308e2009400d803d093e194c25180090e2a044c0719059092a03bc28c837909ce0b9c07e82d90522211a01ec1dd08e611c40e484a30ece29bc039830a8037125424f922f03ba006c00e8ea307724d2c16d870d007a034c756834f137a058a01ec49f245e006c596979500323a8c00e84710ab20e841bc401b80360164238849f00b611cc18340098222127c0ee8008803700f4100849f26be48bc02d802508e211cc2328495094603bc7cb979f00360b440a886e918ba5a542b0853c82a3044424f849508ca11c4917935f04023e5c00d82d10b8a016c012847301de4d1c67b824b1bf6054429e84cf13ce40fa00dc5c50b8207741a786eb04aa33dc1d0962d0036129c071825084ab4ea46cf82c918b900f6917849f00b60774198847308ca128c25280ef007a0d62100d22f03ba0cc4251907682a34bcc8f489ef21c500f616892e2804b00941558331093e128c08889ac804b0aac198803d004a1afa01ec20105560cc401284a3093e146450d83e90bee17142388465092a040c089803d043a13340a894db0852132496f8a208403127cc00803d88e211cc0e481dd092a128c252820104aa11c4239803c804b127c30d82ab0662128c25280f5004a4e9434782bb11d2579c45d8ea10f4e53a44808ac88577129407a868f11d222ec4718879092a127c1ec84a3093224046068c1718520fbc20e42ab83ba129407a849509460aec155849929825c6c336885b0d3e305a15dcad32f5a2b22155c20709310a6e8ec967f234109160ee8356843f188c007400980120d62047c4a517623b5434683d48067023c019829b0856087c00e97150a41087e0198211043e0a9c085842b01c60aac23e8195036e0644318890b0b86600412242ab892a00ca14dc0330422087c9b182a701c6023c24a842b0a3213e408e81950322164c00183310c620914c0085c32b4a096e723822e848b11e421d949e843f) (q (ReplayFast.packedGroup 6 0x5fe004817e8507002420f4277801212e204ac009012901be004806e810700240414271801245f212cc009058509560048276835300240d442518012202a02ac00900a9093619485488497002460442458652183a11bc009154908be19485fe845300248464225801220a2110c009289508460048552841f0024a7042078012323a101c0092fe5080600496d683e70ca451b41ed801228a20eec009308d0046194801083a30ca46a141cf86521c220e1c0092acd05a61948168837b002425641a5801229e20c7c00914f506260048a7c82ef0024539416b80122a020b3c00914fd05860048a8482bf002454a415d80122a1a098c009155504ae0048a8881ff002453540ed80122a3a064d3271b25031e285849108c5026e04d961703461914430886526fe4fdc22c8f010a46590205ac009055d023e34381d100471a84c3187af094a008c047818102c63abc05a80c70616009c0268f6712d6222c493835c818f023cc3182a328a6387c3d781810046058c17f876707b612941df8005068e0ef40c78e4729025a4424b8030816b023c757968530c61ebc0c0802302c60bfc49e87670262168c05a83bf077a07c49da40b5811e1d9c2d187af127a008c0b181311d5e5a141e281e12769023e151986307b6514c70f808f13d603ec0638e471ef20322047c08f0ece03b42d196832362008c99a8493093a148493f864721e608ec9a985c1002a120c4298b40811f03b43b380b530c60a8ca298e1f0e6e06043d7893d2362008c1ed9335092603fc1b1808f18a2329c1c28b5a81ff0efc15184a50652006401081672d224d4c0958e47011e3142076d1b100460a8cc3183db0f5e0ca43b3818128a61cdc39c8e1f0a920ff41aa80ed03e603fc9a9801906a235ac6908c5081ff514c70f83db1c8e1d4c6284023a3620a8c3d780ff021206043b38eaf0626168cb4293b50a3607840b5816d00460ad4126813c82134cd40a740ff8546618c1ed87af0d3603fc0a785b90b1a271c9cf810881ff0a8cc3183db298a514c07f8e1f26c60d1c72384a127550426723810882970b8c013413d8bf2142209dc259249a490c20c900081df22344f18a991daa06240aa813c812712840778bf701260cc4529813b02832cbc1ce8ba48277024c1988c13027640dc37586a10e3e0a8c9e0987082772e9459784e3070a2faa049c0ef17ee052c09d800914a60504049852127521ef4151869b01da259458d81308127024c3de85cf0a3e053426a839906fe304c3bc8bea8283050463b414da0960a141408fb707a63f9a0a5c13b0696294a09dc14d027600240ae8a9502962c920aec34b009237443de815c829704ec0a6834b00921ef4004814b308e37440aec2a30d36251470f836912dd052e09d814d0696002404986eb00923ec4151869b0d4202f419b849330e2052c21c414d981a053459741558b7a53d20a6c14d02a30024541414d828202f4101813b029a2c5444488b9268654241518aee829b003ca7a88b9268654241518bb88283002454a8ae118f6611c3d187a482772fdc077c0ef09423032077d51701de0eec19897690d421c6a077c3bb01de5da4a8b40ef982616541dd86eb01de0cc44cf86a11f3214641be968d17d503be3d58c130386156c34384930276346c07784ab0386156c161413b81ea129454f4139850209fc866412997ca0c2a089c27b0379041608283808223026c282410f8eda25fc70f9576821b0104b0b839b1e01039e001944a81131b84256404b80960414073808927dd042e1948a5b29b65382081d0352dee106cc3f40ff804e1294529943e81bf11d43b640d385060432066c235303e003205ac49d2c25023e15183bf016a003c1aa80cd011e2e7499a8bd721420e1c5e28193291e150c1e9831b213a073c140899a811f1b1404740cd9eca1de41bb40b58d0e0c940e88a2d1ec9023e04382f10272427455f82392aae004a036d6832e7900f61e083bf05b100ae73b9024804b1a849dd401da3e63c1a00dcefb0e2e44b2004c01d03ba006c004933500c6363a004c0252a2e125424f801d03ba006c00484a3005601b43d6922f0a323c0c01e818d0e7a24e4199808f042215fc081837905b22262047c14f0132104434c406d868205f2015c1dd00360d6400e802b0afe01b2012c08f03ba006c251802516e632ca012c01d03ba006c0128adf15e602d40668397156d03362bf938a816b006c0128e1103ba12945878495161219b424f8b070f4e2b7c00e80090222053c2bf9425299a040c23c941f11d2129c4aa80570c36152a012c1dd003612941048025196a312c3d3808f16ae32c40a78b0b29d222d4402855d094a077400d8cb50f4e0024088849f092a32b4657866d2f7a629c30d946f14c2075496a408fa66a0072012c01d004a15fc0154073850a0ae2012c025003a01b60ee801b00c7088450f402b8ece0072012c4a501ea009410495b9117223940ee84a5093e12546808cff044a0f72012c4950826082401281dd00360024251811100560cc409486130cda336c30d9766805708240d2800e804b08240ee84a50056018c24f8495004a19b41128cda80c7345c3fd8cde8057077400d834f00560074036806300d501b6015801d00c600743d681dd003600240a082111d8e042c0818dd103b60b64036914706f101b63d68ec703b6087462c89c72c5a) (ReplayFast.packedGroup 6 0x22027c4930c62013ca56847101de024c350808f1ce640ca027c4930c6203bc049869b0d461a8407b800702060c5c1918321058a0424027847900e2142ca9283a9275e118a084c2ff0ece12840038cd104160da43ec8e471d71040e249863101de024c35080f7011e128408190f32bc214844d9410381ee001c027847913aa391c5ce4071800e1a1c01a903900e22ad451c8103140213f2027c0f7000e013c1578217173903ee361811681ef1a8411f94ad01de024c07b9353002a124c20685c1047503de04784a12ecd03be047835501bf52b438e408f81be047c1a6808e81bf00342508493023e0cc470280d399fa034ca8b879f182e2b4c74b812a81a72ff456482c702d503360bf8c12810b001c4f38d21000a555a038cd81000f0214003404988fe0ef2003c6a1000d010e021829e800f012423980cd093a1c7425084750926001c038835706b2024c81980df05f60acc12c4071893a001c0ee83d3054611d42508473019a127438e83db10da102c20480ef0b960af46188141056e040a003c4a1009203341ed80d3029a001c038904a81bf367c6d240d38e3a0124066849d06ae024c2508331029a0022066c49d0092128429040c588062ad2003c3db016e2ebc0d2800721be2702059c13920f1021e23480de807f52b4221806a805b4074016900f007e021c7f0403f845a02cc121901f018a3ec401f91ab005a403c2388465235e2d4c80940b3805a403c02c901f045a3b3c059901b018a3ec411691ab1f3a20549fb802d201e17ac3ab8465272a404a062c02d08e6403a059c2d126f60b22016d01d203e04247d8828501a6406426c81091f620104069901911fa21949fb88671156237c43587e501f6043402b83d901ee17a48d7845d005a4e542db86872026257c36480b305a20b7437b80cd03623ffc2098623018a15ac092901b2e0e120431b86d5124e0b2a086c10901a640647f08e0d203e1364bf6410981f611847f0828114960f6408940d388ea119c809864501a63ec4777901f10ca4fdc0ba40d3821203ec2f483c908ea3ec480f846700d6404c32280d31dea3ffc11186ad050a03343ab84131cea1f4c23d83f103724042069c47508ce404c0358fb11fc2034cbba410987b24052069c81527ee20643f18e0d1f623f8408685a301a503361ec8fb1050a1aec2f480fd10ca4fdc7d8901f02ea1914809810909b20332084c5e901fa21949fb8fb101f6407c142886711be079c16885b881f70f6408480fb027a0f6409d413d94b203da07dd01f0212026480781a101f63ec209dc109027603ee46680fa8277042404c900f203e137c9d8886710ca237c9fb82f503ce09ec52c8ff282133f841408fe10132403c09d8fb10212228209dcfe1201e026423a901909b60bc40f24113a01e407c80a84df09b20264b9c901881f7403c09d8fef203603ec7f08027022640c40198153202103ee23080fb013104ee38e901b016e02d4156815d001e5df4032849b1841044e04c84db08ea4062084d00f01f7137c80f40f7a03e3ec47f9900f0212026407d8fe101ee1c7417b41099f62068480740fb9dea044c7ff40f79d7623dc417937310d2235472286c7134903362339018810f016c21a806a80db0d1c9d082bf2a3a05b437a82130292249408e8191032a089c82181ce80c74f8cadc87750e0d00f631187a1007a23ac48197af274500f63f7880304ba075cac7403b81ee380a017c1bd08ca4e2200dc2e7060a463c98484d72641003600680fb007628ba006c00d00360d3424e80b48037287c39c8737001a0d3400d824d0169006e006834d0ece0014198857907b6096c0068005145a287c39c93350e2e006c3d684930ece086c0c091b104d64cec3a2847d0279006e006834d01690036006892d1d5e370c21a876708ce4cd40068eaf125a370c50f81d1246a018c01182ad0036053c036401b807a018c011800d055a287c0e89235125a286c20987ad005e08e448e85fb0036265c0a7401b8dee006c0f7909c805f00f4006892d00c626e43238023055a287c0e892351d5e370c50d84130e964cd40a78b27155e006c0d5842b010e00bc331912f22a6455414282230d5a19141e5402f89a645bc8c08645050a00ba01ec00d143e24b403189b903a248d43238023055a0424066400d943e1cdc39c800d1f2e093401d400d85c2003401dc08d0169003603189b90c8e4cd43b38a1f14360b840a794ad0f5a24f43d887390e7a060437b81bd08e2119c30882ad007a0034120957f046a3f1c89d91090076028a01ed4ad055e5cf401e85ad26762f242278a392072044c09d42e18046018e99a806285b725bc67042d982e64e9a0adc0bd0f4e056a0a9c41502a503763c680dc84cb099482b4255a95a09520fec1fd09fd0b5600289ce85930b5417042c781021e4a0d0c28503410b16351845285130a244f442c38a3a0b6475342bbaf761b0c1f942b9a16642d485d8fb12112178c04842b19a1242da0add37103aa27020a0c1411825043e0fb8c9c81df252408740c1a9ea22dc42187a3067a056cb3182b12ba1011606080988087187c2194039808a00e40214009801203ba073c00901cd022600480888217002408541cb8012072a157c00909a903e600480f8855b00241e742ab80120be210dc00904350516004814481d30024074427d801209f2154c0091a9d)))) (q (q (ReplayFast.packedGroup 6 0xa04172964f0cc501560278055018b11d4175405580aa021c0668473018a033424880c701da03461ce81a4818f03340a08c3101ea02dc0638baf03ba20c2063c0f5016e0e7459087a71e822b62062c0f508f602dc5928b3f02ee11d42348491164230c4063405580aa0fb406680b701ea03140688b3f02ee2cc43cd865d16910346068839d01d9034607a81ff158a35ea062c0f5164a06945d381ff158901560048055019a11cc05b80d5018a2ed45d280e1004a095a062c0d101c2009406240e1904201c2068c0d1165d035634180eb03b1034607a8c05182628940a8405588860412004c0d10326029cac980270406077c0f48225033e0024bb78055069a43cc00e405581a2067c0c980092ede029c0ef81e9044a080c16f801d01a2064c0539593004e067c1a380cd2e1e080c0704009819a034405381df0326564c01381e9044a5c3c101805500110346068802701aa084c1da40d58296034606880d7014a03540f181f1044a03cc02a970f019a00269ac937718621da400440d181e6035406882211b320dba070c475186209a47c240d181a2038400e96bf068e03541078229009e0efc08e816f01d24d641ba87850f0e0a7c416967281d30354114820f01a2038400e8347077e04740b783c1009e058cb8780cd016e0a0c2c18d0f035e140c28081d91df624ec2c08c3125ea04c2070c2d121e60d5418c831e81af0a3c02740d588ea0af2068c0d1069a07e406a82131de10356068834d03f208e4114834d003a1ee404683d081a31ee46c9814a819f3d54185801c819b1cf43d984be810b0cc45928b0d034a021400e8093868e4eaa042c0f7026a0e6c0fe9483192502061758475136901de9d493bf1d4d00f601587b106ed007600e849b007a00740498bc700561ec403b8d27028a0abc1324077803a1ec401e80f501262f1c0158bd50c4601dc58080852d3a4c6c55c932280ef063c04080f5003a024c5e3802b0f6242842928264807b007407a8093178e00ac5ea818f15b601dc6268f790079028636d96bc812701dc066809307262b6a049c01d01262f5406783e1092203345e4818f0726313c0508c52819f00741dd87b114dd033600e87b117ad024e5e4818f068a00743d8818680ef126c00e400187625e8ca3888b71166000447d935080cb3a44a4188b711f6210c3fe87a7067a598cad6968f074e58ac356811900fe18842cb882510461fdc46f883b2cca050a00ec01d1739018618686f7029e20241aa80610131007607a818f003a01dc5e897a311724d0c561808100ca627c5e54065891e2f2200ec18f003a00345ea807717a20a14032407780ee15343b3801d803a2f5a03bc01d00ee00345eb407780ee2f440c78093296501de5e8818f317a19b48da401d80ee1d2c00e818e80ef123c32e8f16803b19745508bd1041a01dc066854d08ea1a1400e8393070e1dcc5e3821317a2520c45988a30f4e0344a47846f1952329c06781830e6503465e8813317921e9c0fb8ac2819f32940fb8af0819b01dc32e8aa117a21e9c06681c90266033c068839304f209fc5e3923723da5484c1740d197a2043c65d40cf97a2439c65d8f411939033603b807108f62f4405b847308d2031c2a88bce818f19743d3820d0d0a52cc97b89c110624b2c33580d508ae1be203bc071154206540d3857508b6537c03b80cf2a523bc410986e680ef15d40ca81c90a8a24cc23c402b90421ec41a6834b01f200ac6ff93b92d0614443878717092201dc07080c70172252c06b90f3019a0abc23984210372034206bc7b100be4e0c068c13d16b1033687982af1f722c9a063c0b9029d01de2488dff04321efc03b80cd0466271c063808900b24aa2066c21926160c3c239835b078d01de6ff968304321efc3d8814f00ee0abc21082d7052e03a203bc14f019a035c7948ab280571ec42b6857b07661efc0158077092204ec374808d0f6d01de3d8856d0af60ecc288961280571ec42b6857b076652b41a6814f01f2168c238802b295a0d3404691d3055e2cbc1cd8c1280d30234c1e4045808a52b2026c66f122d01160268077088601a4772852b01a20b8c0228527056101a622180771dca091a026c077009a08f42e1888b032e12c49f78023009e2164128806904263b8a022c045230d02468fe927b01224a0a098c0f51a7a355479c8130829b001467041459826197407a413d8b460dea09dc311302a3e5a08fc00d1875046e2478c16822719b4216402f843e03d2003c007005d022600380888163001c05840f9800e03e2086c00705d9042600382ac81eb001c07a4103800e0512074c00701d103de0038bb081df001c27940df800e09da037c00700dd020e003808281a7001c12a40bb800e14da05ac007035102b6003876a8127001c817408f800e07d2042c007095101c600381bc809f001c08d4023800e02d2004cc310b024c54127918526261d5c00282f517ad001e24e80df011e001c1ab80070012001404784a127560a8c04784a10a420212003c4a100120d1c0498331011e001c8d680050046085c24982d10d0e034c3a585211fce11b48254023801e072ca8b80bb02550026351800900460a8c00380f7009e03bc04784a1147e279a011c00701ee391c02780ef011e128415389e71d82147c1df86f5015a18b2004c4a10012008c01b400981de024c04784a11ff6) (q (ReplayFast.packedGroup 6 0x2d8a021c0070012021c01494ad0dee60f402180f300b6293c98b405b8012001c37b983d010e52b42398043946a4ffc203402f817e03d2004c009003a008c017986306fe2faa017c009003a0e6460940098046002419880298496001c37b983d0032005c41080288013008c0178c130012054400386f7004660f407a8019002e0c9c0388821000a391c5658c05016e46ea004c06b000a279c1c3800917d500be00386f700461ec40be8005065d005e00386f70a4200bca56802305220a3c41083c1077e00149ff936326a6007411d812d0482005c2e1826f01022d02017c28f000e1bdc02d8075077e00bc042851c805f001c37b807500ba101c02187b1017603bc14794ad00b60efc10b8387073a00bc1548beb2842523c1308082810b0064316835480eb0174203805b000e1bdc290800700ea0214043c62301e902163d8828f000e1bdc6738a131cb6098496e82152842020e117851c80eb1ec437380070dee0d4c04180750a39020e00386f706a6006418d873080eb0a44147801925fe18b41b485a903190176147805b01ce0a44011800b0091016e00386f70032008c410851f2bce016c02580ce80b7001c37b86d3080e00bc5824043ac46001e0078043000e011402d805d000a4ffc9b18023003a4d4c11d89b922fe090202dc00700b6006400780230f7248fc0f083ab2d320234003807508c2002c114971506ba011a03ac043000e01140078023011a28d43dc802b16dd011e2618084800f52b40034025ad32008a003c00f0086001c0118473011a012c005805103b6011c024400780ea003c72380250046020c01587b909ca1ee4015834b069a1c3c02781af003a001c8798033029d020e0468022804b085c723800f00860064041827f050204e420d8417080e00948694083842e391c00780430032020c14291b7004a0fd2041ce47001e010c00c80b30d72106c2038025811a0094385871107ce0a9c03983ab035d01d603a89e680ef04e4059828523a101d6011800f00ea012c0848475013d01d623989e680e70c0c169801c80bb01a40114043801e010c99a8c1300af008cbd483990039010e007800d028100a619380708033006401480571c8d006600c802304321efc15a8a59005220840b8800500260074010c23500e608d417a905e803f0114013401980ae00a400f8e47008a4ffc011804f08f202c4149801926c63bd4bfa80270b820084129959b0b8d00864dc93108033015c0148e47009e0a5400c85cd0b8a08ec11e80050ad200540f58271012e094a00cc029003e015c72393ff004602c40228043000a009c02e8019004201d44dc8077163a2cfa03bc46f1b262274097877d276901d61ce8e08804311e4006857313625ff403b40198086017402b80291c8e14d400c8021144e08f202ec0570052391c0028023003e4ffc23c9359136a42f42c0404380ae00a4723804f05260a54011801f27fe11e400e823b19c24d4c2e08249002e00640438eb707820efc0218877023a0e7c29c92892afa4dda02bc28d009d01464ef807d0836349491d8273236d00a60148023009e012c00582950526012606783c1077e0122014c475009e0a5401180290786002c11c846102c603740c682130406233410780f300ea0864022802710f6170c05b8767148206742b880d51c461d9c0288e5e8053013c1498023001621ec2e285c10472014c23084750052029c0f6983702c64cbc1e6402988c208e40278293052a21ec2e08a590052030a028c0f5001e19740b2823701062b4c9f48acc80531e3c0b1401f88d2119c028804f0526008c9ff804513aa02c400f83c1077e05340b89363000a0c7430f876700260d2c0e4801d023a09042a0848f0576304a00fc051004602c4233805d008a27540138dd1003e072402b877d0ef609c43d9801300520dd40f483712769015e0288023247e07ec00f8467008a009c04e89d500ba4ffc02b80451b9e07246e8800f01ea1d9c00981410dfe123c5908dcb1bd6629a02bc051008a009c04e93ff13aa373c011923f03c2119c00f81c9001a015c0a09075212a042202bc0510046007c0b182da803f01444ea8dd108ce013c14a80231dea10f43b3801331c6007c6c980290ede01d2014cae90dfe212200fc051008a009c04e93ff13aa10f46e797f50b8617040118ef531c6119c3b38dd104e200a4129801f08ce008c5828923091e0e1c1ce84630e522caa014c051087a27540098dd104e2008c1e1877d1dea638c233876700ae017402782930492048c41e802918620d94574409785824c42043c0971ba10176028802300ba021c11d405d80a2008c02e9353010f0014410405d88ce008c3df82190b820054129802b009e0a4c14a8dff09360274161404980ba012400e408582c60072028c9d508d2391a025c04b03f200742308051024a0b4a028cd87009740c40019699028e013c0da82330006084c028885900960474013851b019605a2005c009001640c4028821300065a640648233037e146c027812526f6282442c80a902d2247a005c00b10f6014c11c85c109c603141078201040607b41298375014a1e1c02ac29f009d002e04080cf0012033402a849b0882021c23a804f045211cc05b83bf078217e461880e10a2602143b480a904c6035c148836d00163c8c1aa40e1898a146c1e38108810b021455f40c7a13a) (ReplayFast.packedGroup 6 0x124ac3865d0c96010c84740498092010461d405583460b8a01ec03d1875012603d80bd0082068c07a85611061010601181a330c6010402281810092012c723819709a10126022804901ae0b8c72340418012010401087b30ec21ce4c31829880830024017c021004e00140174035af4622d4402855d18c6048407882d8804b1c9403240158ae61d42008c20d041203fa003c4750022126c00380210061001e011857b0afe001c0a480110042104c03397a90a36009401a8ef527422ed4a34823d27fe17742338ba9002a1b040074035800e15ecbd4851b004a15d44e980352f52579c753861700d900d600397a90af6004401093aa804b001cbd4857b002200840028092802300442d180230a3201a413685208023168c2908007016a003428c800500e203ac341842708e201bcad784f9080a00442c98580802b4a6c93e90bf250e010407e4007800e126c0a7962d002a4d8c0fc80070042110c2098055003a04cc99a810d086a10ac8e780350bf2009484980591d723cc40dd81b708ce016c027828d053a0edc33f93f104a5016e1ef8861269e03dc00e9413237a2d448cd93eb089a081402d80a3272e1bdc3d0822b2c65016e8d0919d008241ca02cc5750172008a012c14f138e005402a812504ea016418b80250a36410c8ea89a104890096b388022802b008c0a780070042104c4f591a9045600540648ef503663de48e34015829e27ac00380211f5d001e00a8007004a053a003c0150e1e1c5402a814f138e4d8ca5686f7000e007401181dd13722d4402cc60d24b9005601185210096015410c805b26c600542d1805d00b2062a02ed4ad0f6200749478c1300ba03ec003405da95a1ec4bdd84790922112c07b903902be14bc63980ad07c500563df82190096017c10e805d2b320054248808908fa1504223405f8b463e9202ec2190cc1016e02a800901a50156011808d1571010643587e50082026a016c055001e008c0438413307a52b402e802d20a6415402d80510f6200241a3875701bd017602883311042008a02dc413295a60f400e8055001e021c82a82f305ea0b747f48fd71dea402202ac41300120772029c0f5034a2ebc5da8ba90d821c02028c00f010e104ca56983d001207744884047875e1b8c0bc4033841a0a2408880628043008c00dc0210066165428d8047001a00cc2ca8021003e006c05585808037011c084800b0042007c4a58051069a053c00e801b098e041c133401b8036017c1e34051808e00844a5808d0f72007cb8a82d7009e1ee491f81df011a286c1b983750212098c0f98051019e4ffc1e34051829e3bd409485f8808f0144006804680a300cc00f9751009e014471180f50cba0e1cc53839d16cd00ce07a80530066126c0078207007a047a029c6f7008f126c010851a807b04ac05e864b023500ce010801f082600cc015980f001e00ac59987b1009e0a1c07a8ab3166a00f459f8cd301426034360865d11f223fc59484ef1082239418a95bb0df500ce00f8b388043007c28780211672007c28780211566123c15580f5166256e445c9343314e627c0bb40218a1e008456980ff017a03d414480db270d008628782070a26007c0108033001e00e45ef80c100c100e609b855d0b3a22dc3fe817b01ea056c0c4403380325474017c39700390086287839d070a30ecc318bee803f0084bd4802f000a20842908021005e00146c9877f1042007c05897a904264cd400c80330072011c0e381c1023a146c17e95e7045e100427c84f501922bf402780b1008a006414380e527fe1774029805512460e1c00786c117d9015600c802d05720a14048405380a6066494d405392460e1c72b4047804200bc0028d930efa00640f481930e8a0cb42e180af2fea011a01cc033004200bc0028d930efe006402a40338042007c632804e805f007c72380d70012007c723804f052200e400f802108865ea41098019029200cc68196150426110c00f802100a600cc00c81491a06164c0ab854d0266391c0278291050e0f04198821708265ea4168933509ce143c27d822f031a09842ba93f12512175c2039253001e10d403b964f23360a6c22690e5005d014e00f80210886045cbd482130032364c41080cf00e61dec28d821d0292579c1f2804f0da6066c04780e3080d00e604080488043007c0108e47009e0a441478009003a084c01c83c1025a43ccb1680532ce2144c21382a506c1014e00f80211c8e013c14782130072002404292948073007c0108e47009e0a3c10980190da62084b4c88090c5a146a010c01f00270074109823b0b72170c2e2808119de1bcc166802100250026004804e803f007c00e800b266a2e6200fc04f0012104c00f800b009611cc0d182d12f5200e465c808f02c6033c3ca8dd9068e01f404582cf2c1204540638f2c80730b440258473009e007c00484430072104c1438019239e014c03e832b13be0f7cb278861269e165cbbf4053809e007c005804b051e0a44024405180120064193941f25d5010e37d90d2805310d423c401f8046014c00c801f012a1e1c2348475021608a42398461001608f42e2943909920f1c8e2401f81e6118402980190046084c11e8d930b861dfc48584750389005e079801e8013008c00480070dee60f40438029295a010c00b805b080e11cc028405b800a03cc9b1801d1bd6))) (q (ReplayFast.packedGroup 5 0xb7a003c21301ea520c45988870326002c04081c70266001c1088027066259845d580152d1e2e7a00ac0f51d5a5d5c1f68e03174d001607a9483117223943cd8021073219741c3951f2392007430d825f069a0d1c002800f004a279c0058bd880070004008801303860024011800d18762cfc00a801701da03d4a4188b9268622fc001954b0035000e076800327fa006e2478c1c80072ed400f80ed00f603c401381cd07822f9c2e78002802f060c0e981d501ea03b43d38bb51382250400f80b700f611bc01381330662574200ac0230002003459f82130a9a005c5fa83ad002a060c0e2804b038d005e0059520802b00340008b3f002630ec00881c30012008c00a801b002e003a00dc00d0a9a004c61d8001167e008cb4c80b9186a153c6134017803a03b41a187fb02aa2f9c5da807b003e000c013401581ea03b43d389c32f52003ca7a88b31172221c9a1848f183a036c9fe8e0329963d140d6807f02e6056401940018026003400080ed002e2ed2000c0d10346004c00484130046003400880f5002e2ebc0189219071200040d18ba1002a003c08087b9069a02343908ba91756252c4c0401581ea0e6c012801d09c62e7a000d58d117223949a188b32766157c3cd866f009a254c4f980d927da577c14585df0c063b4c415881f26da3b0c315833d0dba0002009c49b0013008c0098015295a0024006801101ea05045d78b25006206940ee87a71e8207dc05b81331f71005600a8009004600345d280372f5200b200ac023002700ac016803a8007013c109801f000603cc0094003803a21b44f3828f0c72000c16f400da66a008c006803d00221ec41a68347001e005402181c3069a003c1a380c117be00e45cf401596720304594400d807a1ec40088049001a003c00d8023002a03045998b2909c601e459280192a39006e0248011001a003c3d8801b00d6008c3d98015078a26c4017817d03c2157409b8eb5013207f400393670ec602dca2a87eb108a27dc014401b8f620144017801b007500be0208ba88037004401187b1009203d43d38045003600bc0d283ad030a00d2022c027029609f402289e700620c1a024c7b11672010e0208bae807b008cc3193351ec900ee0048ba4805f1ec401898111741004607f802f007a4cd455f803b01ea00bc569801115b219744bd403d9566005c55f403b80122afa017cabf0936002200bc009004200bc00b802f00120084011800b0076023465c8298807700bc00480210086012408183ed0092010400480bd03fe03d401e803b1af500be004802113ce0024021802e8093123c004404380f6002420980bd003207fc07a8055085e) (q (ReplayFast.packedGroup 4 0x1b0498d4001802600145d780011672015c001400780263084002c003000200142ad8b3301ea000c002855b0012104c0118011000e5ea400794f5116e22e447d88e517520064010865d0d22482c3ba81130eb24b84381842f0541001e00180050ab62ea400e83990005001600180010022004c0e180090826008c07a800502ee0694109801f00321974027828707320074c5383872416058437d816701d64b8404084e3123e08741ff90dc800b000400880230012004c0e18003000a2c94006800700160054bd48fae802b2e7c00780c11f5d002e00880230012004c0e18003000a000459280071742002c1a383830039002e00080110046002400981c3000600145929671001e001c5d0872b042603d4a4188b511e200346c9804f0efa1dfc005816d2bce4e845d48faf00a65ac413582930f1e1b04097875d108a3a9c3448ba707da08c2005c0130a36000c00880230012004c0e1800500022c940038ba10e560eb407a94831166221c3cd800b2ce200540078bab0db61f2409f400b8006004401180090026070c0028001164a001c5d0872b01ea520c45b8843113622ec3cd8413173e005c198968f0266002c5d594eb008e044c18a4017ad32009ca34803e80172e7c0008b2500460044005800f01820d52005d7a90f72049c374801d05aa) (ReplayFast.packedGroup 0 0xc0098009001a03d40028baf017e00840038001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37749 : (runProg 6 (evenMask 217) (s37749,get4 s37749 0) p37749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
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
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h44 h76 h84 h86 h88 h94 h102 h104 h106 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,Z6808,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),Z4448,(R Z7360 u118 118),(R u15 Z761 15)⟩,⟨Z1799,(R (R Z5266 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u49 Z2597 49),Z6111,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z159,Z3666,Z6913,Z159⟩,⟨(R u30 Z1094 30),(R (R Z4773 u20 20) u84 84),(R Z7655 u44 44),(R u30 Z1094 30)⟩,⟨(R Z2001 u40 40),(R (R Z5397 u86 86) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),Z6255,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 Z386 104),Z3863,Z7050,(R u104 Z386 104)⟩,⟨(R Z1335 u94 94),(R Z4978 u76 76),(R Z7834 u44 44),(R Z1335 u94 94)⟩,⟨Z2231,Z5715,Z2231,Z2231⟩,⟨(R Z3092 u44 44),Z6540,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z591 u44 44),Z4180,(R Z7161 u118 118),(R Z591 u44 44)⟩,⟨(R u30 Z1506 30),Z5171,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2397 u106 106),Z5964,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3251 127),(R Z6680 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3501,Z6840,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4548,(R Z7448 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R (R Z5294 u20 20) u84 84) u106 106),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2658,Z6155,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z212 1),Z3724,(R Z6944 u118 118),(R u1 Z212 1)⟩,⟨(R u88 Z1216 88),Z4866,(R Z7736 u44 44),(R u88 Z1216 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5520,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6292 u122 122),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3976 u76 76),Z7074,(R u65 Z434 65)⟩,⟨Z1381,(R Z5052 u76 76),(R (R Z7851 u118 118) u122 122),Z1381⟩,⟨(R (R Z2294 u76 76) u106 106),Z5766,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3122,(R Z6567 u122 122),Z3122,Z3122⟩⟩,⟨⟨Z669,(R (R Z4212 u20 20) u84 84),(R Z7186 u118 118),Z669⟩,⟨(R u30 Z1522 30),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6014,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3269 63),(R Z6706 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z6870,(R u1 Z42 1)⟩,⟨(R Z915 u86 86),(R Z4652 u106 106),(R Z7577 u122 122),(R Z915 u86 86)⟩,⟨(R u104 Z1861 104),(R (R Z5312 u20 20) u84 84),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2699 u84 84),Z6182,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R Z269 u38 38),Z3765,Z6992,(R Z269 u38 38)⟩,⟨Z1265,(R (R (R Z4922 u20 20) u76 76) u84 84),(R Z7759 u44 44),Z1265⟩,⟨Z2108,Z5550,Z2108,Z2108⟩,⟨Z2977,Z6412,Z2977,Z2977⟩⟩,⟨⟨Z483,(R Z4052 u76 76),Z7108,Z483⟩,⟨Z1407,(R Z5074 u86 86),Z1407,Z1407⟩,⟨Z2341,Z5828,Z2341,Z2341⟩,⟨(R u127 Z3163 127),(R Z6596 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4248 u20 20) u84 84),(R Z7233 u44 44),(R Z718 u94 94)⟩,⟨(R u88 Z1650 88),(R (R Z5220 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2525 113),Z6039,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3316,Z6731,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,Z6889,(R u1 Z92 1)⟩,⟨Z1063,Z4720,(R Z7622 u122 122),Z1063⟩,⟨(R u102 Z1906 102),(R Z5352 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2776 u38 38),Z6219,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,(R (R Z7029 u44 44) u118 118),(R u79 Z331 79)⟩,⟨Z1297,(R (R Z4942 u76 76) u86 86),(R (R Z7789 u44 44) u118 118),Z1297⟩,⟨(R Z2157 u44 44),Z5630,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3031 63),Z6456,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4120 u76 76),(R Z7136 u122 122),(R u15 Z525 15)⟩,⟨(R u30 Z1454 30),Z5116,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨Z2367,Z5864,Z2367,Z2367⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),(R Z6626 u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z743 79),Z4360,(R Z7282 u122 122),(R u79 Z743 79)⟩,⟨Z1736,(R (R Z5243 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u49 Z2543 49),Z6079,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,Z6752,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3463,Z6815,(R u1 Z7 1)⟩,⟨(R u15 Z765 15),Z4464,(R Z7389 u44 44),(R u15 Z765 15)⟩,⟨Z1812,(R (R Z5271 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2622 113),Z6124,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z174,Z3684,Z6920,Z174⟩,⟨(R Z1153 u24 24),(R (R Z4780 u20 20) u84 84),(R Z7673 u44 44),(R Z1153 u24 24)⟩,⟨(R u104 Z2010 104),(R (R Z5402 u86 86) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2860,Z6263,Z2860,Z2860⟩⟩,⟨⟨(R u88 Z393 88),Z3873,Z7055,(R u88 Z393 88)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5004 u76 76),(R Z7838 u118 118),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2238,(R Z5733 u106 106),Z2238,Z2238⟩,⟨(R Z3097 u44 44),(R Z6551 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4190 u20 20) u84 84) u86 86),(R (R Z7165 u44 44) u118 118),(R u15 Z630 15)⟩,⟨(R u30 Z1510 30),(R Z5177 u106 106),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5984,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z6688 u44 44) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,Z6845,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4572,(R Z7452 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1848,(R (R Z5299 u20 20) u84 84),Z1848,Z1848⟩,⟨(R Z2670 u20 20),(R Z6162 u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3745,(R Z6966 u44 44),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4887 u106 106),(R Z7740 u122 122),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u104 Z2074 104),Z5527,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2917 49),Z6311,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3992,(R Z7080 u118 118),(R u65 Z446 65)⟩,⟨Z1389,(R (R Z5060 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2304,(R Z5773 u106 106),Z2304,Z2304⟩,⟨(R u63 Z3127 63),Z6572,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z686,(R (R Z4224 u20 20) u84 84),(R Z7197 u44 44),Z686⟩,⟨Z1553,(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),Z1553,Z1553⟩,⟨Z2499,Z6019,Z2499,Z2499⟩,⟨(R u63 Z3273 63),(R (R Z6712 u118 118) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R Z6875 u44 44),(R u65 Z62 65)⟩,⟨Z960,(R Z4668 u106 106),(R Z7592 u44 44),Z960⟩,⟨Z1868,(R Z5328 u86 86),Z1868,Z1868⟩,⟨(R u49 Z2712 49),Z6194,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3774,Z6997,(R Z273 u38 38)⟩,⟨Z1283,(R (R (R Z4926 u20 20) u76 76) u84 84),Z7763,Z1283⟩,⟨(R Z2134 u106 106),(R Z5567 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2986,Z6428,Z2986,Z2986⟩⟩,⟨⟨Z502,(R Z4072 u76 76),(R Z7113 u44 44),Z502⟩,⟨Z1424,(R (R Z5081 u86 86) u106 106),Z1424,Z1424⟩,⟨Z2345,(R Z5839 u106 106),Z2345,Z2345⟩,⟨Z3175,Z6608,Z3175,Z3175⟩⟩,⟨⟨(R Z722 u94 94),(R Z4260 u86 86),Z7248,(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5225 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6049,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z6736,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R Z6896 u44 44),(R u65 Z116 65)⟩,⟨(R Z1070 u86 86),(R Z4733 u76 76),Z7627,(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5366 u86 86) u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2806,Z6224,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R Z7033 u122 122),(R u79 Z343 79)⟩,⟨(R u30 Z1301 30),(R (R Z4949 u76 76) u86 86),(R Z7794 u118 118),(R u30 Z1301 30)⟩,⟨(R Z2210 u44 44),Z5662,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6473 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4128 u86 86),Z7142,(R u79 Z555 79)⟩,⟨Z1491,Z5134,Z1491,Z1491⟩,⟨(R Z2373 u38 38),Z5870,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),Z6659,(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z747 79),Z4392,(R (R Z7286 u44 44) u122 122),(R u79 Z747 79)⟩,⟨(R u102 Z1757 102),(R (R Z5247 u20 20) u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2547 49),Z6087,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,Z6761,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,Z6820,(R u1 Z15 1)⟩,⟨(R u79 Z786 79),(R Z4488 u106 106),Z7419,(R u79 Z786 79)⟩,⟨Z1817,(R (R Z5275 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6136,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3701,(R Z6931 u122 122),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R Z4785 u86 86),(R Z7679 u44 44),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5413 u86 86),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6278,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3881,Z7062,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1355,(R Z5011 u76 76),(R Z7843 u44 44),Z1355⟩,⟨Z2274,Z5746,Z2274,Z2274⟩,⟨Z3114,Z6556,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4196 u20 20) u84 84),(R Z7169 u122 122),(R u79 Z646 79)⟩,⟨(R u30 Z1514 30),Z5186,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5994,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6695 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z6850,(R u65 Z34 65)⟩,⟨(R Z887 u20 20),Z4588,(R Z7480 u44 44),(R Z887 u20 20)⟩,⟨Z1852,(R (R Z5303 u20 20) u84 84),Z1852,Z1852⟩,⟨Z2684,(R Z6167 u122 122),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z238 65),Z3756,(R Z6970 u122 122),(R u65 Z238 65)⟩,⟨Z1235,Z4900,Z7745,Z1235⟩,⟨Z2084,(R Z5535 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z6328,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4020,Z7098,(R u65 Z452 65)⟩,⟨Z1394,(R (R Z5065 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2321,Z5785,Z2321,Z2321⟩,⟨(R u63 Z3138 63),(R Z6584 u44 44),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z4236 u20 20) u84 84),(R Z7201 u122 122),(R u30 Z691 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6027 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),Z6719,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3604,(R Z6880 u122 122),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z4684,(R Z7596 u122 122),(R Z966 u84 84)⟩,⟨Z1887,(R (R Z5333 u86 86) u106 106),Z1887,Z1887⟩,⟨(R u113 Z2739 113),Z6199,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3799,Z7006,(R Z294 u86 86)⟩,⟨Z1288,(R (R (R Z4931 u20 20) u76 76) u84 84),(R Z7767 u122 122),Z1288⟩,⟨Z2143,Z5577,Z2143,Z2143⟩,⟨Z2990,Z6440,Z2990,Z2990⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4092 u76 76),(R Z7117 u122 122),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1442 u84 84),(R Z5087 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2351,(R Z5847 u106 106),Z2351,Z2351⟩,⟨(R u30 Z3186 30),Z6614,(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4306 u86 86),(R Z7255 u118 118),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5231 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6062,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,Z6742,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R Z6900 u122 122),(R u65 Z127 65)⟩,⟨Z1075,(R Z4747 u76 76),(R Z7631 u122 122),Z1075⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5372 u86 86),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2826 63),(R Z6231 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z354,Z3847,Z7038,Z354⟩,⟨(R u30 Z1305 30),(R Z4967 u76 76),(R Z7809 u44 44),(R u30 Z1305 30)⟩,⟨Z2217,(R Z5688 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3061 127),Z6484,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z567,Z4144,(R Z7147 u44 44),Z567⟩,⟨(R Z1495 u94 94),(R Z5141 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2378,Z5915,Z2378,Z2378⟩,⟨(R u63 Z3237 63),(R Z6666 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4408,(R Z7290 u118 118),(R u79 Z751 79)⟩,⟨Z1771,(R (R Z5255 u20 20) u84 84),Z1771,Z1771⟩,⟨(R u49 Z2551 49),(R Z6094 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,Z6769,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z6825,(R u65 Z21 65)⟩,⟨(R u79 Z794 79),Z4504,(R Z7432 u118 118),(R u79 Z794 79)⟩,⟨Z1828,(R (R Z5289 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2645,Z6147,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3718,Z6940,(R u1 Z200 1)⟩,⟨Z1167,(R Z4795 u86 86),(R Z7684 u122 122),Z1167⟩,⟨(R u104 Z2065 104),Z5486,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2892 88),(R Z6286 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,Z7069,(R u1 Z414 1)⟩,⟨Z1370,(R (R Z5038 u76 76) u106 106),(R (R Z7847 u44 44) u122 122),Z1370⟩,⟨(R (R Z2290 u76 76) u106 106),Z5751,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3118 u122 122),(R Z6561 u118 118),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4204 u20 20) u84 84),Z7173,(R u79 Z657 79)⟩,⟨(R u30 Z1518 30),Z5192,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6000,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),(R Z6702 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R Z6855 u122 122),(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4636,(R Z7485 u122 122),(R (R Z911 u84 84) u86 86)⟩,⟨(R u104 Z1857 104),(R (R Z5308 u20 20) u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2695 u84 84),Z6172,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z249,Z3761,Z6978,Z249⟩,⟨Z1259,(R Z4916 u76 76),Z7755,Z1259⟩,⟨Z2099,(R Z5544 u106 106),Z2099,Z2099⟩,⟨(R u113 Z2958 113),(R Z6342 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z475,Z4036,Z7103,Z475⟩,⟨Z1400,(R (R Z5069 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2331,(R Z5819 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3152 127),Z6590,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z708,(R (R Z4242 u20 20) u84 84),(R Z7222 u44 44),Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5212 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2520 49),Z6034,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3297 127),Z6727,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,Z6884,(R u65 Z70 65)⟩,⟨Z1025,Z4704,(R Z7604 u122 122),Z1025⟩,⟨(R Z1896 u38 38),(R Z5341 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2750 u118 118),Z6211,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3814,Z7023,(R u15 Z308 15)⟩,⟨(R u30 Z1293 30),(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z7782 u44 44),(R u30 Z1293 30)⟩,⟨Z2153,Z5585,Z2153,Z2153⟩,⟨(R u63 Z3023 63),(R Z6446 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4104 u76 76),(R Z7132 u44 44),(R u15 Z513 15)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5105,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2358,(R Z5852 u106 106),Z2358,Z2358⟩,⟨(R u30 Z3196 30),Z6619,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4344 u106 106),(R Z7263 u118 118),(R u15 Z737 15)⟩,⟨Z1712,(R (R Z5235 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2539 113),Z6068,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3352,(R Z6746 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3654,Z6907,Z139⟩,⟨(R u30 Z1084 30),(R (R (R Z4768 u20 20) u84 84) u86 86),Z7648,(R u30 Z1084 30)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5379 u86 86),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2841 127),Z6244,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3858,Z7044,(R (R Z378 u24 24) u40 40)⟩,⟨Z1316,(R Z4973 u76 76),(R Z7814 u122 122),Z1316⟩,⟨Z2224,Z5701,Z2224,Z2224⟩,⟨Z3073,Z6535,Z3073,Z3073⟩⟩,⟨⟨(R Z587 u44 44),(R Z4164 u106 106),(R Z7151 u122 122),(R Z587 u44 44)⟩,⟨(R u30 Z1502 30),Z5153,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u102 Z2388 102),Z5959,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3247 63),(R Z6672 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4428,(R Z7331 u122 122),(R u79 Z757 79)⟩,⟨Z1788,(R (R Z5260 u20 20) u84 84),Z1788,Z1788⟩,⟨(R (R Z2593 u118 118) u122 122),Z6103,(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩,⟨Z3420,(R Z6788 u44 44),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,Z6809,(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z4452,(R Z7361 u122 122),(R u15 Z762 15)⟩,⟨Z1800,(R (R Z5267 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u49 Z2598 49),Z6112,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3668,Z6914,(R Z164 u20 20)⟩,⟨Z1095,(R (R Z4774 u20 20) u84 84),(R Z7658 u118 118),Z1095⟩,⟨(R Z2002 u40 40),(R (R Z5398 u86 86) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z6256,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3864,(R Z7051 u118 118),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z4983 u76 76),(R (R Z7835 u44 44) u118 118),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2235,Z5716,Z2235,Z2235⟩,⟨(R Z3094 u44 44),Z6546,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,Z4184,(R Z7162 u122 122),Z618⟩,⟨(R u30 Z1507 30),(R Z5173 u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2401,Z5968,Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R (R Z6683 u44 44) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3503,Z6842,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4560,Z7449,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1845 104),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2664,Z6156,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z213 1),Z3733,(R Z6945 u122 122),(R u1 Z213 1)⟩,⟨(R u88 Z1217 88),(R Z4883 u106 106),Z7737,(R u88 Z1217 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5521,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6298,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3980,(R Z7077 u44 44),(R u65 Z437 65)⟩,⟨Z1382,(R Z5053 u76 76),(R (R Z7852 u118 118) u122 122),Z1382⟩,⟨Z2295,Z5767,Z2295,Z2295⟩,⟨(R Z3123 u122 122),(R Z6568 u122 122),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z671,(R (R Z4214 u20 20) u84 84),Z7192,Z671⟩,⟨(R u30 Z1523 30),(R (R (R Z5197 u20 20) u84 84) u86 86),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u104 Z2491 104),Z6015,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3270 63),(R Z6707 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z6871,(R u1 Z43 1)⟩,⟨Z917,(R Z4656 u106 106),Z7588,Z917⟩,⟨(R u104 Z1862 104),(R Z5317 u86 86),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2700,Z6184,Z2700,Z2700⟩⟩,⟨⟨(R Z270 u38 38),Z3769,Z6993,(R Z270 u38 38)⟩,⟨Z1267,(R (R (R Z4923 u20 20) u76 76) u84 84),(R Z7760 u44 44),Z1267⟩,⟨(R Z2130 u106 106),Z5562,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2978,Z6414,Z2978,Z2978⟩⟩,⟨⟨Z484,(R (R (R Z4054 u20 20) u76 76) u84 84),Z7109,Z484⟩,⟨Z1410,(R Z5076 u86 86),Z1410,Z1410⟩,⟨Z2342,Z5831,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z6599 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,(R (R Z4249 u20 20) u84 84),Z7234,Z719⟩,⟨(R u88 Z1652 88),(R (R Z5222 u20 20) u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2526 113),Z6040,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,Z6732,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,Z6891,(R u1 Z103 1)⟩,⟨Z1064,Z4724,(R Z7624 u44 44),Z1064⟩,⟨Z1923,(R Z5359 u86 86),Z1923,Z1923⟩,⟨(R Z2777 u38 38),Z6220,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3828,(R (R Z7030 u44 44) u122 122),(R u79 Z334 79)⟩,⟨Z1298,(R (R Z4944 u76 76) u86 86),(R (R Z7790 u44 44) u122 122),Z1298⟩,⟨(R Z2158 u44 44),(R Z5632 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3037 63),Z6460,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4121 u20 20) u84 84),Z7139,(R u15 Z531 15)⟩,⟨(R u30 Z1455 30),Z5127,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2369 u38 38),Z5865,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6627 u122 122),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z744 79),Z4364,(R Z7283 u44 44),(R u79 Z744 79)⟩,⟨(R Z1737 u38 38),(R (R Z5244 u20 20) u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),(R Z6083 u44 44),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,Z6754,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R Z6816 u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z4468,(R (R Z7390 u44 44) u118 118),(R u15 Z766 15)⟩,⟨Z1813,(R (R Z5272 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u113 Z2623 113),Z6131,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3686,Z6922,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),(R (R Z4781 u20 20) u84 84),Z7674,(R Z1154 u24 24)⟩,⟨(R u104 Z2013 104),(R Z5404 u86 86),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2870,Z6264,Z2870,Z2870⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3874,Z7056,(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5005 u76 76) u106 106),(R Z7839 u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2240,(R Z5734 u106 106),Z2240,Z2240⟩,⟨Z3105,(R Z6552 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4191 u20 20) u84 84) u86 86),(R (R Z7166 u44 44) u122 122),(R u15 Z631 15)⟩,⟨(R u30 Z1511 30),Z5183,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5990,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),Z6690,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,(R Z6846 u118 118),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4576,Z7458,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1849 104),(R (R Z5300 u20 20) u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2671 u20 20),(R Z6163 u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3746,Z6967,(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4888 u106 106),Z7742,(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u104 Z2076 104),Z5531,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2920 49),Z6312,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4000,(R Z7081 u122 122),(R u65 Z447 65)⟩,⟨Z1390,(R (R Z5061 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2313,Z5774,Z2313,Z2313⟩,⟨(R u63 Z3128 63),Z6579,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u30 Z688 30),(R (R (R Z4228 u20 20) u84 84) u106 106),Z7198,(R u30 Z688 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2503,(R Z6022 u118 118),Z2503,Z2503⟩,⟨(R u63 Z3274 63),Z6713,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R (R Z6876 u44 44) u118 118),(R u65 Z63 65)⟩,⟨Z961,(R Z4672 u106 106),Z7593,Z961⟩,⟨Z1871,(R Z5329 u86 86),Z1871,Z1871⟩,⟨(R u49 Z2717 49),Z6195,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3793,Z6998,(R u102 Z282 102)⟩,⟨Z1285,(R (R (R Z4927 u20 20) u76 76) u84 84),(R Z7764 u118 118),Z1285⟩,⟨Z2135,(R Z5568 u106 106),Z2135,Z2135⟩,⟨Z2987,(R Z6432 u44 44),Z2987,Z2987⟩⟩,⟨⟨(R Z506 u76 76),(R Z4076 u76 76),Z7114,(R Z506 u76 76)⟩,⟨Z1427,(R Z5083 u86 86),Z1427,Z1427⟩,⟨Z2347,(R Z5842 u106 106),Z2347,Z2347⟩,⟨Z3177,(R Z6610 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R Z723 u94 94),(R Z4264 u86 86),Z7251,(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5227 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6050,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3322,Z6738,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z6897,(R u65 Z117 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z7628 u118 118),(R Z1071 u86 86)⟩,⟨(R u102 Z1955 102),(R Z5369 u86 86),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2808 63),(R Z6226 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3832,(R Z7034 u118 118),(R u79 Z346 79)⟩,⟨Z1302,(R (R Z4950 u76 76) u86 86),(R Z7795 u122 122),Z1302⟩,⟨(R Z2211 u44 44),(R Z5665 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6474 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4132,(R Z7143 u118 118),(R u79 Z556 79)⟩,⟨Z1492,Z5136,Z1492,Z1492⟩,⟨(R Z2374 u38 38),Z5871,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3233 63),Z6660,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4396 u106 106),Z7287,(R u79 Z748 79)⟩,⟨(R Z1762 u106 106),(R (R Z5248 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2548 49),Z6088,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,(R Z6762 u118 118),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z6821,(R u1 Z18 1)⟩,⟨(R u79 Z787 79),Z4492,(R Z7421 u118 118),(R u79 Z787 79)⟩,⟨Z1818,(R (R Z5276 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u113 Z2634 113),Z6138,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3703,Z6934,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R Z4788 u86 86),(R (R Z7680 u44 44) u118 118),(R u88 Z1161 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5414 u86 86),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6279,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3882,Z7065,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1364,(R (R Z5014 u76 76) u106 106),(R (R Z7844 u44 44) u118 118),Z1364⟩,⟨Z2276,Z5748,Z2276,Z2276⟩,⟨Z3115,Z6558,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4198 u20 20) u84 84),(R Z7170 u118 118),(R u79 Z647 79)⟩,⟨(R u30 Z1515 30),Z5188,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5996,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6696 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R Z6851 u44 44),Z35⟩,⟨(R Z888 u20 20),(R Z4624 u106 106),(R (R Z7481 u44 44) u118 118),(R Z888 u20 20)⟩,⟨Z1853,(R (R Z5305 u20 20) u84 84),Z1853,Z1853⟩,⟨Z2687,(R Z6168 u122 122),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z239 65),Z3758,Z6972,(R u65 Z239 65)⟩,⟨Z1239,(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z7746 u118 118),Z1239⟩,⟨Z2086,Z5538,Z2086,Z2086⟩,⟨(R u113 Z2953 113),(R Z6332 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,(R Z4024 u106 106),Z7099,Z459⟩,⟨Z1395,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1395,Z1395⟩,⟨Z2326,Z5786,Z2326,Z2326⟩,⟨(R u63 Z3139 63),Z6586,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z693,(R (R Z4238 u20 20) u84 84),Z7215,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6028 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),Z6721,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z6881 u118 118),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),Z4688,(R Z7600 u44 44),(R Z967 u84 84)⟩,⟨(R Z1892 u38 38),(R Z5334 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2743 113),Z6200,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z300,Z3800,(R Z7007 u118 118),Z300⟩,⟨(R u30 Z1289 30),(R (R (R Z4933 u20 20) u76 76) u84 84),(R (R Z7768 u118 118) u122 122),(R u30 Z1289 30)⟩,⟨Z2144,Z5580,Z2144,Z2144⟩,⟨Z2991,(R Z6442 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4096 u76 76) u106 106),Z7128,(R Z510 u106 106)⟩,⟨(R Z1443 u76 76),Z5102,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2352,(R Z5848 u106 106),Z2352,Z2352⟩,⟨Z3191,Z6615,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z731 15),(R Z4308 u86 86),(R Z7256 u122 122),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5232 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6063,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R Z6743 u44 44),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,Z6901,(R u65 Z128 65)⟩,⟨(R u30 Z1081 30),(R (R Z4751 u20 20) u84 84),(R (R Z7632 u118 118) u122 122),(R u30 Z1081 30)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5374 u86 86),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2834 127),(R Z6232 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z364,Z3848,Z7040,Z364⟩,⟨(R u30 Z1306 30),(R Z4968 u76 76),(R (R Z7811 u44 44) u122 122),(R u30 Z1306 30)⟩,⟨Z2218,(R Z5689 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3062 127),(R Z6488 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z573,Z4150,Z7148,Z573⟩,⟨(R Z1496 u94 94),Z5144,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u102 Z2382 102),Z5954,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),(R Z6667 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4412,(R Z7291 u122 122),(R u79 Z752 79)⟩,⟨Z1783,(R (R Z5256 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u113 Z2570 113),(R Z6095 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3415,Z6781,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z6826,(R u65 Z22 65)⟩,⟨(R Z810 u76 76),Z4508,Z7444,(R Z810 u76 76)⟩,⟨Z1834,(R (R Z5290 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2647,Z6148,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3719,(R Z6941 u44 44),(R u1 Z201 1)⟩,⟨Z1171,(R Z4798 u86 86),(R (R Z7687 u118 118) u122 122),Z1171⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5509,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6288 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3950,Z7070,(R u1 Z415 1)⟩,⟨Z1371,(R (R Z5041 u76 76) u106 106),(R (R (R Z7848 u44 44) u118 118) u122 122),Z1371⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5761 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3119 u122 122),(R Z6562 u118 118),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4206 u20 20) u84 84),Z7179,(R u79 Z658 79)⟩,⟨(R u30 Z1519 30),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6007,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),(R Z6703 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,Z6860,(R u1 Z39 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4640,(R Z7486 u118 118),(R (R Z912 u84 84) u86 86)⟩,⟨Z1858,(R (R Z5309 u20 20) u84 84),Z1858,Z1858⟩,⟨(R Z2696 u84 84),Z6174,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z258,Z3762,Z6979,Z258⟩,⟨Z1260,(R Z4917 u76 76),Z7756,Z1260⟩,⟨Z2102,Z5546,Z2102,Z2102⟩,⟨(R Z2961 u122 122),(R Z6344 u118 118),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z478,Z4040,Z7104,Z478⟩,⟨Z1401,(R (R Z5070 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2338,(R Z5821 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3153 127),Z6591,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z710,(R (R Z4243 u20 20) u84 84),Z7223,Z710⟩,⟨Z1606,(R (R Z5214 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2521 49),Z6035,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3298 127),Z6728,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,Z6885,(R u65 Z71 65)⟩,⟨Z1046,Z4708,(R Z7611 u122 122),Z1046⟩,⟨(R u102 Z1899 102),(R Z5348 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2757,Z6212,Z2757,Z2757⟩⟩,⟨⟨(R u15 Z309 15),Z3816,(R Z7026 u122 122),(R u15 Z309 15)⟩,⟨(R u30 Z1294 30),(R (R Z4938 u76 76) u86 86),Z7783,(R u30 Z1294 30)⟩,⟨Z2154,Z5600,Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R Z6447 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4108 u76 76),Z7133,(R u15 Z518 15)⟩,⟨Z1447,(R Z5108 u106 106),Z1447,Z1447⟩,⟨Z2360,Z5853,Z2360,Z2360⟩,⟨(R u30 Z3197 30),(R Z6622 u118 118),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z739 15),Z4348,(R Z7264 u122 122),(R u15 Z739 15)⟩,⟨(R Z1733 u38 38),(R (R Z5236 u20 20) u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2540 113),Z6070,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z6747 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3661,Z6908,Z141⟩,⟨(R u30 Z1085 30),(R (R Z4770 u20 20) u84 84),(R Z7650 u118 118),(R u30 Z1085 30)⟩,⟨Z1977,(R Z5380 u86 86),Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6246,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3860,Z7047,(R (R Z379 u24 24) u40 40)⟩,⟨Z1317,(R Z4974 u76 76),(R Z7816 u122 122),Z1317⟩,⟨Z2225,Z5704,Z2225,Z2225⟩,⟨Z3080,Z6536,Z3080,Z3080⟩⟩,⟨⟨(R Z588 u44 44),Z4168,(R Z7158 u44 44),(R Z588 u44 44)⟩,⟨(R u30 Z1503 30),Z5155,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u102 Z2389 102),Z5960,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3248 127),(R Z6674 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z758,Z4432,(R Z7338 u44 44),Z758⟩,⟨Z1789,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1789,Z1789⟩,⟨Z2594,Z6104,Z2594,Z2594⟩,⟨Z3432,Z6790,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R Z6813 u44 44),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z4456,(R Z7365 u44 44),(R u15 Z763 15)⟩,⟨Z1808,(R (R Z5269 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u49 Z2610 49),Z6120,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3670,(R Z6915 u118 118),(R Z165 u20 20)⟩,⟨(R u30 Z1096 30),(R (R Z4776 u20 20) u84 84),(R Z7662 u44 44),(R u30 Z1096 30)⟩,⟨(R u104 Z2004 104),(R (R Z5399 u86 86) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2855,Z6260,Z2855,Z2855⟩⟩,⟨⟨(R u88 Z391 88),Z3866,(R Z7052 u122 122),(R u88 Z391 88)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z4987 u76 76),(R (R Z7836 u44 44) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2236,Z5729,Z2236,Z2236⟩,⟨(R Z3095 u44 44),Z6547,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4188,(R Z7163 u44 44),(R u15 Z621 15)⟩,⟨(R u30 Z1508 30),(R Z5174 u106 106),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5970,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z6684 u44 44) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R Z6843 u44 44),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4564 u106 106),Z7450,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1846,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1846,Z1846⟩,⟨Z2668,Z6159,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z6961,(R u65 Z221 65)⟩,⟨(R u88 Z1228 88),(R Z4884 u106 106),Z7738,(R u88 Z1228 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5522,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2912,Z6304,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3982 u20 20) u84 84),Z7078,(R u65 Z440 65)⟩,⟨Z1387,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1387,Z1387⟩,⟨Z2300,(R Z5769 u106 106),Z2300,Z2300⟩,⟨Z3124,Z6570,Z3124,Z3124⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4216 u20 20) u84 84),Z7193,(R u30 Z677 30)⟩,⟨(R u30 Z1525 30),(R (R (R Z5198 u20 20) u84 84) u86 86),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2493,Z6016,Z2493,Z2493⟩,⟨(R u63 Z3271 63),(R Z6708 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3577,(R Z6873 u122 122),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z4660 u106 106),Z7589,(R Z940 u20 20)⟩,⟨(R u104 Z1863 104),(R Z5319 u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2706 49),Z6186,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3771,Z6995,(R Z271 u38 38)⟩,⟨Z1268,(R (R (R Z4924 u20 20) u76 76) u84 84),(R (R Z7761 u44 44) u118 118),Z1268⟩,⟨(R Z2131 u106 106),Z5565,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2981,Z6416,Z2981,Z2981⟩⟩,⟨⟨Z485,(R (R (R Z4056 u20 20) u76 76) u84 84),Z7110,Z485⟩,⟨Z1413,(R Z5077 u86 86),Z1413,Z1413⟩,⟨Z2343,Z5834,Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z6600 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4250 u20 20) u84 84),(R Z7236 u118 118),(R Z720 u94 94)⟩,⟨(R Z1655 u94 94),(R (R Z5223 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2527 113),Z6042,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z6733,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,Z6893,(R u1 Z104 1)⟩,⟨Z1065,Z4728,(R (R Z7625 u44 44) u118 118),Z1065⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5362 u86 86),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2778 u38 38),Z6222,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,Z7031,(R u79 Z340 79)⟩,⟨(R u30 Z1299 30),(R (R (R Z4945 u76 76) u86 86) u106 106),Z7791,(R u30 Z1299 30)⟩,⟨(R Z2159 u44 44),Z5652,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3045 127),Z6464,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4122 u20 20) u84 84),(R Z7140 u44 44),(R u79 Z550 79)⟩,⟨Z1473,Z5128,Z1473,Z1473⟩,⟨(R Z2370 u38 38),Z5867,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6628 u122 122),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4372,(R Z7284 u44 44),(R u79 Z745 79)⟩,⟨(R u102 Z1750 102),(R (R Z5245 u20 20) u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2545 49),(R Z6084 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,Z6755,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R Z6817 u122 122),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4476,(R Z7394 u122 122),(R u15 Z767 15)⟩,⟨Z1814,(R (R Z5273 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u113 Z2624 113),Z6132,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3688,(R Z6927 u44 44),(R Z189 u76 76)⟩,⟨(R u88 Z1156 88),(R (R Z4782 u20 20) u84 84),(R Z7677 u122 122),(R u88 Z1156 88)⟩,⟨Z2029,(R Z5408 u86 86),Z2029,Z2029⟩,⟨(R Z2880 u40 40),Z6272,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u88 Z396 88),Z3875,Z7058,(R u88 Z396 88)⟩,⟨Z1341,(R Z5008 u76 76),(R Z7841 u122 122),Z1341⟩,⟨Z2241,(R Z5737 u106 106),Z2241,Z2241⟩,⟨Z3106,Z6554,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4192 u20 20) u84 84) u86 86),Z7167,(R u15 Z634 15)⟩,⟨(R u30 Z1512 30),Z5184,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5991,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),Z6691,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R Z6847 u122 122),(R u65 Z31 65)⟩,⟨Z864,Z4580,(R Z7459 u118 118),Z864⟩,⟨(R u104 Z1850 104),(R (R Z5301 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2678,(R Z6164 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z232 65),Z3747,Z6968,(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4894,(R Z7743 u44 44),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u104 Z2081 104),Z5532,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u49 Z2921 49),Z6316,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4004,Z7095,(R u65 Z449 65)⟩,⟨Z1392,(R (R Z5062 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2318,Z5779,Z2318,Z2318⟩,⟨(R u63 Z3136 63),Z6580,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z689,(R (R Z4230 u20 20) u84 84),Z7199,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6023 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z6714,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3598,(R (R Z6877 u44 44) u122 122),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),Z4676,Z7594,(R Z964 u84 84)⟩,⟨Z1885,(R Z5330 u86 86),Z1885,Z1885⟩,⟨(R u49 Z2719 49),Z6196,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3794,(R Z6999 u118 118),(R u102 Z288 102)⟩,⟨Z1286,(R (R (R Z4929 u20 20) u76 76) u84 84),(R Z7765 u122 122),Z1286⟩,⟨Z2141,(R Z5569 u106 106),Z2141,Z2141⟩,⟨Z2988,Z6434,Z2988,Z2988⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4080 u76 76),Z7115,(R (R Z507 u76 76) u106 106)⟩,⟨Z1433,(R Z5084 u86 86),Z1433,Z1433⟩,⟨Z2348,(R Z5843 u106 106),Z2348,Z2348⟩,⟨Z3182,(R Z6611 u44 44),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z727 15),(R Z4298 u86 86),(R Z7252 u44 44),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6051,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,Z6739,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,Z6898,(R u65 Z118 65)⟩,⟨(R Z1072 u86 86),(R (R Z4735 u76 76) u86 86),(R Z7629 u122 122),(R Z1072 u86 86)⟩,⟨(R u102 Z1957 102),(R Z5370 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2814 63),(R Z6227 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3842,(R Z7035 u122 122),Z349⟩,⟨Z1303,(R (R Z4951 u76 76) u86 86),(R (R Z7796 u118 118) u122 122),Z1303⟩,⟨(R Z2212 u44 44),Z5670,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3056 127),(R Z6476 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4136,(R Z7144 u122 122),(R u79 Z557 79)⟩,⟨Z1493,Z5137,Z1493,Z1493⟩,⟨(R u102 Z2376 102),Z5872,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3234 63),Z6663,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4400,(R Z7288 u118 118),(R u79 Z749 79)⟩,⟨Z1765,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6090,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z6763 u122 122),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z6823,(R u65 Z19 65)⟩,⟨(R u79 Z788 79),Z4496,(R Z7422 u122 122),(R u79 Z788 79)⟩,⟨Z1821,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2635 113),Z6139,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3710,Z6936,(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R Z4789 u86 86),(R (R Z7681 u44 44) u122 122),(R u88 Z1162 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5416 u86 86),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6280,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z3883,(R Z7066 u118 118),Z406⟩,⟨Z1366,(R Z5019 u76 76),(R (R Z7845 u44 44) u122 122),Z1366⟩,⟨Z2285,Z5749,Z2285,Z2285⟩,⟨Z3116,Z6559,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4200 u20 20) u84 84),(R Z7171 u122 122),(R u79 Z648 79)⟩,⟨(R u30 Z1516 30),Z5189,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2454,Z5998,Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R Z6699 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,Z6852,(R u1 Z36 1)⟩,⟨Z889,Z4628,(R (R Z7482 u44 44) u122 122),Z889⟩,⟨(R u104 Z1855 104),(R (R Z5306 u20 20) u84 84),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2690,Z6170,Z2690,Z2690⟩⟩,⟨⟨Z244,Z3759,Z6973,Z244⟩,⟨Z1254,(R (R Z4905 u76 76) u86 86),(R Z7747 u122 122),Z1254⟩,⟨Z2089,Z5539,Z2089,Z2089⟩,⟨(R u113 Z2955 113),Z6336,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z471,Z4028,Z7101,Z471⟩,⟨Z1397,(R (R Z5067 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2327,Z5788,Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6587,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,(R (R Z4240 u20 20) u84 84),Z7217,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z6031,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),Z6722,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z6882 u122 122),(R u65 Z68 65)⟩,⟨Z969,Z4696,Z7602,Z969⟩,⟨(R Z1893 u38 38),(R Z5336 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),Z6203,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3810,(R Z7008 u122 122),(R u15 Z302 15)⟩,⟨Z1290,(R (R (R Z4934 u20 20) u76 76) u84 84),Z7773,Z1290⟩,⟨Z2145,Z5581,Z2145,Z2145⟩,⟨Z3018,(R Z6444 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4098 u76 76),Z7129,(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5103,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2354,(R Z5849 u106 106),Z2354,Z2354⟩,⟨Z3194,Z6616,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),Z4320,(R Z7260 u44 44),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5233 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6066,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,Z6744,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,Z6902,(R u65 Z129 65)⟩,⟨Z1082,Z4764,Z7646,Z1082⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5375 u86 86) u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2837 127),Z6234,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3849,Z7041,(R (R Z376 u24 24) u40 40)⟩,⟨(R u30 Z1307 30),(R Z4971 u76 76),Z7812,(R u30 Z1307 30)⟩,⟨Z2219,(R Z5692 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3063 127),(R Z6492 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z576,Z4152,Z7149,Z576⟩,⟨(R Z1497 u94 94),Z5147,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u102 Z2383 102),Z5955,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3241 63),(R Z6668 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4420,(R (R Z7292 u118 118) u122 122),(R u79 Z753 79)⟩,⟨Z1786,(R (R Z5257 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2571 113),(R Z6099 u122 122),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3417,Z6783,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z6827 u118 118),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4512,Z7445,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5291 u20 20) u84 84),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2652,(R Z6151 u44 44),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z206 1),Z3721,Z6942,(R u1 Z206 1)⟩,⟨Z1174,Z4855,Z7733,Z1174⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5510,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u104 Z2902 104),(R Z6290 u122 122),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z423 1),Z3954,Z7072,(R u1 Z423 1)⟩,⟨Z1375,(R Z5047 u76 76),(R Z7849 u118 118),Z1375⟩,⟨(R (R Z2292 u76 76) u106 106),Z5763,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3120 u122 122),(R Z6563 u118 118),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4208 u20 20) u84 84),Z7180,(R u79 Z659 79)⟩,⟨(R u30 Z1520 30),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2477 u44 44),(R Z6011 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3267 63),(R Z6704 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3560,(R Z6862 u122 122),(R u1 Z40 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4644,(R (R Z7488 u118 118) u122 122),(R (R Z913 u84 84) u86 86)⟩,⟨Z1859,(R (R Z5310 u20 20) u84 84),Z1859,Z1859⟩,⟨(R Z2697 u84 84),Z6175,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z261,Z3763,(R Z6980 u118 118),Z261⟩,⟨Z1262,(R Z4920 u76 76),(R Z7757 u118 118),Z1262⟩,⟨Z2104,Z5547,Z2104,Z2104⟩,⟨Z2966,(R Z6348 u122 122),Z2966,Z2966⟩⟩,⟨⟨Z480,Z4044,(R Z7105 u118 118),Z480⟩,⟨Z1404,(R (R Z5071 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2339,(R Z5822 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R Z6594 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z712,(R (R Z4244 u20 20) u84 84),Z7224,Z712⟩,⟨(R Z1631 u24 24),(R (R Z5218 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2522 49),Z6036,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3299 127),(R Z6729 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z6886,Z88⟩,⟨Z1048,Z4712,(R Z7618 u44 44),Z1048⟩,⟨(R u102 Z1901 102),(R Z5350 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2768,(R Z6215 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z320 15),Z3817,(R Z7027 u44 44),(R u15 Z320 15)⟩,⟨(R u30 Z1295 30),(R (R Z4939 u76 76) u86 86),Z7784,(R u30 Z1295 30)⟩,⟨Z2155,Z5604,Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R Z6448 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4112 u76 76),Z7134,(R u15 Z519 15)⟩,⟨(R u30 Z1452 30),Z5111,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2361,Z5856,Z2361,Z2361⟩,⟨Z3198,(R Z6623 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z741 15),Z4352,(R Z7278 u44 44),(R u15 Z741 15)⟩,⟨(R Z1734 u38 38),(R (R Z5237 u20 20) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2541,Z6071,Z2541,Z2541⟩,⟨Z3359,Z6749,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z146,Z3663,Z6911,Z146⟩,⟨Z1086,(R (R Z4771 u20 20) u84 84),(R Z7651 u122 122),Z1086⟩,⟨Z1989,(R Z5381 u86 86),Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6248,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3861,(R Z7048 u44 44),(R u88 Z382 88)⟩,⟨Z1322,(R Z4975 u76 76),(R (R Z7817 u118 118) u122 122),Z1322⟩,⟨Z2229,Z5707,Z2229,Z2229⟩,⟨Z3082,Z6538,Z3082,Z3082⟩⟩,⟨⟨(R Z589 u44 44),Z4172,Z7159,(R Z589 u44 44)⟩,⟨(R u30 Z1504 30),Z5156,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2390,Z5962,Z2390,Z2390⟩,⟨(R u127 Z3249 127),(R Z6675 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4440,(R Z7341 u118 118),(R u15 Z759 15)⟩,⟨Z1791,(R (R Z5264 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u49 Z2595 49),Z6106,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,(R Z6791 u118 118),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3460,Z6814,(R u1 Z6 1)⟩,⟨(R u15 Z764 15),Z4460,(R Z7387 u122 122),(R u15 Z764 15)⟩,⟨Z1811,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1811,Z1811⟩,⟨(R u113 Z2621 113),Z6121,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3680,(R Z6916 u122 122),(R Z167 u20 20)⟩,⟨Z1129,(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z7666 u122 122),Z1129⟩,⟨(R u104 Z2009 104),(R (R Z5401 u86 86) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2859,Z6262,Z2859,Z2859⟩⟩,⟨⟨(R u104 Z392 104),Z3868,Z7053,(R u104 Z392 104)⟩,⟨(R Z1338 u122 122),(R Z5002 u76 76),Z7837,(R Z1338 u122 122)⟩,⟨Z2237,Z5730,Z2237,Z2237⟩,⟨(R Z3096 u44 44),Z6548,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4189 u20 20) u84 84) u86 86),(R Z7164 u44 44),(R u15 Z622 15)⟩,⟨(R u30 Z1509 30),(R Z5176 u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5978,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z6687 u44 44) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,Z6844,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4568,(R Z7451 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1847,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1847,Z1847⟩,⟨(R Z2669 u20 20),Z6160,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3742,Z6963,(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4885 u106 106),(R Z7739 u118 118),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u104 Z2073 104),(R Z5525 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2914 49),Z6310,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3984 u20 20) u84 84),Z7079,(R u65 Z441 65)⟩,⟨Z1388,(R (R Z5059 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2303,(R Z5772 u106 106),Z2303,Z2303⟩,⟨(R u63 Z3125 63),Z6571,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z4222 u20 20) u84 84),Z7196,(R u30 Z683 30)⟩,⟨(R u30 Z1526 30),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u104 Z2498 104),Z6018,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3272 63),(R (R Z6711 u118 118) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,(R Z6874 u44 44),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R Z4664 u106 106),Z7591,(R Z941 u20 20)⟩,⟨Z1864,(R Z5327 u86 86),Z1864,Z1864⟩,⟨(R u49 Z2707 49),Z6188,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3773,(R Z6996 u44 44),(R Z272 u38 38)⟩,⟨Z1282,(R (R (R Z4925 u20 20) u76 76) u84 84),(R (R Z7762 u44 44) u122 122),Z1282⟩,⟨(R Z2133 u106 106),(R Z5566 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2984,Z6418,Z2984,Z2984⟩⟩,⟨⟨Z491,(R Z4064 u76 76),Z7112,Z491⟩,⟨Z1421,(R Z5078 u86 86),Z1421,Z1421⟩,⟨Z2344,(R Z5838 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6607,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4252 u20 20) u84 84),(R Z7237 u122 122),(R Z721 u94 94)⟩,⟨Z1659,(R (R Z5224 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2528 113),Z6043,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,Z6735,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,Z6895,(R u65 Z115 65)⟩,⟨Z1069,Z4732,(R (R Z7626 u44 44) u122 122),Z1069⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5363 u86 86),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2779 u38 38),Z6223,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,(R Z7032 u118 118),(R u79 Z341 79)⟩,⟨(R u30 Z1300 30),(R (R Z4948 u76 76) u86 86),(R Z7793 u122 122),(R u30 Z1300 30)⟩,⟨Z2189,Z5653,Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z6472,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4124 u20 20) u84 84),Z7141,(R u79 Z551 79)⟩,⟨Z1490,Z5130,Z1490,Z1490⟩,⟨(R Z2372 u38 38),Z5868,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),(R Z6656 u44 44),(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z746 79),Z4382,(R (R Z7285 u44 44) u118 118),(R u79 Z746 79)⟩,⟨(R u102 Z1751 102),(R (R Z5246 u20 20) u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2546 49),Z6086,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R Z6759 u44 44),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,Z6819,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4484,Z7413,(R u15 Z768 15)⟩,⟨Z1815,(R (R Z5274 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u113 Z2632 113),Z6134,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3697,(R Z6930 u118 118),(R Z190 u84 84)⟩,⟨(R u88 Z1158 88),(R (R Z4783 u20 20) u84 84),(R Z7678 u44 44),(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5411 u86 86),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6276 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z397 104),Z3880,Z7060,(R u104 Z397 104)⟩,⟨Z1343,(R Z5009 u76 76),(R (R Z7842 u118 118) u122 122),Z1343⟩,⟨Z2273,Z5743,Z2273,Z2273⟩,⟨Z3107,Z6555,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4194 u20 20) u84 84),(R Z7168 u118 118),(R u79 Z645 79)⟩,⟨(R u30 Z1513 30),Z5185,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5992,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6694 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,Z6848,(R u65 Z32 65)⟩,⟨(R Z886 u20 20),Z4584,(R Z7479 u44 44),(R Z886 u20 20)⟩,⟨(R u104 Z1851 104),(R (R Z5302 u20 20) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2681,(R Z6165 u122 122),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3749,(R Z6969 u118 118),(R u65 Z237 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4897,Z7744,(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2083,Z5534,Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6318,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4012,Z7097,(R u65 Z450 65)⟩,⟨Z1393,(R (R Z5063 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2319,Z5784,Z2319,Z2319⟩,⟨(R u63 Z3137 63),(R Z6583 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4232 u20 20) u84 84),(R Z7200 u118 118),(R u30 Z690 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5204 u20 20) u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6024 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),Z6716,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3602,Z6878,(R u65 Z65 65)⟩,⟨(R Z965 u84 84),Z4680,(R Z7595 u118 118),(R Z965 u84 84)⟩,⟨Z1886,(R Z5332 u86 86),Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z6198,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3795,(R Z7000 u122 122),(R u102 Z291 102)⟩,⟨Z1287,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R Z7766 u118 118),Z1287⟩,⟨Z2142,(R Z5571 u106 106),Z2142,Z2142⟩,⟨Z2989,Z6436,Z2989,Z2989⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4084 u76 76),(R Z7116 u118 118),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5085 u86 86),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2349,(R Z5846 u106 106),Z2349,Z2349⟩,⟨Z3185,(R Z6612 u44 44),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z728 15),(R Z4300 u86 86),Z7254,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5230 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6056,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z6740,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R Z6899 u118 118),(R u65 Z126 65)⟩,⟨(R Z1074 u86 86),(R Z4740 u76 76),(R Z7630 u118 118),(R Z1074 u86 86)⟩,⟨(R u102 Z1959 102),(R Z5371 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2815 63),(R Z6228 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3845,(R (R Z7036 u118 118) u122 122),Z353⟩,⟨Z1304,(R Z4956 u76 76),(R Z7808 u44 44),Z1304⟩,⟨(R Z2214 u44 44),Z5671,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3057 127),Z6480,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4140,Z7146,(R Z562 u76 76)⟩,⟨(R Z1494 u94 94),Z5138,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2377,Z5882,Z2377,Z2377⟩,⟨(R u63 Z3236 63),Z6664,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4404,(R Z7289 u122 122),(R u79 Z750 79)⟩,⟨Z1770,(R (R Z5254 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2550 49),Z6091,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,Z6767,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z6824 u44 44),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),Z4500,(R Z7429 u44 44),(R u79 Z792 79)⟩,⟨Z1822,(R (R Z5288 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2636 113),Z6140,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z194,Z3716,Z6937,Z194⟩,⟨(R u88 Z1165 88),(R (R Z4792 u86 86) u106 106),(R Z7683 u118 118),(R u88 Z1165 88)⟩,⟨(R u104 Z2064 104),(R Z5417 u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2891 104),Z6282,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R Z7067 u122 122),(R u1 Z411 1)⟩,⟨Z1369,(R Z5034 u76 76),(R (R Z7846 u44 44) u118 118),Z1369⟩,⟨(R Z2289 u106 106),Z5750,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3117,Z6560,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4202 u20 20) u84 84),(R (R Z7172 u118 118) u122 122),(R u79 Z656 79)⟩,⟨(R u30 Z1517 30),Z5191,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2470,Z5999,Z2470,Z2470⟩,⟨(R u127 Z3263 127),(R Z6700 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,(R Z6854 u118 118),(R u1 Z37 1)⟩,⟨Z910,Z4632,(R Z7484 u118 118),Z910⟩,⟨(R u104 Z1856 104),(R (R Z5307 u20 20) u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2694,Z6171,Z2694,Z2694⟩⟩,⟨⟨Z247,Z3760,(R Z6977 u44 44),Z247⟩,⟨Z1257,(R Z4910 u76 76),(R Z7754 u44 44),Z1257⟩,⟨Z2090,Z5541,Z2090,Z2090⟩,⟨(R u113 Z2956 113),Z6338,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z472,Z4032,(R Z7102 u44 44),Z472⟩,⟨Z1398,(R (R Z5068 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2328,(R Z5818 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3151 127),Z6588,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z704,(R (R Z4241 u20 20) u84 84),Z7218,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5208 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),Z6032,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3296 127),(R Z6726 u44 44),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R (R Z6883 u118 118) u122 122),(R u65 Z69 65)⟩,⟨Z1023,Z4700,(R Z7603 u118 118),Z1023⟩,⟨(R Z1894 u38 38),(R Z5339 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),Z6204,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3813,(R Z7015 u122 122),(R u15 Z305 15)⟩,⟨Z1292,(R (R (R Z4935 u20 20) u76 76) u84 84),(R Z7775 u122 122),Z1292⟩,⟨Z2146,Z5583,Z2146,Z2146⟩,⟨(R u63 Z3019 63),(R Z6445 u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z512,(R Z4100 u76 76),Z7131,Z512⟩,⟨(R (R Z1445 u76 76) u84 84),Z5104,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2355,(R Z5850 u106 106),Z2355,Z2355⟩,⟨(R u30 Z3195 30),Z6618,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z735 15),Z4340,Z7262,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5234 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6067,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,Z6745,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,Z6905,(R u65 Z130 65)⟩,⟨Z1083,Z4767,(R Z7647 u44 44),Z1083⟩,⟨(R u102 Z1968 102),(R Z5378 u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2840 127),Z6242,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3854,Z7043,(R (R Z377 u24 24) u40 40)⟩,⟨Z1308,(R (R Z4972 u76 76) u106 106),(R Z7813 u118 118),Z1308⟩,⟨Z2223,Z5698,Z2223,Z2223⟩,⟨Z3071,Z6534,Z3071,Z3071⟩⟩,⟨⟨Z579,Z4160,(R Z7150 u118 118),Z579⟩,⟨(R u30 Z1501 30),Z5152,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2384,Z5956,Z2384,Z2384⟩,⟨(R u63 Z3244 63),(R Z6671 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4424,(R Z7305 u118 118),(R u79 Z755 79)⟩,⟨Z1787,(R (R Z5258 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u113 Z2577 113),(R Z6100 u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3418,Z6784,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z6828 u122 122),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4514,Z7447,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z5292 u20 20) u84 84) u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2655,(R Z6152 u44 44),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z211 1),Z3722,Z6943,(R u1 Z211 1)⟩,⟨Z1181,(R Z4861 u106 106),Z7735,Z1181⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5517,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u88 Z2903 88),(R Z6291 u122 122),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3966,Z7073,(R u1 Z426 1)⟩,⟨Z1376,(R Z5050 u76 76),(R Z7850 u122 122),Z1376⟩,⟨(R Z2293 u76 76),Z5764,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3121 u122 122),(R Z6564 u118 118),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4210 u20 20) u84 84),(R Z7183 u44 44),(R u79 Z660 79)⟩,⟨(R u30 Z1521 30),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2478 u40 40),(R Z6012 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3268 63),(R Z6705 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3561,(R Z6869 u44 44),(R u1 Z41 1)⟩,⟨(R Z914 u84 84),Z4648,(R Z7573 u44 44),(R Z914 u84 84)⟩,⟨Z1860,(R (R Z5311 u20 20) u84 84),Z1860,Z1860⟩,⟨(R Z2698 u84 84),Z6176,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z268,Z3764,(R Z6981 u122 122),Z268⟩,⟨Z1264,(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R Z7758 u122 122),Z1264⟩,⟨Z2107,Z5548,Z2107,Z2107⟩,⟨Z2972,Z6410,Z2972,Z2972⟩⟩,⟨⟨Z482,Z4048,(R Z7106 u122 122),Z482⟩,⟨Z1406,(R (R Z5072 u20 20) u84 84),Z1406,Z1406⟩,⟨Z2340,Z5824,Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R Z6595 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z715,(R (R Z4246 u20 20) u84 84),(R Z7226 u122 122),Z715⟩,⟨(R u88 Z1649 88),(R (R Z5219 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2524 49),Z6038,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3300 127),(R Z6730 u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z6888,(R u1 Z91 1)⟩,⟨Z1049,Z4716,(R Z7621 u118 118),Z1049⟩,⟨(R u102 Z1905 102),(R Z5351 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2774 u38 38),(R Z6216 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,(R Z7028 u44 44),(R u79 Z328 79)⟩,⟨Z1296,(R (R Z4941 u76 76) u86 86),(R Z7788 u44 44),Z1296⟩,⟨Z2156,Z5605,Z2156,Z2156⟩,⟨(R u63 Z3030 63),Z6455,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4116 u76 76),(R Z7135 u118 118),(R u15 Z524 15)⟩,⟨(R u30 Z1453 30),Z5114,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2364,Z5859,Z2364,Z2364⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6624 u118 118),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z742 79),Z4356,Z7279,(R u79 Z742 79)⟩,⟨(R Z1735 u38 38),(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2542 49),Z6078,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,Z6751,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z152,Z3665,(R Z6912 u44 44),Z152⟩,⟨(R u30 Z1093 30),(R (R Z4772 u20 20) u84 84),Z7654,(R u30 Z1093 30)⟩,⟨Z1990,(R (R Z5390 u86 86) u106 106),Z1990,Z1990⟩,⟨(R u127 Z2849 127),Z6254,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3862,Z7049,(R u88 Z385 88)⟩,⟨Z1328,(R Z4976 u76 76),(R Z7833 u44 44),Z1328⟩,⟨Z2230,Z5709,Z2230,Z2230⟩,⟨Z3086,Z6539,Z3086,Z3086⟩⟩,⟨⟨(R Z590 u44 44),Z4176,Z7160,(R Z590 u44 44)⟩,⟨(R u30 Z1505 30),Z5166,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u102 Z2394 102),Z5963,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3250 127),(R Z6676 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4444 u106 106),Z7356,(R u15 Z760 15)⟩,⟨Z1796,(R (R Z5265 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u49 Z2596 49),Z6108,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3436,Z6806,Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37749 ok37749)
