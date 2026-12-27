import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s34518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 936839987327270950) (lf 57349)) (node (lf 12550791339) (lf 16107044916) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300559) (lf 122608163454988) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 6567779555349635563528) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 837759150552727568) (lf 936859778536783920) (lf 1138699)) (node (lf 33538661834789) (lf 8265006128515753967656) (lf 33538661834789) (lf 33538661834789)) (node (lf 5704818709) (lf 1004411579561197604) (lf 5704818709) (lf 5704818709)) (node (lf 16712130743) (lf 90163174998028) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558232961156) (lf 1116998271643877440) (lf 9003074058645175894072) (lf 116558232961156)) (node (lf 67624059232307) (lf 1080980466318344244) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218715) (lf 1004417078058942514) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 1062964968028782604) (lf 1007727) (lf 1007727))) (node (node (lf 319523) (lf 1008885487811067920) (lf 319523) (lf 319523)) (node (lf 14295801989) (lf 8855446079352376918102) (lf 14295801989) (lf 14295801989)) (node (lf 16443547845) (lf 936859779543466058) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 8117504222524730900500) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3318163) (lf 9002893904764476096550) (lf 1335443)) (node (lf 129754989936804) (lf 116561118134336) (lf 129754989936804) (lf 129754989936804)) (node (lf 53331750412305) (lf 129755190755340) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248952529) (lf 801715503818473480) (lf 17248952529) (lf 17248952529))) (node (node (lf 9731956875) (lf 12215148598) (lf 8707691962986127622194) (lf 9731956875)) (node (lf 93091568025198314593337380) (lf 9298167911833444024360) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 882810541465698342) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249018041) (lf 101158828245004) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698111123) (lf 1008926176385433690) (lf 7748542345840383574084) (lf 14698111123)) (node (lf 1548349) (lf 8265069192104676802624) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 945860937456959544) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 7231871355800711905300) (lf 2023615) (lf 2023615))) (node (node (lf 1368103) (lf 8265069165716397735952) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 122604673400840) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711999657) (lf 1062963868517261392) (lf 16711999657) (lf 16711999657)) (node (lf 3309867) (lf 882795691481890852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 9002839863767970807850) (lf 13221568645)) (node (lf 26941189333009) (lf 131955623329876) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728595) (lf 1004406080929234964) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 8707691939896383438856) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072136) (lf 16913031292) (lf 9002920932959310135346) (lf 82209907429036952849072136)) (node (lf 100617327796375) (lf 7896071250339426730030) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967253) (lf 882810541734133802) (lf 8120967253) (lf 8120967253)) (node (lf 68727732019293) (lf 1098976173398310924) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270363) (lf 116557896908816) (lf 8117504250012521594950) (lf 270363)) (node (lf 1564735) (lf 7896161339924160348238) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 1004418178241675324) (lf 827427) (lf 827427)) (node (lf 17249050849) (lf 6936777493816350752788) (lf 17249050849) (lf 17249050849))) (node (node (lf 6715398561535624495238) (lf 9298239956233342550032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410416439435) (lf 1004410478170505224) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846266603) (lf 1099008066416705644) (lf 16846266603) (lf 16846266603)) (node (lf 3408183) (lf 7231952429390097743908) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 1062950674377408560) (lf 13356032135)) (node (lf 63225878470707) (lf 138555109113976) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929188018558074372242) (lf 1098959680724262932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 8117504215927661133832) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161191059) (lf 927841589735833654) (lf 8707746009480191049784) (lf 14161191059)) (node (lf 66524279119913) (lf 864793387331960884) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191345281055680184474) (lf 114355585286192) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 990899676335603724) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564823) (lf 9150341744470226436112) (lf 1564823) (lf 1564823)) (node (lf 141300197728441) (lf 9150593980134220103758) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 1004423676336767044) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 7453331363877431509012) (lf 3178761) (lf 3178761))) (node (node (lf 101716168335525) (lf 100067235512366) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241787973) (lf 90166329114636) (lf 6241787973) (lf 6241787973)) (node (lf 16980517101) (lf 6272559592575707807752) (lf 16980517101) (lf 16980517101)) (node (lf 3547567) (lf 7674755351953225105444) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3162451) (lf 7231925408891845099558) (lf 155659)) (node (lf 15772115115) (lf 116560447045686) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717199) (lf 108858027065356) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323242064) (lf 7453223270889304653832) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476787339) (lf 963859940119330832) (lf 945870276460675120) (lf 11476787339)) (node (lf 64324987412517) (lf 7822347321140702724136) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 1004418176631062564) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 909817289648668684) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 981897979403911246) (lf 8707746011679214305340) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 1080981565829988404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 1062972119552196658) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 6125057704176870785044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1368227) (lf 8855256889685120040976) (lf 1368227) (lf 1368227)) (node (lf 56630687948871) (lf 9298276023513268551766) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 1004423676739420234) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 8707854076080038838292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3473761) (lf 7748569350945473429542) (lf 872488965)) (node (lf 91277957943850287122169870) (lf 131954281152576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965201) (lf 134148203995148) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 936823494652854280) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 13087801408) (lf 8117414167024857743410) (lf 11745222795)) (node (lf 65424767508531) (lf 837765192095268910) (lf 65424767508531) (lf 65424767508531)) (node (lf 1761367) (lf 1004418176765280294) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 111055640854540) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684845205) (lf 1117015863829921888) (lf 7748569367438147846212) (lf 12684845205)) (node (lf 68723839311925) (lf 8855392024062220468288) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321745) (lf 1062972119954849848) (lf 6510321745) (lf 6510321745)) (node (lf 2105473) (lf 9002776801278559600660) (lf 2105473) (lf 2105473))) (node (node (lf 88858040197222780681601030) (lf 8855391997673941401616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027382921) (lf 1004384089891045384) (lf 14027382921) (lf 14027382921)) (node (lf 2040037) (lf 990907379560972370) (lf 2040037) (lf 2040037)) (node (lf 3506479) (lf 945846087204601892) (lf 3506479) (lf 3506479)))) (node (node (node (lf 882795696851320965) (lf 3309941) (lf 846774590507466800) (lf 882795696851320965)) (node (lf 62125695688721) (lf 123159664394326) (lf 62125695688721) (lf 62125695688721)) (node (lf 102158438002440724053245970) (lf 891817739512496148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329300565) (lf 7453367386077380771848) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114359947894926) (lf 1008898686447255592) (lf 9002956961756329164850) (lf 114359947894926)) (node (lf 9076653869361651925142) (lf 9298023799943902789678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 189124053827668) (lf 105015306240048) (lf 189124053827668) (lf 189124053827668)) (node (lf 68726792364093) (lf 909828284765110284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778255) (lf 131951059927056) (lf 8707800062571324244042) (lf 778255)) (node (lf 516143) (lf 9150539936938691559502) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 891820484734795844) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 8707664924895688933396) (lf 17249018049) (lf 17249018049))) (node (node (lf 8486322024707295297670) (lf 100066832859176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 1004418174752014344) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 801715503818178568) (lf 16040943787) (lf 16040943787)) (node (lf 3277113) (lf 7231970443788607258660) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 936852081955274800) (lf 1188959098322862084)) (node (lf 133603213631667) (lf 7822203205952626606120) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241820755) (lf 105014366699556) (lf 6241820755) (lf 6241820755)) (node (lf 1135043461982863588) (lf 8707854069482969071624) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 1116999922186387510) (lf 9002902921859335503928) (lf 14161240211)) (node (lf 11511308769138242388008) (lf 954868679756480564) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1810525) (lf 129755190755376) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 936857579513495564) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627507527822) (lf 7084333429808762830864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231151776) (lf 8043744303011894837332) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315693637) (lf 1098986074036666436) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 9002857866071852417044) (lf 3293449) (lf 3293449))) (node (node (lf 12416524455) (lf 123156980039726) (lf 12416524455) (lf 12416524455)) (node (lf 6241787917) (lf 105014769303564) (lf 6241787917) (lf 6241787917)) (node (lf 7584211023) (lf 6936642379230459625480) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 8707800041680603316260) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 7231952430489609371686) (lf 1204357)) (node (lf 12684976293) (lf 136351656640566) (lf 12684976293) (lf 12684976293)) (node (lf 8781650092566125297806) (lf 114362027737100) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323012656) (lf 9002749773083725561864) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 13624500363) (lf 1116982327450206224) (lf 1062964968028782640) (lf 13624500363)) (node (lf 64325524332597) (lf 8043735271623384268840) (lf 64325524332597) (lf 64325524332597)) (node (lf 134704470319301) (lf 1098968476817285156) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121131065) (lf 1098968476816801804) (lf 8121131065) (lf 8121131065))) (node (node (lf 963870385950048390) (lf 1135020366734786638) (lf 8707800054874742849596) (lf 963870385950048390)) (node (lf 138001394393267) (lf 1135039055815114804) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353237) (lf 882806688410271800) (lf 16980353237) (lf 16980353237)) (node (lf 2105567) (lf 6936714443421567451156) (lf 2105567) (lf 2105567))) (node (node (lf 10773132748219717271556) (lf 7896071233846752313360) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12027736550504384708614) (lf 9150666047623862812768) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892519) (lf 1098989372571549770) (lf 1892519) (lf 1892519)) (node (lf 3326245) (lf 6789149506826970382372) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 9003074048749571244070) (lf 1409392645)) (node (lf 131403384971407) (lf 117661569302606) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448465) (lf 860278798225293332) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 7231925392399170682888) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 14362894422) (lf 7674728338052042227762) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 1080959575597154350) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951430) (lf 1099000915765919782) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599003) (lf 129749620228108) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832607393) (lf 1135039058432458864) (lf 8117513256112264724548) (lf 14832607393)) (node (lf 139101174472891) (lf 8855401031261475225664) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564942032) (lf 882810542942093372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658067521) (lf 882786895388868628) (lf 8658067521) (lf 8658067521))) (node (node (lf 100617059377319) (lf 8855401004873196158992) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613961) (lf 122604673695752) (lf 1613961) (lf 1613961)) (node (lf 16712081577) (lf 1099000918718709842) (lf 16712081577) (lf 16712081577)) (node (lf 3162419) (lf 6789203550022498926628) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3408249) (lf 1098976173398310960) (lf 4765048839)) (node (lf 62126769446929) (lf 123159932829786) (lf 62126769446929) (lf 62126769446929)) (node (lf 118211795902611) (lf 1004417076045676564) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676557187077582258228) (lf 8707745983091911983112) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3422724115) (lf 105564055535668) (lf 7674692312553558081592) (lf 3422724115)) (node (lf 35737953558581) (lf 8265123225404600696878) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961242) (lf 122608163455024) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 1062950674377408524) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319055) (lf 756683905725431824) (lf 9003074068540780544074) (lf 1319055)) (node (lf 1564847) (lf 8855401038958056620110) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1004413780731969604) (lf 1876131) (lf 1876131)) (node (lf 9482761497348356702400) (lf 7453313349478921994260) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 22542605918217) (lf 116559507521576) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315529803) (lf 1062972116733624328) (lf 7315529803) (lf 7315529803)) (node (lf 9224444023324234301610) (lf 909801896485683208) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277117) (lf 7453367401470543560740) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1188972292932182020) (lf 3506559) (lf 909834881834975280) (lf 1188972292932182020)) (node (lf 1089973376620322978) (lf 819747494782468136) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995625029) (lf 860288694903832612) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982748884) (lf 801722100888010764) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1243022085866012676) (lf 1008908582051905594) (lf 9002920936257845018680) (lf 1243022085866012676)) (node (lf 136902151184553) (lf 963883575726948404) (lf 136902151184553) (lf 136902151184553)) (node (lf 6241869909) (lf 1004403883919212594) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131196) (lf 945866977925742604) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6510092321) (lf 8855220860888101011472) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 8265123246295321624660) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 945864779774967878) (lf 6778560549) (lf 6778560549)) (node (lf 3260685) (lf 8117450179329202356244) (lf 3260685) (lf 3260685))) (node (node (lf 11342749833) (lf 12214255668) (lf 11342749833) (lf 11342749833)) (node (lf 7315431437) (lf 14965669900) (lf 7315431437) (lf 7315431437)) (node (lf 16175194347) (lf 7674512142180183867400) (lf 16175194347) (lf 16175194347)) (node (lf 3211591) (lf 8707854084876131860516) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3293529) (lf 9002839861568947552294) (lf 1204359)) (node (lf 12617859236) (lf 131953878499386) (lf 12617859236) (lf 12617859236)) (node (lf 6510223439) (lf 115455096930316) (lf 6510223439) (lf 6510223439)) (node (lf 16175194321) (lf 7674593206973476683784) (lf 16175194321) (lf 16175194321))) (node (node (lf 1171471) (lf 11678277678) (lf 1099008059235991600) (lf 1171471)) (node (lf 33538661720085) (lf 9298122875837170237480) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330671253) (lf 860285396503117862) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130745) (lf 936839987327189004) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269899) (lf 1008923975214694486) (lf 7453376426261984362564) (lf 1269899)) (node (lf 9224227824150620029098) (lf 8265069188806141919290) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 909832140437930040) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 8707601874500905631764) (lf 2056415) (lf 2056415))) (node (node (lf 10773348927598900822020) (lf 9150449830861283524624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893165191) (lf 105014367084580) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1004418179583852624) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 6789167521225479897124) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 6789203553321033809962) (lf 4630683653)) (node (lf 1071961176664260750) (lf 136353267253326) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206673) (lf 860285395295158292) (lf 15101206673) (lf 15101206673)) (node (lf 16846315731) (lf 6936804508817045258248) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 16107462768) (lf 9002893911361545863218) (lf 44531361882121)) (node (lf 101717107957927) (lf 8855256906177794457646) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1004400584847409194) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 891810587452260364) (lf 16846250203) (lf 16846250203))) (node (node (lf 990895282853200020) (lf 100065222246416) (lf 9003002007648207601732) (lf 990895282853200020)) (node (lf 1581245) (lf 9298167925027583557696) (lf 1581245) (lf 1581245)) (node (lf 1153045214564843680) (lf 909830485197799484) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8657969217) (lf 945837291111579668) (lf 8657969217) (lf 8657969217))) (node (node (lf 127005875314855) (lf 8855446040869469945872) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107553867) (lf 1004403881100640264) (lf 6107553867) (lf 6107553867)) (node (lf 1925227) (lf 1098999268176199772) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 8117369123332002562084) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 909828284765110320) (lf 13355786375)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 1062954525352886292) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 7674755336560062316552) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570453523) (lf 131954482479156) (lf 7453367412465659838520) (lf 5570453523)) (node (lf 66524816023607) (lf 9150666020136072118318) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 108858027065392) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067180221) (lf 891820483057057804) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269903) (lf 7822176171160722800656) (lf 9003074071839315427408) (lf 1269903)) (node (lf 96718788228421268288241712) (lf 8855419053356566134862) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 945863686705791044) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 8707691946493453205524) (lf 3260675) (lf 3260675))) (node (node (lf 31339370061861) (lf 131952670539816) (lf 31339370061861) (lf 31339370061861)) (node (lf 5033730061) (lf 105013292728332) (lf 5033730061) (lf 5033730061)) (node (lf 139104396091627) (lf 1062924286097981448) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 8707745998485074772004) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9731907717) (lf 756694357259911184) (lf 1098986069003108400) (lf 9731907717)) (node (lf 33538930286643) (lf 1008898681950601256) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241820741) (lf 882810541331480612) (lf 6241820741) (lf 6241820741)) (node (lf 7986667575) (lf 909808493555515404) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645083369476) (lf 963875884313002048) (lf 9002947957855609290808) (lf 10182981059645083369476)) (node (lf 136351858475176) (lf 1135020364117164084) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057749) (lf 1004410480989077554) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872510601273245884) (lf 945870276460675084) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12953329809) (lf 837748699420852240) (lf 12953329809) (lf 12953329809)) (node (lf 1663171) (lf 9298239993616737894484) (lf 1663171) (lf 1663171)) (node (lf 1876133) (lf 1098987173548294214) (lf 1876133) (lf 1876133)) (node (lf 3178773) (lf 7674755343157132083220) (lf 3178773) (lf 3178773))) (node (node (lf 32438747488267) (lf 14227767348) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644900102929465358) (lf 105015708942348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 9002677715489687502856) (lf 16040943823) (lf 16040943823)) (node (lf 3342663) (lf 8707628905994274553894) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 1062940778772693030) (lf 155653)) (node (lf 11745452171) (lf 16643981364) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967695) (lf 107764957872140) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855513644349823500462) (lf 6789140484234552836104) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885787659) (lf 864780748316999696) (lf 990902974870536240) (lf 2885787659)) (node (lf 33538661834773) (lf 8855301938875533361192) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852433429) (lf 936838888822538276) (lf 7852433429) (lf 7852433429)) (node (lf 16577880279) (lf 801730896981164044) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 1135012670153392192) (lf 7674728343549600366652) (lf 1237015)) (node (lf 32439015923739) (lf 1135023662652096564) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 1004418177570586674) (lf 15101305051) (lf 15101305051)) (node (lf 1007711) (lf 1062970465587003404) (lf 1007711) (lf 1007711))) (node (node (lf 352291) (lf 1080943082922737680) (lf 352291) (lf 352291)) (node (lf 15369543813) (lf 9298167937122211463254) (lf 15369543813) (lf 15369543813)) (node (lf 16443547813) (lf 1004417079669555274) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 8707800032884510294036) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3375457) (lf 7674737338654227218470) (lf 1597587)) (node (lf 15839232164) (lf 117660629778496) (lf 15839232164) (lf 15839232164)) (node (lf 62127843434513) (lf 129749620613132) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837136) (lf 828737101985349640) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9731956871) (lf 13087719478) (lf 9002839868166017318962) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 9150666016837537234984) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 882796792805621798) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284664) (lf 103358119936012) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627467) (lf 1080983768276009050) (lf 8117477227315245695044) (lf 12550627467)) (node (lf 35738222026805) (lf 8855365002464456196160) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 1004418177973239864) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 8707610881700160389140) (lf 1958111) (lf 1958111))) (node (node (lf 30239724216359) (lf 8855364976076177129488) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027382981) (lf 666607515869544456) (lf 14027382981) (lf 14027382981)) (node (lf 1892521) (lf 1062972121565462608) (lf 1892521) (lf 1892521)) (node (lf 3326251) (lf 891802890870849572) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3539313) (lf 7674728333653995716650) (lf 11074183301)) (node (lf 62125695688745) (lf 136353669906516) (lf 62125695688745) (lf 62125695688745)) (node (lf 50033618231379) (lf 882810540257738772) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 9002839845076273135624) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87970662170760) (lf 783718705078321192) (lf 7748569357542543196210) (lf 87970662170760)) (node (lf 135801968418983) (lf 8265006131814288850990) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248956272724) (lf 882798991828877354) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 68727329366109) (lf 846777889042399244) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 117657408552976) (lf 9002947965552190685254) (lf 270351)) (node (lf 532543) (lf 8043735292514105196622) (lf 532543) (lf 532543)) (node (lf 876647) (lf 1062972120223285308) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 7231925398996240449556) (lf 17249050817) (lf 17249050817))) (node (node (lf 8486322024707362447522) (lf 9298275985030361579536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173398212802) (lf 1004411577682149384) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726091) (lf 666607512983797768) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 7674674287159932289060) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 1098979471933243440) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 783718697629237288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206032956583854226) (lf 1099000914557960212) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641205973) (lf 8707800026287440527368) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013723795) (lf 1008906383028650038) (lf 9002893914660080746552) (lf 12013723795)) (node (lf 66524816023593) (lf 954865381221548084) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675162) (lf 122609640030256) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 1062957271447273484) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1826967) (lf 9297915697060171284496) (lf 1826967) (lf 1826967)) (node (lf 869299194305118368) (lf 9298167932724164952142) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990819) (lf 1062957277017636932) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 7674692292762348781588) (lf 3211529) (lf 3211529))) (node (node (lf 92919941079177) (lf 105564793733166) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315529797) (lf 122606552645644) (lf 7315529797) (lf 7315529797)) (node (lf 16980484325) (lf 666607514862911496) (lf 16980484325) (lf 16980484325)) (node (lf 3178821) (lf 8707773020082839044132) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 7674647266661679644710) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 117659958689846) (lf 15771984011) (lf 15771984011)) (node (lf 131405532684431) (lf 111063492804620) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242032) (lf 7674584199774221926408) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 13624270987) (lf 981874338628845584) (lf 990906273405468720) (lf 13624270987)) (node (lf 64324987412501) (lf 8265069178910537269288) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330785989) (lf 990896932388569124) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577650871) (lf 936838887815544844) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 1008919577168183374) (lf 9002893916859104002108) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 1008926169741606964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218709) (lf 1099000916571226162) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105595) (lf 738671705970737172) (lf 2105595) (lf 2105595))) (node (node (lf 1400995) (lf 7084387473004291375120) (lf 1400995) (lf 1400995)) (node (lf 12027736550504854511682) (lf 8855446081551400173658) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1958119) (lf 1062960575552520266) (lf 1958119) (lf 1958119)) (node (lf 3227941) (lf 9003001981259928535060) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 8117504232420335550502) (lf 1409359877)) (node (lf 91277957943850287122137102) (lf 136352327729216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192721) (lf 134155384815628) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 990866690986606600) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 13826023502) (lf 9002857882564526833714) (lf 13892706443)) (node (lf 30239992635415) (lf 864786790262145070) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151175) (lf 1062940778773078054) (lf 5839151175) (lf 5839151175)) (node (lf 8255135803) (lf 114354578391052) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832607387) (lf 1117015865977405536) (lf 8117504248913009967172) (lf 14832607387)) (node (lf 1423205656265465908) (lf 9150539929242110165056) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 106390194929471084095471648) (lf 1098983324787834936) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067577) (lf 801722100888240148) (lf 8658067577) (lf 8658067577))) (node (node (lf 88859811120685952419553314) (lf 9150539902853831098384) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630345) (lf 860277697908342792) (lf 1630345) (lf 1630345)) (node (lf 16711983273) (lf 1062964968028889170) (lf 16711983273) (lf 16711983273)) (node (lf 3178801) (lf 990882084149395492) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3342709) (lf 882803388063301680) (lf 1105927)) (node (lf 35737416572945) (lf 131955757547606) (lf 35737416572945) (lf 35737416572945)) (node (lf 102158438020455122562727954) (lf 1004411578487455764) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 7674728314962298044424) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936836693155233928) (lf 1080956280485314600) (lf 9003001997752602951730) (lf 936836693155233928)) (node (lf 9076653869361651826838) (lf 8855364992568851546158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 122607492284464) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 936849882931986444) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86441664369572614215221262) (lf 136349106503696) (lf 9002947967751213940810) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 9298113889528636407886) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1004411581708681284) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 9002812830075578630164) (lf 17248952545) (lf 17248952545))) (node (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 990896930509520904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 828737101985054728) (lf 16846250187) (lf 16846250187)) (node (lf 3326265) (lf 7674692301558441803812) (lf 3326265) (lf 3326265)))) (node (node (node (lf 9740061023700435124228) (lf 3408255) (lf 990895278289027120) (lf 9740061023700435124228)) (node (lf 133602945163411) (lf 8264925063722461151272) (lf 133602945163411) (lf 133602945163411)) (node (lf 5704933445) (lf 122606552743972) (lf 5704933445) (lf 5704933445)) (node (lf 1135043461982863572) (lf 9003074032256896827400) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161436819) (lf 1135014320695902262) (lf 7674755362948341383224) (lf 14161436819)) (node (lf 106115288719529) (lf 1008911876090232884) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555817045) (lf 134153237332016) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 1062958370958917644) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 7822203192758487072784) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119008) (lf 8265105231896812109908) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693605) (lf 1098986069003329604) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 7453367392674450538516) (lf 3326217) (lf 3326217))) (node (node (lf 11342766217) (lf 131953073193006) (lf 11342766217) (lf 11342766217)) (node (lf 7315529741) (lf 93464864047116) (lf 7315529741) (lf 7315529741)) (node (lf 7584210991) (lf 7231790284410349322248) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 9002947946860493013028) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 7453313359374526644262) (lf 1335429)) (node (lf 15906201765) (lf 138550679928886) (lf 15906201765) (lf 15906201765)) (node (lf 8781650092566125265038) (lf 114355585286156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132188794928) (lf 747672308155727880) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 909820593553129611) (lf 1134996725959720976) (lf 1098993765584617520) (lf 909820593553129611)) (node (lf 31339638464533) (lf 8265096200508301541416) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 1099000915631702052) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515448) (lf 91262686642188) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 981901280086278228) (lf 9002947960054632546364) (lf 1269787)) (node (lf 138001394393259) (lf 8855301946572114755638) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520916) (lf 1004410481391730744) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105535) (lf 7231862348601457147924) (lf 2105535) (lf 2105535))) (node (node (lf 10773348927599102173218) (lf 8043645186436697161744) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 98531217821735768159698950) (lf 9298240000213807661152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 1098989367538212938) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 7231871364596804927524) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 828755793683021866) (lf 2483134469)) (node (lf 131403384938639) (lf 119860592590926) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353743) (lf 1004393986301149204) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662515) (lf 7674647250169005228040) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 14631329882) (lf 7748515314347014651954) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 6863008546213539004462) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 93464864096298) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 134148203610124) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832607381) (lf 92368640737296) (lf 8707809066472044118084) (lf 14832607381)) (node (lf 1548475) (lf 8855419045659984740416) (lf 1548475) (lf 1548475)) (node (lf 1013431976714698912) (lf 882808887433527356) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658034801) (lf 891794094777827348) (lf 8658034801) (lf 8658034801))) (node (node (lf 96218610196615) (lf 9150548910053085855760) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712265) (lf 860285394489851912) (lf 1712265) (lf 1712265)) (node (lf 1974441) (lf 1062970471157170268) (lf 1974441) (lf 1974441)) (node (lf 3195187) (lf 6936777502612443775012) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597689991) (lf 3424633) (lf 846777889042399280) (lf 9597689991)) (node (lf 11215908654132681310224) (lf 136354072559706) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 133605361361107) (lf 945837291984273428) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434528969722038816768052) (lf 9002893888271801679880) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570207763) (lf 113262784528436) (lf 8707709980683172020280) (lf 5570207763)) (node (lf 31339772813353) (lf 8855446057362144362542) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357895706) (lf 107764957872176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 1098979471933243404) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564833) (lf 6715371526736136437776) (lf 8117513262709334491216) (lf 1564833)) (node (lf 1581121) (lf 9150548944137946316878) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 936856487451033668) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 7674674278363839266836) (lf 3162371) (lf 3162371))) (node (node (lf 31339370061863) (lf 117659019165736) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436432397) (lf 1098983321566609416) (lf 5436432397) (lf 5436432397)) (node (lf 1941613) (lf 936823494652559368) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454791) (lf 3539327) (lf 936856480001851440) (lf 92918464454791)) (node (lf 1089971177395601554) (lf 864783491727261736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135158341) (lf 1004403882979688484) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 828743699054886924) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678052057092) (lf 1080966176089964602) (lf 7748569360841078079544) (lf 1243039678052057092)) (node (lf 105565532897448) (lf 981897974504865844) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718605909) (lf 1004406082942500914) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 990902974870536204) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319057) (lf 9150368766067990708240) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 8855446078252865290324) (lf 680003) (lf 680003)) (node (lf 1941733) (lf 1004418178912763974) (lf 1941733) (lf 1941733)) (node (lf 3293453) (lf 8707745989688981749780) (lf 3293453) (lf 3293453))) (node (node (lf 12416524425) (lf 12482723892) (lf 12416524425) (lf 12416524425)) (node (lf 7315628045) (lf 105015306240012) (lf 7315628045) (lf 7315628045)) (node (lf 16175194343) (lf 7748299118475156291592) (lf 16175194343) (lf 16175194343)) (node (lf 3227975) (lf 9003001990056021557284) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 7453367402570055188518) (lf 1335431)) (node (lf 129754989936804) (lf 136351925076026) (lf 129754989936804) (lf 129754989936804)) (node (lf 7583965263) (lf 120959097602060) (lf 7583965263) (lf 7583965263)) (node (lf 17248952557) (lf 8707610875103090622472) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154255887) (lf 13087653934) (lf 6936804531906789441586) (lf 3154255887)) (node (lf 64325524299813) (lf 8265123222106065813544) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206549) (lf 860288695038050342) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249018101) (lf 1062940778772611084) (lf 17249018101) (lf 17249018101))) (node (node (lf 1532059) (lf 1008923977362178134) (lf 7674737355146901635140) (lf 1532059)) (node (lf 9224227824150620029082) (lf 8265123232001670463546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 1004413779926663224) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 9002749779680795328532) (lf 2056383) (lf 2056383))) (node (node (lf 11342749829) (lf 9298023783451228373008) (lf 11342749829) (lf 11342749829)) (node (lf 15503909063) (lf 129755190755423) (lf 15503909063) (lf 15503909063)) (node (lf 16712081639) (lf 990906280049344592) (lf 16712081639) (lf 16712081639)) (node (lf 3162411) (lf 801730896981262372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 7231925411090868355114) (lf 4630814725)) (node (lf 1071961176664227982) (lf 138552290541646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948497) (lf 1004400583371014164) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 7231952413996934955016) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398541) (lf 16107724912) (lf 7674737345251296985138) (lf 44533509398541)) (node (lf 101717107957911) (lf 8264979110216524578862) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272597) (lf 860288695306485802) (lf 6510272597) (lf 6510272597)) (node (lf 16846250171) (lf 936846584397053964) (lf 16846250171) (lf 16846250171))) (node (node (lf 120958896832666) (lf 102264245534736) (lf 9003074065242245660740) (lf 120958896832666)) (node (lf 16980123837) (lf 9150666030031676768320) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1004413780195098684) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 1062930883168043028) (lf 8657838145) (lf 8657838145))) (node (node (lf 100617059360903) (lf 9150593946049359642640) (lf 100617059360903) (lf 100617059360903)) (node (lf 6107521035) (lf 1004406080123928584) (lf 6107521035) (lf 6107521035)) (node (lf 7315742763) (lf 1098999263142862940) (lf 7315742763) (lf 7315742763)) (node (lf 3391797) (lf 8707664933691781955620) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 936849882931986480) (lf 11208351879)) (node (lf 32439284441139) (lf 138553498501216) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 1062930883168428052) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 8707773004689676255240) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659219) (lf 138551552344116) (lf 7674728341350577111096) (lf 10134659219)) (node (lf 66524279136297) (lf 9298239972726016966702) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407855819) (lf 111063492804656) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067049149) (lf 909834881834975244) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564827) (lf 7895963147455695224848) (lf 9003002015344788996178) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 9150566958536455831630) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 945863680263340100) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 9002839851673342902292) (lf 3285391) (lf 3285391))) (node (node (lf 26940786647049) (lf 136350717116456) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315628107) (lf 81370235961356) (lf 7315628107) (lf 7315628107)) (node (lf 16175177963) (lf 1098953083653816328) (lf 16175177963) (lf 16175177963)) (node (lf 3473729) (lf 9002893903664964468772) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11342520453) (lf 79168327147536) (lf 936857579513495600) (lf 11342520453)) (node (lf 31339638579237) (lf 1080956277062271016) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852499029) (lf 882795693293994020) (lf 7852499029) (lf 7852499029)) (node (lf 16712130803) (lf 936830091722391564) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243039680132456452) (lf 981890282822516800) (lf 8707809059874974351416) (lf 1243039680132456452)) (node (lf 1116998273120780456) (lf 963886874261880884) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389402717) (lf 1004411580500721714) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 990906273405468684) (lf 1056879) (lf 1056879))) (node (node (lf 15100813457) (lf 864770297587728400) (lf 15100813457) (lf 15100813457)) (node (lf 1728707) (lf 8265123247394833252438) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1098987168514957382) (lf 16443613413) (lf 16443613413)) (node (lf 3195157) (lf 8707773011286746021908) (lf 3195157) (lf 3195157))) (node (node (lf 58827831894059) (lf 14362001460) (lf 58827831894059) (lf 58827831894059)) (node (lf 100949364644900102929432590) (lf 122607894986764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 6125057697579801018376) (lf 16040943791) (lf 16040943791)) (node (lf 3162443) (lf 801731996492890150) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 1098969576328527910) (lf 90119)) (node (lf 15772016811) (lf 16912449588) (lf 15772016811) (lf 15772016811)) (node (lf 131405532717255) (lf 107758515421196) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 6936714436824497684488) (lf 1974385) (lf 1974385))) (node (node (lf 5033271307) (lf 927831143100301328) (lf 1062960569982206000) (lf 5033271307)) (node (lf 64325524299827) (lf 9150449844055423057960) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045637) (lf 1004417077119418404) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 828752495148040204) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 954876381639639118) (lf 7748515319844572790844) (lf 5838921751)) (node (lf 67623924949035) (lf 981902372551442484) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766869) (lf 990896933328093234) (lf 139103053766869) (lf 139103053766869)) (node (lf 974959) (lf 1098999263142838284) (lf 974959) (lf 974959))) (node (node (lf 417827) (lf 1134986279256490000) (lf 417827) (lf 417827)) (node (lf 1026937276495052932) (lf 9150666042126304673878) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 990902981514461258) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 9002947938064399990804) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 8707755006783841157158) (lf 7158066364012550996100)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 129757338238988) (lf 7584096337) (lf 7584096337)) (node (lf 1990771) (lf 882780298319101960) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 13087752250) (lf 7231970451485188653106) (lf 11745239183)) (node (lf 1499191) (lf 9298239969427482083368) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 1004410480183771174) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 107756703318028) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 1080983770423492698) (lf 8707773037675025088580) (lf 14698111115)) (node (lf 68723839311931) (lf 9150512907644345892928) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 990896933730746424) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 9002758786880050085908) (lf 1958079) (lf 1958079))) (node (node (lf 30239724199943) (lf 9150512881256066826256) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630405) (lf 860268901815189512) (lf 1630405) (lf 1630405)) (node (lf 16712081637) (lf 1098992666073096272) (lf 16712081637) (lf 16712081637)) (node (lf 3359023) (lf 909817289648767012) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3178869) (lf 8707746001783609655338) (lf 13221666949)) (node (lf 35737416622097) (lf 138552693194836) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020456222141603906) (lf 882786897200971796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867061) (lf 7674692286165279014920) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 936836693155233928) (lf 107213658423336) (lf 8117504239017405317170) (lf 936836693155233928)) (node (lf 7010591510958326464662) (lf 8855301942174068244526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 189122443133012) (lf 909820589593149482) (lf 189122443133012) (lf 189122443133012)) (node (lf 68727329366077) (lf 882806686598234124) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221207) (lf 119856431841296) (lf 9003074066341757288518) (lf 221207)) (node (lf 516155) (lf 8265096221399022469198) (lf 516155) (lf 516155)) (node (lf 942183) (lf 1099000917242314812) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 7674647256766074994708) (lf 17249018097) (lf 17249018097))) (node (node (lf 8486285992611741450374) (lf 95668786282536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 909832137216704520) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726059) (lf 738665108095467528) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 8707691955289546227748) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3506557) (lf 882808885621522480) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 6715398561528040243240) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 860278799299035172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461525) (lf 9002947931467330224136) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161207443) (lf 1080963977066709046) (lf 7674737348549831868472) (lf 14161207443)) (node (lf 11511308765289750364200) (lf 1008908577555300404) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9224371956933029609626) (lf 120959097602096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 1098986069003108364) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564815) (lf 783705503489703952) (lf 1564815) (lf 1564815)) (node (lf 1153027620231151800) (lf 9150666037728258162766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 1062957271447494724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 8117414150532183326740) (lf 3227913) (lf 3227913))) (node (node (lf 11342766245) (lf 116559910174766) (lf 11342766245) (lf 11342766245)) (node (lf 5436383245) (lf 91265840758796) (lf 5436383245) (lf 5436383245)) (node (lf 1135039063399416036) (lf 6567707497755597504520) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195205) (lf 7748569349845961801764) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 9002812839971183280166) (lf 1106053)) (node (lf 129205167055019) (lf 123157516910646) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125297862) (lf 111057050353676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510795824) (lf 8117306057544056471560) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476885643) (lf 1008895936393117712) (lf 1062963868517138480) (lf 11476885643)) (node (lf 33538930286629) (lf 8855364989270316662824) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206611) (lf 1062972118612672548) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 990882084149297164) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 1080977171206242382) (lf 8117477222917199183932) (lf 14429642887)) (node (lf 103916399648939) (lf 1080987063388209204) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305045) (lf 1004406083345154104) (lf 15101305045) (lf 15101305045)) (node (lf 2105591) (lf 6567779561946705330196) (lf 2105591) (lf 2105591))) (node (node (lf 1466531) (lf 7600923328666862616592) (lf 1466531) (lf 1466531)) (node (lf 12027664488512300269574) (lf 9150593986731289870426) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2023655) (lf 1062960569982378058) (lf 2023655) (lf 2023655)) (node (lf 3260709) (lf 9003074038853966594068) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 8707800042780114944038) (lf 2483101701)) (node (lf 96218744414351) (lf 138551351017536) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206735) (lf 860277698713649172) (lf 15101206735) (lf 15101206735)) (node (lf 16577896691) (lf 1062924286098276360) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 14228676692) (lf 7305793456577180106802) (lf 11745222791)) (node (lf 65424633258023) (lf 954858784151732270) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986667591) (lf 1062972118746890278) (lf 7986667591) (lf 7986667591)) (node (lf 16980599027) (lf 115454224236556) (lf 16980599027) (lf 16980599027))) (node (node (lf 12684894357) (lf 1135030262339436640) (lf 8707800059272789360708) (lf 12684894357)) (node (lf 12953559227) (lf 9298113881832055013440) (lf 12953559227) (lf 12953559227)) (node (lf 141302345474257) (lf 1098979471933562936) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658067569) (lf 828743699055116308) (lf 8658067569) (lf 8658067569))) (node (node (lf 88859811084653856798556166) (lf 9298113855443775946768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712325) (lf 1004392885984198664) (lf 1712325) (lf 1712325)) (node (lf 1876137) (lf 1098993770618060882) (lf 1876137) (lf 1876137)) (node (lf 3211569) (lf 1062939679261065252) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 936846584397054000) (lf 2617319431)) (node (lf 62126769446953) (lf 136353804124246) (lf 62126769446953) (lf 62126769446953)) (node (lf 120410953392339) (lf 1004413777510744084) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 7748515291257270468616) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114359947894920) (lf 1134999476013858856) (lf 9003074055346641010738) (lf 114359947894920)) (node (lf 9076653868811560468630) (lf 8855392014166615818286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 105015708942384) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 945857082320945164) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319067) (lf 138548129792016) (lf 8707809069770579001418) (lf 1319067)) (node (lf 1564859) (lf 8043744299713359953998) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 909834889686761540) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 6936804515414115024916) (lf 17248952513) (lf 17248952513))) (node (node (lf 26940786663461) (lf 105564391079976) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436432453) (lf 1062954524547579912) (lf 5436432453) (lf 5436432453)) (node (lf 16846250155) (lf 882780298318807048) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 8117414159328276348964) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972292462395396) (lf 3441023) (lf 1062952873400696880) (lf 1188972292462395396)) (node (lf 133603213598867) (lf 8855220874082240544808) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852433491) (lf 860285396368900132) (lf 7852433491) (lf 7852433491)) (node (lf 1117027414004498644) (lf 738671705165299724) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7748434236364146507923) (lf 864793393975787578) (lf 8117477220718175928376) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 1080969471201902644) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321755) (lf 134155384815664) (lf 6510321755) (lf 6510321755)) (node (lf 139104127525053) (lf 1098987168514752524) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362346513) (lf 7895990169053459496976) (lf 4362346513) (lf 4362346513)) (node (lf 565315) (lf 8855401042256591503444) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1099000917779185732) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 7674728321559367811092) (lf 3178765) (lf 3178765))) (node (node (lf 101716168319113) (lf 136351119769646) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315628101) (lf 12818186252) (lf 7315628101) (lf 7315628101)) (node (lf 7449927727) (lf 7305577260705321746440) (lf 7449927727) (lf 7449927727)) (node (lf 3342661) (lf 8707809048879858073636) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 7674674288259443916838) (lf 1597573)) (node (lf 15906349227) (lf 105565599039546) (lf 15906349227) (lf 15906349227)) (node (lf 8781650092016033906830) (lf 122609505796108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 6789149491433807593480) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140957195) (lf 11275624488) (lf 1062970465587003440) (lf 1140957195)) (node (lf 64325255864357) (lf 8855392010868080934952) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319253) (lf 105014500917286) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130805) (lf 828753594659684364) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107389979) (lf 1008922875703066708) (lf 9002956967253887303740) (lf 6107389979)) (node (lf 102816351084699) (lf 8265123229802647207990) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 891817741928415288) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 7674584206371291693076) (lf 2056439) (lf 2056439))) (node (node (lf 10773348921001831055364) (lf 8265006115321614434320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14430101703) (lf 9298276037806919712880) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 1099000918181838922) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 7674593222366639472676) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 936842186350526506) (lf 4630618117)) (node (lf 855780147877691534) (lf 123159127523406) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709085573265) (lf 1004396185324437524) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880275) (lf 8707664918298619166728) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 15033720928) (lf 8117450195821876772914) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 7084369475098456277038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 122606955397162) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 828760191729549324) (lf 16846315739) (lf 16846315739))) (node (node (lf 103364831690900) (lf 95667175669776) (lf 9002956971651933814852) (lf 103364831690900)) (node (lf 16980091067) (lf 9150566950839874437184) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564941984) (lf 1004410481660166204) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 909808493555744788) (lf 8658034785) (lf 8658034785))) (node (node (lf 127005338443943) (lf 9298122862643030704144) (lf 127005338443943) (lf 127005338443943)) (node (lf 114362498449544) (lf 1004400582565707784) (lf 114362498449544) (lf 114362498449544)) (node (lf 2039977) (lf 1062970465587028060) (lf 2039977) (lf 2039977)) (node (lf 3227955) (lf 7231925407792333471780) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 882806686598234160) (lf 10134560903)) (node (lf 11216124826914795094032) (lf 138553095848026) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120410819158163) (lf 1004418175557320724) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676543674628493180980) (lf 8707754990291166740488) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570224147) (lf 116559171977268) (lf 9002857885863061717048) (lf 5570224147)) (node (lf 66524279136309) (lf 9150593962542034059310) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 107758515421232) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 936852081955274764) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826977) (lf 7084306408210998558736) (lf 8707854109065387671632) (lf 1826977)) (node (lf 35738222010417) (lf 9298122896727891165262) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 936856481008582724) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 7748461254658811691028) (lf 3187075) (lf 3187075))) (node (node (lf 26940786663433) (lf 119858042454056) (lf 26940786663433) (lf 26940786663433)) (node (lf 6241738821) (lf 1098953083654496264) (lf 6241738821) (lf 6241738821)) (node (lf 8389533805) (lf 945830694041518088) (lf 8389533805) (lf 8389533805)) (node (lf 3375425) (lf 7748515306650433257508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907719) (lf 10939924496) (lf 990899676335603760) (lf 9731907719)) (node (lf 1089973376418857106) (lf 954855485616848936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 46734814781461) (lf 860290893927120932) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 846758097832804364) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243039680132456466) (lf 1116999922454822970) (lf 8117504242315940200504) (lf 1243039680132456466)) (node (lf 1116998273120780456) (lf 1008919572671742004) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389369947) (lf 882810542271004722) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513899808129212) (lf 1062960569982205964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1581217) (lf 9297942718657935556624) (lf 1581217) (lf 1581217)) (node (lf 1614019) (lf 9298167936022699835476) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 990900782491205702) (lf 2007269) (lf 2007269)) (node (lf 3326221) (lf 9002893894868871446548) (lf 3326221) (lf 3326221))) (node (node (lf 828755251310133384) (lf 12885426228) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 97862910623756) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 8117233999950018412552) (lf 16175194319) (lf 16175194319)) (node (lf 3260743) (lf 9003074047650059616292) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 7674728331454972461094) (lf 1204363)) (node (lf 15839084708) (lf 138550948364346) (lf 15839084708) (lf 15839084708)) (node (lf 5436465169) (lf 120952655151116) (lf 5436465169) (lf 5436465169)) (node (lf 16175177937) (lf 9002758780282980319240) (lf 16175177937) (lf 16175177937))) (node (node (lf 5301739535) (lf 1335348) (lf 7231952437086679138354) (lf 5301739535)) (node (lf 64325524299797) (lf 9298140890235679752232) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470204565) (lf 1004403883113906214) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283577) (lf 936842186350477324) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1794203) (lf 1080981571400237142) (lf 8707755023276515573828) (lf 1794203)) (node (lf 9224227824150619963546) (lf 9150566947541339553850) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 936853738202202168) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 747678905225494548) (lf 2023663) (lf 2023663))) (node (node (lf 15369314469) (lf 7822347307946563190800) (lf 15369314469) (lf 15369314469)) (node (lf 14430036103) (lf 105012487356424) (lf 14430036103) (lf 14430036103)) (node (lf 1974503) (lf 990906273606893648) (lf 1974503) (lf 1974503)) (node (lf 3195179) (lf 828752495148138532) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 9002812842170206535722) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 117661971955796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353681) (lf 860288693830090772) (lf 132506252353681) (lf 132506252353681)) (node (lf 16309182643) (lf 7453313342881852227592) (lf 16309182643) (lf 16309182643))) (node (node (lf 44533509398537) (lf 16644333688) (lf 9002902918560800620594) (lf 44533509398537)) (node (lf 135802102669491) (lf 7600923345159537033262) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120885333) (lf 1004403883382341674) (lf 8120885333) (lf 8120885333)) (node (lf 16846119099) (lf 990889780730806284) (lf 16846119099) (lf 16846119099))) (node (node (lf 120958896783508) (lf 105562780467216) (lf 8707773038774536716358) (lf 120958896783508)) (node (lf 16980123837) (lf 9298239982621621616704) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 936852082962071612) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 1098959680723877908) (lf 17249050873) (lf 17249050873))) (node (node (lf 127005875364007) (lf 9298167898639304491024) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 882810539452432392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 1099008064269221996) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 9002812838871671652388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 945857082320945200) (lf 13355835527)) (node (lf 30240126951443) (lf 136355548954736) (lf 30240126951443) (lf 30240126951443)) (node (lf 8929206034056162730178) (lf 1062972117538930708) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 9002920909869565952008) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10403094675) (lf 878304194132918326) (lf 7748515317645549535288) (lf 10403094675)) (node (lf 35737953542185) (lf 864791188308672564) (lf 35737953542185) (lf 35737953542185)) (node (lf 120410684874907) (lf 111057050353712) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 936856480001851404) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826971) (lf 8264898028930557345808) (lf 9003074072938827055186) (lf 1826971)) (node (lf 96718788228421268288176160) (lf 9298140911126400680014) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925315) (lf 1004418178778546244) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 7231970434992514236436) (lf 3293443) (lf 3293443))) (node (node (lf 31338833158153) (lf 138549740404776) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241738765) (lf 122605478772748) (lf 6241738765) (lf 6241738765)) (node (lf 16980484331) (lf 6051198663690790535176) (lf 16980484331) (lf 16980484331)) (node (lf 3506497) (lf 7674737337554715590692) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11342585993) (lf 89619861766160) (lf 1062958370958917680) (lf 11342585993)) (node (lf 31339638579221) (lf 7084369471799921393704) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241820693) (lf 1004410480049553444) (lf 6241820693) (lf 6241820693)) (node (lf 16712130791) (lf 1062930883167813644) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 1008911880586788928) (lf 9002956965054864048184) (lf 14295408787)) (node (lf 136352328261800) (lf 981901273039798324) (lf 136352328261800) (lf 136352328261800)) (node (lf 8389369941) (lf 909824987639660594) (lf 8389369941) (lf 8389369941)) (node (lf 1056863) (lf 1062963868517138444) (lf 1056863) (lf 1056863))) (node (node (lf 15101075617) (lf 927820693310439440) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 9150566962934502342742) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1099000917913403462) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 9002920916466635718676) (lf 3277077) (lf 3277077))) (node (node (lf 10994736874783047434250) (lf 14630469684) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300615) (lf 105015977410572) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 6272631650169745866760) (lf 16040911055) (lf 16040911055)) (node (lf 3195211) (lf 828753594659766310) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155655) (lf 3490127) (lf 6789203551122010554406) (lf 155655)) (node (lf 12550758539) (lf 105565330604086) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 122608700391436) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722499121) (lf 7231862342004387381256) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5033517067) (lf 954852740864573456) (lf 1098989367538040880) (lf 5033517067)) (node (lf 29140480991253) (lf 9298023796645367906344) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672045589) (lf 945860936114782244) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 882795691481792524) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 954876383787122766) (lf 8117450201319434911804) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 1008923970718318644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853205) (lf 1062954527366152242) (lf 14832853205) (lf 14832853205)) (node (lf 909407) (lf 1099008059235991564) (lf 909407) (lf 909407))) (node (node (lf 1351843) (lf 7084369458605781860368) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 9298239994716249522262) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 990902975072010314) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 9002956945263654748180) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3440993) (lf 7674755353052736733222) (lf 1089541)) (node (lf 26941189349415) (lf 123158187999296) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223377) (lf 134153237331980) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 909801896485978120) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 12886237248) (lf 7674692309255023198258) (lf 13892722831)) (node (lf 31339772796967) (lf 819750793317351470) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653250196) (lf 945860936248999974) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615707) (lf 108856349163532) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 1080987066810892384) (lf 9002920942854914785348) (lf 14698373275)) (node (lf 68723570860085) (lf 7896161332227578953792) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 1062954527768805432) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 8707628896098669903892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 56628540203047) (lf 7896161305839299887120) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712327) (lf 666607518017028104) (lf 1712327) (lf 1712327)) (node (lf 1974501) (lf 1099000918584492112) (lf 1974501) (lf 1974501)) (node (lf 3457327) (lf 936838887815643172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3277173) (lf 828760191729549360) (lf 13221798021)) (node (lf 62126769446959) (lf 119861129461846) (lf 62126769446959) (lf 62126769446959)) (node (lf 102157552558725185994768402) (lf 1004410478975811604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528305913909) (lf 8707709954294892953608) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114358941237384) (lf 864783498371137576) (lf 9002947954557074407474) (lf 114358941237384)) (node (lf 9076653869361651925158) (lf 9150449847353957941294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 189124053745748) (lf 1062954526829281322) (lf 189124053745748) (lf 189124053745748)) (node (lf 68727329235005) (lf 891813885987192844) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221199) (lf 123154966773776) (lf 8117504252211544850506) (lf 221199)) (node (lf 516151) (lf 8855392031758801862734) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 891820491177246788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 7748434233061047418900) (lf 17249018081) (lf 17249018081))) (node (node (lf 8486322021408760414342) (lf 11274715176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 945830694914506760) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 74770012012552) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 9002839860469435924516) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061023700435124228) (lf 3359103) (lf 909830483788398640) (lf 9740061023700435124228)) (node (lf 102816619585683) (lf 7084333443002902364200) (lf 102816619585683) (lf 102816619585683)) (node (lf 1744981) (lf 1004393987374891044) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 9002956938666584981512) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013756563) (lf 1080971125167358006) (lf 8707755016679445807160) (lf 12013756563)) (node (lf 11511308769138242404392) (lf 1080966172666970164) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9224371956382669815962) (lf 120952655151152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 909835981346619404) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826959) (lf 6715398548333900709904) (lf 1826959) (lf 1826959)) (node (lf 9445602264933595545760) (lf 9298239990318203011150) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852630117) (lf 1062972120760156228) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 8707709960891962720276) (lf 3260681) (lf 3260681))) (node (node (lf 101716168335497) (lf 117659421818926) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315628113) (lf 122606686879756) (lf 7315628113) (lf 7315628113)) (node (lf 1957999) (lf 6789068426640514777096) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 8117504231320823922724) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3293523) (lf 6936804525309719674918) (lf 1138821)) (node (lf 8633913991695749628042) (lf 131953610063926) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191291231262545068174) (lf 122609103093772) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991998988336) (lf 8707601867903835865096) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13624369291) (lf 1080953530431176720) (lf 1098992666072973360) (lf 13624369291)) (node (lf 33538930286613) (lf 9298086847040151207976) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330785941) (lf 1098983323445657636) (lf 121510330785941) (lf 121510330785941)) (node (lf 8658034805) (lf 1062939679260966924) (lf 8658034805) (lf 8658034805))) (node (node (lf 14429905047) (lf 1080977173353726030) (lf 8117504244514963456060) (lf 14429905047)) (node (lf 103916399648923) (lf 1135030259721961524) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 882810542673657912) (lf 16980386013) (lf 16980386013)) (node (lf 2105583) (lf 6789140490831622602772) (lf 2105583) (lf 2105583))) (node (node (lf 1351717) (lf 7822284257551779889168) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 9298167939321234718810) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892551) (lf 1062972121162809418) (lf 1892551) (lf 1892551)) (node (lf 3309861) (lf 747687701318516772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 9002947947960004640806) (lf 4630585349)) (node (lf 131403384971431) (lf 116562057658446) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948559) (lf 1004392886789505044) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 1098953083654111240) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 14362632278) (lf 7453367409167124955186) (lf 13892706439)) (node (lf 65424633258007) (lf 1008901980485484590) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 1098983323579875366) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 120952453464076) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832378005) (lf 1117024662070427760) (lf 9002947964452679057476) (lf 14832378005)) (node (lf 12953559227) (lf 8265105220901695832128) (lf 12953559227) (lf 12953559227)) (node (lf 123709890896033) (lf 1099000916973879352) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658067553) (lf 846758097833033748) (lf 8658067553) (lf 8658067553))) (node (node (lf 88859811120682653817520134) (lf 8265105194513416765456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027366537) (lf 105012487651336) (lf 14027366537) (lf 14027366537)) (node (lf 2040049) (lf 1098993765584724050) (lf 2040049) (lf 2040049)) (node (lf 3244337) (lf 1098968476816900132) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764803079) (lf 3375481) (lf 1062947375842476080) (lf 4764803079)) (node (lf 62125695639569) (lf 138552827412566) (lf 62125695639569) (lf 62125695639569)) (node (lf 133605092925651) (lf 936830092729516052) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582389300) (lf 8117450172732132589576) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1204243) (lf 107214866432052) (lf 7231970454783723536440) (lf 1204243)) (node (lf 1515577) (lf 8855401021365870575662) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 122607894986800) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 990893079265738764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319063) (lf 6420223621556246741008) (lf 8707854105766852788298) (lf 1319063)) (node (lf 1564855) (lf 8265105228598277226574) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 909834883244310596) (lf 1876163) (lf 1876163)) (node (lf 17248821441) (lf 7231952420594004721684) (lf 17248821441) (lf 17248821441))) (node (node (lf 31338833174565) (lf 113260972589096) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241787979) (lf 1062924286098661384) (lf 6241787979) (lf 6241787979)) (node (lf 15772246187) (lf 891787497707765768) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 9002857874867945439268) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188972292932182022) (lf 3473791) (lf 1098981670956531760) (lf 1188972292932182022)) (node (lf 837769598262853778) (lf 9297942731852075089960) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933397) (lf 1004400584444756004) (lf 5704933397) (lf 5704933397)) (node (lf 1135041812513980628) (lf 81367081844748) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220629) (lf 927843788759089210) (lf 8707773031077955321912) (lf 1220629)) (node (lf 136901614297257) (lf 1135012667535654964) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 860288695843356722) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 936859778536783884) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509830161) (lf 8264925050528321617936) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 9150548947436481200212) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1004417079401119814) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 7748515297854340235284) (lf 3244301) (lf 3244301))) (node (node (lf 12416524453) (lf 138550143057966) (lf 12416524453) (lf 12416524453)) (node (lf 6241689613) (lf 6375735308) (lf 6241689613) (lf 6241689613)) (node (lf 7449731119) (lf 7453151213295266594824) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 9002956954059747770404) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 8707691956389057855526) (lf 1138823)) (node (lf 15906349221) (lf 116560715481146) (lf 15906349221) (lf 15906349221)) (node (lf 1712209) (lf 115461539381260) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 7231871349203642138632) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1206973497100812292) (lf 13087604776) (lf 1098999263142838320) (lf 1206973497100812292)) (node (lf 64325255864341) (lf 9298113868637915480104) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 122606686961702) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554745) (lf 882796790993436684) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269907) (lf 1080980471888609364) (lf 9003002003250161090620) (lf 1269907)) (node (lf 7010609527555859234970) (lf 8265006138411358617658) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 1004411580903374904) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 7748371182666264117268) (lf 2056431) (lf 2056431))) (node (node (lf 88255274414891845003001860) (lf 8855301925681393827856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503843527) (lf 122606552866852) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 945870277333106768) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 8707610890496253411364) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 1062942977795948586) (lf 2483200005)) (node (lf 1071961176664260774) (lf 131955220676686) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16175079633) (lf 122605479002132) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 9002812823478508863496) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 15033983072) (lf 8707746006181656166450) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 8264961095818015064110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 860285396771553322) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315707) (lf 882803388063301644) (lf 16846315707) (lf 16846315707))) (node (node (lf 120957017735316) (lf 9664102416) (lf 8707854102468317904964) (lf 120957017735316)) (node (lf 16980091067) (lf 8855446067257749012544) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005126304) (lf 1004411581171810364) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8657969249) (lf 936830091722620948) (lf 8657969249) (lf 8657969249))) (node (node (lf 100616656707719) (lf 8265123208911926280208) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 860288693024784392) (lf 1663051) (lf 1663051)) (node (lf 1117024664420122792) (lf 1062972122370768988) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3309875) (lf 7674647265562168016932) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3473785) (lf 891813885987192880) (lf 11208302727)) (node (lf 11216124835161333628944) (lf 131956428636256) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 133604958691475) (lf 990873288258060308) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434676557187076642734132) (lf 9002902895471056437256) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5570256915) (lf 123158389325876) (lf 7305793459875714990136) (lf 5570256915)) (node (lf 35737953558569) (lf 9298167915131978907694) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 122608700391472) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180253) (lf 1062952873400696844) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269911) (lf 7600815242275805528080) (lf 9003002014245277368400) (lf 1269911)) (node (lf 96716463925156082222497824) (lf 8265123242996786741326) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892547) (lf 1004417079266902084) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 8117396136133673811988) (lf 3219847) (lf 3219847))) (node (node (lf 31338833174537) (lf 123156577386536) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315480645) (lf 1099000913752653832) (lf 7315480645) (lf 7315480645)) (node (lf 13429788193594314408036) (lf 990866690986311688) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408193) (lf 8117450188125295378468) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92918464454789) (lf 13087408144) (lf 1062957271447273520) (lf 92918464454789)) (node (lf 8929061901273685835922) (lf 963862685005807656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 1004406082002976804) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 882786895388639244) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645083369476) (lf 927847087293972544) (lf 8707800052675719594040) (lf 10182981059645083369476)) (node (lf 136352328261814) (lf 1080977167783411764) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 882803389875388466) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 1098989367538040844) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843361) (lf 819734300642934800) (lf 1843361) (lf 1843361)) (node (lf 1630403) (lf 9150666041026793046100) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 1062958370959122502) (lf 1876165) (lf 1876165)) (node (lf 3490065) (lf 8707754996888236507156) (lf 3490065) (lf 3490065))) (node (node (lf 1400875) (lf 13825065012) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 122607492284428) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194287) (lf 8707529810309797806088) (lf 16175194287) (lf 16175194287)) (node (lf 3293511) (lf 765703199339659302) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 8707745999584586399782) (lf 1335435)) (node (lf 15839232170) (lf 113262583201856) (lf 15839232170) (lf 15839232170)) (node (lf 62128917192783) (lf 122610311200780) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347153) (lf 8707628889501600137224) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5301985295) (lf 1597492) (lf 7674674294856513683506) (lf 5301985295)) (node (lf 64324987297813) (lf 8855446054063609479208) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 1004406082137194534) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114361) (lf 97859890708492) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627475) (lf 1008926174237950042) (lf 7674755369545411149892) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9298167921729048674362) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 1004417078461595704) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 6936723450620822208532) (lf 2023647) (lf 2023647))) (node (node (lf 1026913085091496068) (lf 7896134284241535614992) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023109831) (lf 74773166129160) (lf 127008023109831) (lf 127008023109831)) (node (lf 2040039) (lf 1004423677142073424) (lf 2040039) (lf 2040039)) (node (lf 3244331) (lf 846766893926055972) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 7674674290458467172394) (lf 11074084997)) (node (lf 35737416622121) (lf 123159530176596) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080987069898670224) (lf 1004403881905946644) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9224480056519836713138) (lf 7674674271766769500168) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849072140) (lf 16644595832) (lf 7674755359649806499890) (lf 82209907429036952849072140)) (node (lf 101717107859607) (lf 7822284274044454305838) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967255) (lf 1004406082405629994) (lf 8120967255) (lf 8120967255)) (node (lf 2072701) (lf 1062947375842476044) (lf 2072701) (lf 2072701))) (node (node (lf 120958896832660) (lf 113259361976336) (lf 7748569368537659473990) (lf 120958896832660)) (node (lf 2072765) (lf 9298276011418640646208) (lf 2072765) (lf 2072765)) (node (lf 942181) (lf 1004417078730031164) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 6789203541226405904404) (lf 17249050865) (lf 17249050865))) (node (node (lf 127005875298439) (lf 9150666003643397701648) (lf 127005875298439) (lf 127005875298439)) (node (lf 129207314800843) (lf 882780300131205128) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 1099008059235991647) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 6936804524210208047140) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 990893079265738800) (lf 11208417415)) (node (lf 32439284424723) (lf 138554572243056) (lf 32439284424723) (lf 32439284424723)) (node (lf 8043744303020015894674) (lf 1098983322371915796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028069) (lf 7748569334452799012872) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 864791194952532022) (lf 8117450199120411656248) (lf 12013707411)) (node (lf 66524816023605) (lf 954863182198259764) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675210) (lf 114362027737136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 945863679390810124) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237135) (lf 8855193839290336739344) (lf 9003074078436385194076) (lf 1237135)) (node (lf 96718788228421268019740704) (lf 8855446074954330406990) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925283) (lf 990899676537126980) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 7305757411287486660628) (lf 3350935) (lf 3350935))) (node (node (lf 31339370061833) (lf 11677368366) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315480589) (lf 105014366601228) (lf 7315480589) (lf 7315480589)) (node (lf 16175177957) (lf 6124985639985762959368) (lf 16175177957) (lf 16175177957)) (node (lf 3522881) (lf 8707755005684329529380) (lf 3522881) (lf 3522881)))) (node (node (node (lf 756683911430455428) (lf 819744752043212816) (lf 1098987168514752560) (lf 756683911430455428)) (node (lf 64325255864371) (lf 7822284270745919422504) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433477) (lf 891817740586237988) (lf 7852433477) (lf 7852433477)) (node (lf 16712130775) (lf 1098959680723648524) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408773) (lf 1080969474624847936) (lf 8707854095871248138296) (lf 14295408773)) (node (lf 33539064487979) (lf 1008922871206674484) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890978005) (lf 1004413779524010034) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007735) (lf 1098992666072973324) (lf 1007735) (lf 1007735))) (node (node (lf 303139) (lf 954842291477315600) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 9298140915524447191126) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 936859785985917002) (lf 15906676901) (lf 15906676901)) (node (lf 3293461) (lf 7748569341049868779540) (lf 3293461) (lf 3293461))) (node (node (lf 10994736881380117200906) (lf 15033172020) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967755) (lf 103360468844556) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911023) (lf 738665108900970504) (lf 16040911023) (lf 16040911023)) (node (lf 3244363) (lf 882796790993518630) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p34518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bca230c37b08c14a961a880a523454a8e08a86ab088613422f9c4c1097a29222f8c5f30be21592429c85510a54a8695089cd05b22722950c2db05c6281a94fc5910b6d4a7602b803d00fd3bde1eb83f11ded4a6e7ba846f22694a661b6803901ee491c1bf44618c7a118294bc18700ae4a2c0128173014204640b45295823204d2949c73f0bc21bc2948c5230d0e0e6c25b528f98c636c423a8d6ca12741e479e8475212511860758460a3bb1cfc8ee927d0ac94a361bc85cf0ac90c6e1a6831aa51700fc02b807e8f471f4c3d15289808e0e12943ca1113b60b5c515528581c2118a941c01900fd4a0602b81c6a4ff1484291845ca4fb165c2ca8726a4f7080418c4263830a098a93cc35513322cec563c249158d49de1bd80e108c149d6359831aa3bb1cfc8ee527386f611823b4c8210ed13bb67768ef707ee3bfa8f6c1890b22070a3f8c09b068e17ac39b842b23da18443d2c7f10f4949c604d822a863b0d3418e526f869a1acc18e526d823604ea935c72b0c8a1b3a934c173019108ee1a8823aa4cf0d2c0ba8362a4cb08dc931c5ff0bf61592930c4ab098d497e05b8932a4bb060c04181fe8a7310dc3a5853886d71d3c1b5525ba4b6497477083d71e05497692d925d07aa3b8a92ec3db24b73bd477983ed1db549661f483e507a6448a92bd2571c4602e47505257817602f46e55255a312280c4f882d913e9494e1ee83d9226d49460c1808703fd493e335863109411fae41087ea833f1614023819ea49b160c334524b81a600dc14f8477235a46c23bfc8210efd49262bd86e90cd1491e3f687818fa61e02922c3ed07de37628c5c5992315104628f8435014e1042921c7430de94906414923f907e20f4308523d8e9e05f41b4523b8e5a1a9c2ea84f50da2183c91cc85f10c220ea91bc0a5019148d619e92338e860da2918c73106b548be28b8737085614aa916c17906d148ae2b3802d238148a63cd8786a44f18a424180d101ee098c912c0cd0ef1488e901873d0e4d48060bd9200a4331d3c90c52218d321a84393521f890603da3d8c08703f9033642c87b0818f03340a880c6a43b061c021819ea437090c1268968a433147c0be8538a42f485c2b7856b2275485e7ec85671fb53e4e0ed81d51f253ffe7d081d11ffd485690a912d0ada456290ac5670ad244ba909c5650cb21792908c0eb08c90ad61a382b48fcb1d8c3f2520f805e00a476e405d86ee017405883a0a41b0ae48c5520b823a04641e252098a46464c012811702d1481e43487a4a40b1844401c7f11005480e35786ad0ac9480605280caa3ff3e9c80081d11c5107160c481c4a31706248c551fda11a0f5c84051fb86961d24176836aa3df452489691ef223d45268a483d907ae3bf28a4d14907e23bba8fcc5cb078e0f0c00f86b50ac947de1a5836aa3eb15d433085b6a3e715d434f85b6a3e31ac428486f4a3df0f7c1eb8edca3db17ac0d1822a907314940588838a3d7392c73183f11ba547a68f4912d07de3bf28f4c3ed07e63b728f3cefb22aa0fc489551e38a2e05c48f1852b23cb1f74415c82d1055478e0b8835ea3c31aac08a8308a3bf0d3435d91dd8be21c9a8edc51f0a1a14d28ecc6610de5475e31e80eb04e54756052813f82f2030a09ec13d029a04fa8e9c28b0912034407c51d18b1201441c851cf83a247360ca91cb80d647263c4876390b61d8a8e3c5f70c4547163aa87e2a38705fc0198198a38305fc8dfc29b033146f63f38835909a20d28ddc29b0d8a19528dcc68b021e0b228dbc61b0c2a1c9a8dac4772367034c07c51b18ade0a7c0cc51af8d16043c25a51ad81f246ae3c6877d906e1df28d4c6950d361c9a8d3c5f50c4546960a8814f04761c7416551a38bee08ea8d0c6b109c5467e28f8538a3070de48c151978b2207a415f805f038d460e2e78091078d037606e80db02d120e6300841084730d4411c46f98a4a180420a46f78dee1c2c37c480d831a460a3fdc52508211fde41087f68fe321a441c47ef90b21fea3aac7550fdd1f2e0c3819e8f670dd48cb479b90b21e6a3afc75f0f951d6e3ad880c8eaf1d5c3f847958f2a216c3d9519d874a41ea8cdc85b0f29466675182171d61465e2c0849d070908d61a88234a32b0eb4774c3a51dd11ed63ca885b0f391e4e42c87928f3f1ed4426879ea32704240868024a323042c083802486d30d2c1b4518f8d62047427140c181360914060518d8ae6188a8c5c061038d0d761a1835c8ce3037c139407380e601dc012466b8ce215343355189a30e462416a8a06a31328ac8c3c2df05a228428c2c4c1097629328c1c0df0c6609ca8c0c14f02ae04ea8bfd17f21be0f64876517f87ba0fbc86c517d823204741e4517ba2f643bc1f890d8a2f70f7c1ec90e0a2f345e48bd909f050a43e28bdc29104f2431a8bcd0a721a209fc889517382a2056409d419582fe06528b8c1890aaa09a40e4516da2e245b48b98fcf04f642aa8bbc7130e16081c18e5171a2e20a4413c828d1f7945be8b78291051a3eba8bac7130e16046c18d517384fe0a547d950499f3e0a24824516da2da45c68b8828505363ec28b8cfc70502428a8b7cf9d0536418a8b6cfbf21360a2486a516b80b6017c0b45169848e09444b9516783c2088a8b2d16322ca00a40168e6ca2cb458c6ee80331b85458e0158031006e37128b0c17106b5) (ReplayFast.packedGroup 6 0xf748385351a0ea0f64841534f8b9a083a9a6c6bb06394d2e316866ca693169c901534783d208ea9a2c2010e161c3c18e8159263d4d0e1009341a63e1c5c18e533f8e9614da99ec73126770d7499cc6d1266f211c3eb4435886a4cd60539268a6670b2c92a53318f221fb2997c437238d4cb635583b909a54cae8c882ca87f7027c1fd5329882e14c2993c5df0ac94c96215825125dd4bb62f492eca647091404d92f986ba4be405f5321814a4c7e1008238a63b210c307531b80fa031a98cc11509a54c5e107821ca62b02949345313872e1592988c05703894c3e0e282cca5634ac4295530d82ee143c29b530b82ee467a984c11d09c94c1e2f483f8a60b056406253038d4e134a980c7d310c94bfe4208610a5fb0e5420986fb8e3a12da309c30b03ee08e2306c6130df6183297dc73906b94be63bb87dca5ef029411c52f58a1e4b8a979c73b06b94bc601f87caa5df1cec1ae91e5a3ca14aa976c09d07f14bae1f18ea490871f7c42152e988fe4152973c43925cb05ec8cf52e382ee14d2970c5e90c214b7e295882b10814b762fb8238a5b7180411c52d98bde08aa849cf6f21254b5e3ad87e889a31a9c26852c987b23f4a95dc33905f94ac6368884710494aa642386d086d70d2c1b552a38086487a950d06120aa0fc4750475d8eba208a94dc05300aa05a294bc5730b6d4a1e0a58832a4f7005c03f52718ada4aea932c573253d494e1ca84b6a49708ec8d185ff0b6d48c60548234a44f00fc90fc5790f95486e2fb8236a42703ac31e827483c7078c94b51dd83124772119c351046547e62bd9212a3cf062496451e386a249928ecc185244d473e01691cea3a706249584fff9ede4a6a3f8c24f0fe13e4e7c98ffea37700ac90f51b18ade46ea1a1c34323c546968f491e6a2c3147c95448738a324a8a438c3df24a521be1a4927090db0d4493d4869a5424a1a430c24f2435217e1a1923090b705fc92547b18b7a1ec242cc74d0c4521560a991a4909b00dc8d8483f8ade4702416c37923f1208601c91d2903f1cf48ec419182fe06421afc34306bd08a61a4822883ff060c0ff41fd830607f21dec371077903060b680c08a57145c295438b86de0e2a1c8c36f07210ade1a382b6835f06040d741ab830206aa0d6c181035906a60c081a884570d2411542b3868e0aca158c34705610c1e1a28306832f05fc0cb419382fe064a0ccc17f033109960c282648fc30d0c8b0435b86860d6a1acc34306b10d5e1a1835688930dcc224438d86de0e321c7c36f071d0e4e1b78392888b0dcc222444786e6111a269c51909a50fe628e83f88fbf1f843ef47c78fc21f1a0a5c82d0295201e41688068fa720b440f4777905a1dda3c8c7d30f211dd63e987748ed71f4c3b547b98fa61ee2005c8210015206641088188ee720843b9480f9042203a41ec83f1079201641f88048f4f20fc3d347bd90aa1ef2423c86110bd206e430881a8f9f21843e747bb90c21eea3c2c8690f091d76434875c8f9b21a43e647bf90d21efa41bc837108d205e41b88168fa320dc3e847c9906e1f223ffc84d0ffd1ebe42687ae8edf21343b7481590b620523d6c85b0f59151e42c85468ea721643a9480990b22022384c86f0e1121ae439870890cf21ac384483390e21c22418c86d0e111e1643387088a8f20c42a347839066151a0a5c78502951d763c1814a80171d7400547598eb2002a3a9c753001546fe0bf8567237d4b56022849907090c261a2830886170d1418544d18a3213421fdc51d07f5112e1b9844aa55f0dd495751a18a42468229cc51f0a714a2e0f1928a86d705f41b5528183124a02944c37525114a360c5928ca4eb0d3493a528586f64a12906c599241948be0b7922ea4a316f4928523782f248da905c3792415484631e9210a5a715ac8e151db82ee476a8f0c34523c147461b791d0a3470d448d1518f8a12463a11bc351046d08f61a8823c882b149420a44df8a42137a1c2c37507090f2e1bc83ca878b0de41e243c386f20f0a338c18d0ce1103e292840e881b149420644138a4a104a163c34f058d0b2e1a782ca859b0d3c166445d86f6117218fc34d063d0c661a68318862f0d3418b41c78312071a0e1c189038507260c481c884df06341374273831a09ca232c37b08c9117e1bd845e838306240e044b98a4612e225bc523096d12d629184b4858b0d3c16242c9869e0b2213bc18d04ed09c60c6827084eb063413a420f8316083a1d0c37707410f1e1bc83c687930de41e4446386f6118a258c523096112ce29184b286cb0d2c1b2436786960d9a1b1c34b06c514d628f853489cf148427344e38a42138a270c52109c1139629084e4a2fb0de48be45338a3e14ca298c51f0a6114de28f8536a55b0ddc956527f86f649fa968c5832439067e0c3819ea46b05d491a51af8a4646ba8ebc18d23ad46e61a791b8a32f06248cb52cf808a1eca966c5750cd14b2e068922584c6489407c52c98b22071a963c59103894b1601c837ea587491c1bf52c18aea16dc95fc5550cd11f0e42a87c2a57b046c09a52bb8ca60dfc95cc7eb10914ade0689298a56b05d41b452b38efe2122958c05b25560712957c57d0709468609291a084671c9c1198168a55b01842cc83a0a55702b4054802486ff0db41bf52a98a1614d28bbc12322ed3dbe236848308fe3dba953c6b10a12)) (q (ReplayFast.packedGroup 6 0x35e68e4806c9aeb02dc8e64d2592720b6449e4d1980da30f63b1878903292f2e3b0806c8a530d3c1a88529070a00340e085a3039126ee005878e8a53105c1a7835106965144692852928a626ec8f681e50b2216cc0f485b50392005c1e385c324aa34ac6668c3d18e2349c14f8607140126ee38d815b0922125c2714529882e1c4c0a989bb0a6e2f2c1e7852897a70d3c1a88bc58b3201840e44529882e05940a983b1178a032c66d8529017a251a4ddc41728a205840b2871302a60d3c3908351092e122c8cf84b5255a47b41d881e90b6a032c4dd8bd30d22348468c8d1509560fdc5184bd382a6105c0b280cb19d636b46c88d7917a602f425583f7133d2f2e6c2841728a205940a983b1074a2f2c6ba80cb19ca0fdc05e893e9a4b105ca2881610e361c4c0a9815b0e424b3c96a84930a6e138c25a92ad28a636e46d48d751b0a12ac1fb8b4f084a2d4469285af16a534961a783511a4a07a48f64db987d20f3c6054d259b721a446925453869e0d441e183c50aa6005c0e454518e4a05941a7835108260e5c1cc81c8a89f15dc96a544d87fa460aa25d331033151261a683510b8a4abc007820ea88f1e3441b864ea88b18c43335443869a0d3ca20c0eb0c7a09daa1fc5c30bc950f616c92b381ee4acc329543b95da091455854398c6609c2a1bc01d0201497617f85bb24b9326e1a7834b05ed2b7664d8add069e0d2c2da82f6a86b18c4a19c5750cd950b631886e70cdd50a62be942ca843013c1c8541f806e03dc8d58196995f18ac06c84489937326c56e8ca7869e0d2c2da92549943125464cc0e10201319624080f698631c4c39086a295bb0d341a78ca118ca2b7464c827123ae21ac3198ca71862216c657541d833250663298c95906e1e3256ecca118ca0d3c1a5941d069e50841a58add14e20d4464a4ca1a8420d3c1a8834b283e50bc64c819f1942508465792a3186250a401c8489283218a491254318efe03daa17c34d069e09c4137854d00221f2aa0cd41905163262a0fd41f15ba29c464acc95154d50861a7834b05e65082a16c041070950ae3148652a8530d341a780cf01a209bc64c54278c624a12a10d4210696326ca12c9c705ae27d2a11c34f06960bcaa10d41919325084632941f195e0a2c9518c30a843506464c834f0696507613d941ca83f506464c834f06964b44618827d283b0bcc64d4c95847e3252a0dc03f0b061f2aa0cc34d069e09c4137886b0a9a18cc0088c310f9632bc14f8c64a77717ac9dd485f8652217a1a2c3450d521e1297cc73902da094497c54178316062411b541588b612e231bc63b0c6d1b4635486d0a8273d4c87c829f1f854e7e01292ab273d504601b8190a81f19743329262a81b08e411d8205036a1592a05d19f02a21feaa04c7530ef203da9afc09f26bd4c4e3fd8413077e4c4aa03c82b0fa614ac0a084d2a80b00b40ee856f052a500e03691c9032d500609386bd09c54ffe39e86610d454ff63a386a2a7f702840518024a7f314349fbc74725c54fd619a926ea7e71a2416653f186720da29f7c17927db0bc49f353eb8c1220f438453e98ae20dfa9f3c74923ed4f968c984b6a7c71794111514f821e12e2891c117026903a692d887122460fc48a740e581d203940b453e1889a12c29efc1770a1a14ca4ddd3df137610644d253df884e10745b053dd8e621a9c27a933aa7b70d3408d8168a7b3140c29b5383815e17d49c153d782360c729eac6010162104a95cd2b90c994f4e09680dc8faf21ac8b647cf8f9e1f5a9b6c33726d94bce0b892f297232e444dd8425137d4f4608d92749723109c2148b90a79f18cc336537782364dda0ddc0ad037608ea9e6c44d09694f2e2bd8668a79301340d753ab8c024eaa9e3c23502be0b329e2c74f0a694f0e3a791daa7830ce491e53bf907a18229dec6a70da14eee124860ea7730a2471753b78baa4ac29dac32d24794ece08382c4a763045c07e81368cf3096c8f04105820a19e2435c0df04dd1f1e08784b68cf3146c1a2867904b60ad43e3886aa5631cbc95853afa55608ea9d6c37b06f213829d5c0b104754ea6385870f274f13949d2c1590ff52c7635486a716394e8e17591f727431c34387939aa73f080c11c539d82b213929ccc1b1046e08d438e9398a73706c411d939982be0b2a9cbc1a305a63ff29a0c32d26814b6e05892daa72b002c3d04075827a45cc09d807501894cfe0bb933e80eb00f403a9372a72705dc29c53918d764e3e104831ca6bb0d349ae538d807a4a6c012538b807a4a6c03f5389823a140c09d52ef82e24bba9c3c0df0201480603e9200a3fb47f483953858a96156c336537b840e4dea9c1c3990825206e40d8824a7031f4c2695331a6620dfa986c74126194dfe0a8919ea68b1cfc2f091c6a6834d141008369029a05449a0537d8e2e4c7a9bdc26700494de6039811701ba04d297ac74125e9046608b811900e54dd6052817326e94dde100926ea6eb01f40615373822e046401253718ba6088a919c17924654dbe08e813aa6db046c9374139822e03f409c536b8e1a1c5437a510d877244329b4ceaf1d4a0f54754536783ca4b429b2c3d920ed4d8e3418726a6c30ee49afc5ef07f14d7635b831b0c6f18dc393535b82ea4d663a68368a6af05d49365355a45e20a441e860ca6a71c3c11d534382364d0a9a8d35107de) (q (ReplayFast.packedGroup 6 0x170c1e34d1d808e01047088e5501a6009c007800d075a0e947328e5708de12ac1e98e5d0b860f1c1e483f527aa132c68e84470b0e14ec2c488111c3a1e44a2c81c49cab01040238027075a0e9472a8e6b07d6399272ac0d30c4e11dca16817f285e3954255844910221e44426542f853e11dc0698c64a85b383c1f58e0aa7d705fc42653318b9e0f2293cc33f0445489608e8512a35b0474273514f8572071a68ec38b1b22111a664c2b904e531968d692d2982f1a2c8a74bfd807606625f4c033005a37323cac1ad04aa1ebc3cb41fb8ae200ec5f981fb050209ec5fe8bf90266306c23c87952661262e2b8803b03291e561a7834b03960bca238c1cd032907ee5f4879517fa04cc60d8471131611e40fd447198361c6c0ad83b709ca509c60b847119911e562b8803b03321e1c3cd80cd0f2a07e4632898b08f211ac60d8c170c621e0c8e44c6585fe4944605847908d6306c60b8631189313549424c43854e2fe25ecc03b27d11e5624a849b182e306c31580d907aa099417f898a81032f7c3ca808108ce2a9c5f98d1d17b12fa623381f88f2b02045ef8aa70f292b8e8d681988f2b33d462182a918ca0a1c01b819101a2119c8d640818102300a130c56f0c52065c13181ab819a1e1a0d2c1a50f0e065c29f853b04c61e540d541a58f260334624408197be2f642408aa717e606945f480d1050e15c401d836d05520d341a7835115be2b8c55682610346065c3c38791010147261eb8c20834b0344143848105520d341a7835115be2b8c0d28aac9a3b0a1c0fcc5710076512a0d2c1f90ae200ec1b681810346069468e41fb8ae200ec1b681fa9b5b0a9c6934d7581b235d20fdc19903f61e1a6bac62b08951e0e373857b0cdd07ee1548181069a0d3c1a88adf15c62ab413081fa834f054c0ad813481030aa40c0834d06a2069c0d287830ea616e4040820e9ad300241324d598af650b2690c69f05ed33262668afc991f13541e24c8781a200e49124c49835630b62a28262954f30b45538bde974b074c5d24aa7a8a2309c1a6834f04de09c42ad8351003a083c31280cf17a631241548c8717b2300c5f48bed044e122401c8297069e0d441a58aa7287a2aaa643cbf903de50ba636c79303593126636856d180530b612c8c2d0ae215bca2d4c2d98da30b45e98bd92886305c01d8c49055207345f64c7586fe4b5c2244c6da8a2309a624c29f1892065a61cc01d04dd30b65e9944304b20aa46ac8c43006e30e46168c49032e31960e68cd2989311dc06991ac98730a7ca2d4c2d84b2516a5e9c34d069e21aa0fdc1a703f6151a5d2c22706aa094a5cec4731a412e662ad827095bb2b74017802918052b765de80351739262e5f49457181514a6124825113c50d068e49410860318c493942a995ba0d3c1a8852923da07940f58d1528ee2e945e982a9007600bc5d542a9869e0d448f681eb03ca30b4647880d18da30e463a8c6906aa2eac5cc834d02ca0d040a9834f06a20d2c061947d17be261c4b4898b055216cc2da830107e20f9493c89970e6617ac9f54c3982662f7c1f78c8a985b0d3c1a885910392012c8f681cb03d615c4616827b28ba2ecc6648d7517e530b62b8834f06a247b40e581970f1e1fac1a783510b22072400c800d28ca04025e9cba528ee34541a7835123da072c0f581e517a6351c63c8bbd1ad200b44068cf504f6321c0c84ba5a8ee34541a783510b22072402591ed039607ac0f28ba518f22ef4621802d052601b43b1878903212e961a7835123da07ac2c881c90032012c0e58bd3185a15c401d8c65174a312461c8197190f1e3c63fc76928bd30e613d945d1871319601d85710526065c3c7877f0ed2120407b80d101a631940368bb298cb0d341a7944304ee18cc6d64c2d869e0d448f681eb039607945e98c7f175630b4017945f0ece1df46438c6504fa51746364c8781a2034c6369443190d51de68a834f06a216440e4804b23da072c0f581e517a651dca41856d290a31fc5d58c2d005e1224a2f94878fca0dfaa42c56d00760a540cb878f0fd61da40368ba509120dfaa41cc79177a310c2b78295005a065c3c7877f10b603c46ac80d1288633d2a3bcd15069e0d442c881c923da072c0f581e528ee31e42b78bbd005a0a540cb878f0ed2334c02594691805520604180851982515c6a6547d98d202dc5ef5477869e0d442c881c90032012c00691ed039607ac0f2947728f951fe01d9331a6620652a3dc02f28f551f62b6947918d22eac5ef802f016e51ee1bf87e500d551e62b6829528c300eca30547788ce0402a3ac223043217141074d15869e0d448f681e91a1e0d3c1a891ed03d207ac5db81e518e200ec0e58bd30ae206543c787691a2951ce3b5806c9a2b34546668bf9009e51a2a38c5530bc951be2ad85e4a77709249dd87a510dd51b61288249157d50962bd86e70ccd29c6a128a70a56f122495b546b806e0774a015469816e01aaa33c55b0cd15196233837ea8c7003400c8100a8c34cc40cb545f809e01b2a2ec34d069e0d44138826f0aaa00640e4545b869a0d3c6b4943919e951660e58194a8af0d341a894558b9e024410745298aee14a2a29c1e1243934763a98787032d14a656e8529075a3472a28c34d069e50e26dcc3910a8a11226d4c4491b231d6c3fa4d1d869e0d448f6834f069607a42da92551a39) (ReplayFast.packedGroup 6 0xf8c1f58e86aa233f4c1f88e8a830b02140c2550f8862180aa86c14d02b2030a8a8d13b22a20f6478352318c0648c41e3550b82e604d2a69c17301854e0606894d28eb31cc49c04185830a1d62632c03318c94e7ea0b939ea81b498ca06439d8d060e720fdcaa703f519362b3864ca4ff076c93f426185120982571c03315c54eee2f593baa8d70a4ca35532382da4c8a8ecc28b23b1542623f94fea9d7162ca7551858be64612a83c0330329530601b94c0a6c3027c9b0534386664d0a996c11526594c960b793249ab312346ac55058e9a47daa74c10b29d138162338e048eeb17d43ba4be980762fa2a0ac68328294dde19a9376a7b305dc9ec538982ee4e228b0c74122c11ec60c187b08fc31cec3f05427892a509a9c1c42f2705463e290918eaa0705340ac80c88b77020c2dd81fcaa0312041bf54ff8ada0dfaa7ec4d507910e762b18561232600941ce84b680eb05cc03a47c78d161f1aa7dc58b0b1a1c9a9f8c17527e10ad633b82b4a9f30ccc1008d1ca9ef140c99f54f5823a138aa79c1770a6553c614982971c2153be38e87170c7e17c2a76c157029e04daa75c5bf0ae61592a74c1b70595539e0b980a302d15396a728287053e431aa72cf8505123d12a71c1f1244d07ee0fd8c02a9c30aa40e881cd175d537e31b8274916314940538168915f22bc4588564a9bb05c452c5185a30a2962151c25b0545536e2e780910a120f227c0cf811fce0a7c8ab54d9867648caa6bc5f90ac9535638b87fa86871cec1a153c582fa4f129eec08f09b20f2221ec17b087a03229c0c4f50d4e4ef49ee886502824e02309c5e92481044e08981590c2538162378483090235b47028d5ca9a718a413154d1853e0a2c63754cfa95a01a2a66c8090891532e2558caea993034c0688d02a98f18c423254c58c6619a2a61c211047153061498196a45348a4637829919e548a6143828318ed21360bf884d24521ec2a5fc30d047152f620d8a8aa9771fdc3c754b98056517aa4dc5230a4a526a6bac5230a4a35d2a5bc299193d52d6069846f01ed52ce0f0819e992b32540cb4d73806e03da654c5230a4a32a49568d72a963148c2928d17255a3272a57d4af04f60a3467954af9a1a0a0467854ad8ed61fe2a01c04d280552ae28f8523295327fc25f89faa94f0ae413854a588da2dbaa51c1cb033d52862468e048c9b1b0c3264795844e1e528e7c04d239d510e24c9442a5131614944549f87ee0e3aa4ec03d250604026fec48f1bf9526e63392ad1901522e319849b0f05522628f8521092e5224a4554998dd619ba6bacca5255a352a3acc3711aea03643ac54978a46149465892ad1af9525602292ae9aeb13346ba54938c66524606f8274a91f0ae4406548d83da4bc25fec57117f9522e0aa815d259e04d2a44c6eb0a255216388815529070da4179438f80a216241c747598eb61d62a3ec36905f920863c08820a8ef15f496a54658ab61192a2ec5210a4a516604885cf0795512e3198274a887148429283c50786003c2a58384a87b109451b542f8a3e149451f8a2f083e290299dc251267550b629185211be9470606f91c0a6d347dc8c45351859609c2923d24701e54cee39c85e902da108c91fd23f06bd490639b842b248248ba982c73906b148fe91f87da90bf05c439d86a709de0ca442f92a9a66e1b3a93fc029016e30f661e8070a4230a9417c4e55844e06b2704c57f243937f629185211bf93816318927e9bfb038422f4df586f648426f7c57f25e137b614f81969bcb14842928de18b860f0a68ec6bd024e0c725d3c53b06fd2e8e39886a726752bf69a8936890cf39bc79a83d91e611dd621784128ee30534982467580a206b22f6c591229d151e2a38289051637722a3cde5053e38021c1c3810705133e3be877081f303e422588090ef10e2618682b904dd0e0e02080450eea37e40228041070637dc1d683eb1be10e0e2368627008e01040228ddd0ade0e0c0138011001e00346fe8de11c0a0e2426784cb0a8e0f1c0228041008e3774013800d1bc64b6c2f68787032a072c0e692c71bbd17b60208045101211141d284ab1bd9151e02280411a3a37ba267c3c91bde382437685e50a2610dc1e98df08713020c2dc85530ab617042e18def07ba37d43768389285a133c58143899bde189c2b7817f0882132c273812707121e1c72a819887130dcc3f788090a8e0ef422283f5071212a41d08dec899f0c842e986270ade05fc5d18ba706e62bf4267942d03321e1c3c6879b0a8e20dc0fe86530bda1cac33a92a910cd50b61448de523830ccc13a4afd86662bf472ac27505123792702c047043137f60238041008a37742b78383004e003c2e28dfd1bde0f1c1e484cb1c0a20443c88215238237a2702c6270896002470285c50ade0a6c0cc878f0f1a1dcc41b86550d7e17942178de3287a37c2704c3dd1be9381610a8de89bfb01040228d1d87a60eb46f847759caa3474023804110b6003c0138383285a1dd470483d3075a382a3bac4770c4e034c2e183c70792132c22588110f021dd4a178e050dda08542f28dfd085e020c6ff8e0b287b02ec04b542f853a46d2a16c041008e216c5d68383001e1104a16943d285e463c1e4542fa85e3832a1ece0d0b8650be1ee8e08a85b38341f483dd1c1638242e183c7085e179272ec555038d2b8e14c8ae29caf)))) (q (q (ReplayFast.packedGroup 6 0x2b2631e8ac8ac5f00dc6f5562d8ad2485a811c04f009a408ab15c3d107c641c2b14c5c90c05589e76883d321dd56f6ade8a2aac4b05c445a435f8e720d7aaded5bd144d588e39c860eab7b1304510460b8e72182a2f9c5f32b7a28fab10c2030439587e07584a4ac3b080408d833306391b4627a86d0ac37038431f5619ab8a57fab0bc3d921d5585672180b71da555ae27d852a95b71f543e68adb2ad5584e2e383ff078557ae39287230b92083caf5808902d1496e15a8adb828a0c224c3c19b044521c656d8251130d03a692d80e910e20fcc1f79124ac23140c97146d18e620c9499693010da1583e76580b71c7d58360c58187043155062d99540ac1701440d75541aa821c3c9f88528ac1317543684989829e14d24b3c98912cd581e2819308ac0b10745af560385323e12a36d46d2c062ca256dc987048a2b6ab01c245159958064c789a9048e25aaaffc5bf0bc957f67a6909b050e3efaafdc11b06660c6a560cac1133550ee2f185649573211c36549899312094455c4b13872a1f1a564c0eb08c52ad649b893d05be252a4c4cab51625261e59e824915910e4e028839292cf261c4b389889a4b34944a54ab584922ad28b4c50d267d2cc6447824711052ae61228ab892cf091c4b34acf959e259256cd43b04a209245554acf9306091c4bd4ac192ea091c4e049b9844e21324b6c9b922d225b24b7cac112dd26e64dc8249048a2cc2560cad904a257fa4dccac104a22b3a4b7c96f137145a64c8824713612b6659b824515a52b1eafd8ac71676091456c4ac7a2d22b1aafdd5fb137d14a6afe8529127a091c49a55ff84922b0aafeca29129209144f5496f92de091c4ca55fba2d22662accc71d2b32535aafcc0e1093d57de21f83b4abeb0e6403155f3829e0b2aabdc7170e3a55eaaf8d0f91ea60a7486855ef8af61792aa0c07d2a8157b6199821eaae7512cab955eb811a575a46ac29f11a957962ac855f0c055506aa087250e2e1c8c38e91b72bca031aaf4d0c705023faaaf3cfcb214e0a2488955e5aa8216fc218858b8b16180aaa0c0c70e1e4b9c2d9871d2a825494ae79527074e12daadaca5d2b6a295aae8c5d522bd55062d984312a81573eaf295d12b6a573aaf2d5d12b9e12fc511824713cd164e2c983a0abc70f647b94fbb9e320a2c7dd55e18c6609caaefc0a7081d3d261448f48abbb15c48e755db8146018aaecc04f239b00b48e651cb805a472c0c855bf80be56faaebc5c9041d549e0a79526aba3574452e55c58a925712aeac2832145574e86a8f4d0516426aae8ca2b048e27b2509ca1304b62872ae7ca57144e091c4f453e5ab224f92ad4c14f2b51573610e82230666083aaddc6332b75572e0c58187043957262b58c3cab8f1c5c38785050de9550639287170e461c3ca7d81ef0c06172410e4b21aa82109420d8b20ab8b152c30144578e2e1c742b0863f08ae0092adfc7250e2e1c8c38795beab87171c1e355c18c6649324abc4270832255a059c00d001e02ca187c0e7061e09baadfd27d039156f625f8a3cab77563425255b982b20c7aa9fc18b031a23eca9f88ecab6f567c46f55a7829e569aa8fc0a700fa547a55ec41f157956d625f8a4aab2f141cacb53c7831606240c693c6ab671ba43374e199c32076c7ca55b18312061c0fa55af8aaa156c30155ad829e14e2ad1c3dd26bd477639287170e461c742f891dd03160634ad155ab85920b1c08581c4ab53057c06555a782be0322ad1d5a30599113e22784b4ab4b05341b448578e6619142ea88570d25568e0ab831eab430e54258559f83120634163559da42646baacdc58b0b6d56661ca9580a9af17f4a6b5595821e565460b559788a653d2900c4392401565631e82ccab2706c4177955cab230dec1bb84b0ab1f043c16691af2b1b06341bd863d0ac9562e0a786faa7470bac9d1885583622152ac4c18b0312546aac3c6310cd95616375866aab070c341375581889e12c2abfc565089e46baabec00d0391559625b9565096155ee2738157097155e6321864513f155de3258a02aaeb0fac1f18ee4aae7484c25255718a124c22ab5c7bf2ad555be00e8019016555b609994e4aad71f341588227060d55a608782cca9cb53947f58f1505163edaab3c173116155960848462aac7055c16651e58e7647943f04851908e214261ec02d187955868c1917ba2f63b4476283d71d910e4e2c48392aabf049c08f8462aabb043c165555b8076065a636cc6d0f0d19d62c486748a8f063c2a38df9050e38daaacc0370329555e27493c4aaab0a2475f5553a55a017411a555195ee260c2108b0caa9f252c49b82d5127155365008a5d05aa283aaa5c95f12ae552620f895caa8f2a3420c8a9eaa8b017c0e34dfb83be074c6fd4fe39fb23a3c1ec8fe2aa87544c7ec83e51d1d54dea9b8a5caa832cdc20c8b22aa7f049c18f553d80c20712a9dc3ed1d0d54e64d18419137154de52b84c11481015602b8055059954d67f5827f1f6d54ce3b487a0aa630be415f8168835b1ed40d6552f8f321fdc8e8552d8fc654ae3aa8390aa5302f4a3d53bf8056381a918c3ff230648c242bd3bf10ad549e0af80c2aa4b05e48fb55239c8202dc76855218a1a10faa8fc431019554761ff9182aa37029411a5519a77e20a2a8bca2914020b7c52e5515aa2a3f441ef8e86aa2b0fc41eb8e88aa27) (ReplayFast.packedGroup 6 0x4ce41ad4ad1872a2b42585c4170e1a4c2a579c417261926de28c851b082e26dc5798b0b261a2dfa585c417136e146c28c8af318c24c2c3a38b7d0c864f7c5b44af3882e26dc630851d0a322c2c1ca8b1516862d6c5ae864b15e52d6e20b930d136d142e3a0850a962b105c9ef89b696174f7c28e85191616053c0a884b70e3a104c5194b0ba63a467c386870f0e8212dcb388ad18a3a14645ad8b42936f145c28c891f0a3a2d5c28d8b7b06f65a7420b96b30f8e4f5458a8ad116162dc42289599081a104c0af80a7011602bcb4789b7079200940e484290b860e045c585b31536068c65183e319552c2e28b85190a3a2d5c20b96b327aa2b4428d8b7b0f8e2c54b4e8c6108ce2c2c5c58429136e577c05384130e3a171c25b83c92b5256fc007807d070a2a6c0d1847f19452c2e28e85190a2e2d5c28d8b7b0bea59d45c6864716155b6e206840f0e3a5b660af84b8adaf146c28b8b810a36145c20b95df085226ba9cec40d081e1c5c9ce53a589be138438b93a4ad8b147428d96c4adab269c2148b6c96b7147428c8b5aada70f446b256d187ca0f34606557baaf61032b67c6b50d721592b66c1eb01955b2e4d796c988522e02b63c0a708255b165a08b530c862d524dac9b50c8626cab61c71d080a12e2b60c5d51ac95afe2c686830ac95af639f862296b72d6c3218b5c96c7190c5b156bb88f6357ab5cc0af00495ade3a3853098af120c62b56b58b861592043c51d0a32021c2de83bcad67147428c851b0a2e2dec1ca8b568013002404b569d8aee5a72b58c50329e55a76b4e85731aca0fac60256afad4a1fa2b56c48f250931262478c48ad534b5c1bf569d87ca0f8c2b98c22ad37146428d8627088936be236844498c33184b4d8d6a98c35a74630857718525aa46d796ab8a36145c23784c52d46202440956a987d60f4c1f48dbf1b2636ec2e1848b29fa003c1c256a7902e1fd2b52c81709895a8e28c851b01a6111ab50c57707095a7e027838cad3b30a4b4d8d6b07d60fa46df94771b755a6e1f28c28ad331d0c1b244718ae211c2b4bc02900d55a5639b852aad2710ac2118af4a3cb05c48f2546f8af651bc9245691869e1a0439342b78ce61c7415b81a104754c9e2ed9326a663024499845a58b4a166c2b2516ba2d60722b46d68d053e0a247a14ebd9d1a0a2475e568f8d0e12dab46cf1305163ed2b45c63704e150762b7941c815b02b40e355778c8655dab44d1832d060f1ab43c6390c6a1c9ab42c6830e4e18e425c5683815208e2b40c62f0c5a1c9ab3fc69f2b0959f62c1866eacf71a9c27986caa5b303f407f92aa8f9f0b4412d87e10f9e0c1a04fc09f25b121be2f781a310dd59e633e867b0ac950ee2ee943aacef17a4211860e8a17142c29856758cfe59ce1ca92532ce3057c209566f8e925492b36c59f0b52480a736c73d0ddd2a0e736828b1d05041633f84b680e30b44082406f80e20004037443d814a10f2536c747085a14c2533ca6714da257c1228a82ac03425c23c9078a8db51b4b004acf95b22b3a533ca6704a2091c4a74a6794ce09244aa566b8e8e14d2551d417004a4aac02b823a950b2a144b082511545531e0c4823ca35705b4b2047a5894e531c250435d82da0d72115c5eb0c1e1e94115485190a21b32078d1ab01e159a619c922caccf172c1e156658a221bda9a4c59d2691598eace91b8acc31c5c3858622a63b1d1c8cf40fb8e724c741ac40f581f6000c07a49bb8ae6154c2e092210b6d05fe0bf81d1009a26ec0c8565f83b655c2b2ec3b90bd21cb42ea84f50d4e182442087d3100e134c0a3c14707f1283616b8a0c958708bcb2a4abd84862af2535cac314d558b624481f8aa0300aca8055978ba658b2227c683089d564e3409592ab2b1a2caca55818d0656021fdc5ef07f554260179508aae315aca83555d8d6a565aa9ec6b12ae15056345955ca7a31664a9e4337821250520f1c33727a100fe01f81e2a863034ca18565b87d60f4476451efa3de3bd677a83e307d60f4476d5659acb2596c1f183eb1d89596e76583f121b5596687b90e107ca3b4229bc17b0a6d595e1f783e11d9558d61f083cf20e12476b1a847f09023cf248bc91d124a110c48b4fff8b8e0f0a77acef507a60f948924ef59dc60f3477a4f879f4e07e48394f6f9ffe3dbc240846b1f0d592eb258b72acab015c2ca56538e2e1c7425c815709c53bbe1ea8eee9d133a2c1e68e88aa8f0fa41f79072a97b551c21294bc959b08fc1268acc959708fc56556518876031ab27c2e314b1593621c80c68c170294061435f8c160d7ab25ca4115a712ec5254ac3958608fc1268ad2a5bf1cdc96f860eac93172410f4a8189164a22535ca6b1501591e4ec89cd048e2712b22c9db097e274ab1fd63f06bd546639b95190a55590e8c289d0908715e4acd460b9086182ab20d2fb2c7f210cb1151a1a342395ab1eca6914fe091c54a5533aa6601aab1dcf4f1eb611cc7aa4e1383ba384ab1cc0d308ea4a62b1bc56f213116562ca81c49f4b0f5c7d24e67805e49c2726ce4d091211d487e4e4da1c611dc86e4df39c9a37ac6f984731bf13936726848908ea399a726ce5308ee3932b1ad07909063cc232ac6270ca92cde12189e295872cdc1218ac294d72a7c1238a6aac6758cc89d846d226558ce235847f22b94096027804d204958c601c848924e1)) (q (ReplayFast.packedGroup 6 0x57c20483c115e65a3c2488b5b16dd10265b485170a32101c48f89210b360f0420b89b508125b6c206863129ad10261ca859a880f166c20b8407072a4e72203c59b16d2102c1e085150a2e13740ac81650812101cb4084b90e2a1a1c271844d122a35c226ec59b082e137438b8b5489bb105c2cd8b8506f22da420583c10a2a145c35883950826594c22684dd122a2e1c9c646b18c62138c0ab815b2d865a022cdcb6908160f0428c851b0a2e105c5bd891b12322dac97e859b17061974358866529ae4e9c1df856516a60e5c2094b538a2e146c5b4891b1232102c5b583c10b362e0c332865d0a322dec20b92fd0d62535c9d383bf0aca14540b294fa8b372da428d85170b362e0435f92fd08162dac28c8b7b0782105c21489af014e2e6c9d2849116a52e6e5b4840b0a2e146c5b592fd0b3659cc5c085d52b7e1afc48c891b0a322dec1e08515077e1014af78b6f17361604b408564ace7145c28d8b81085226bc05386bf0a322dec1e084172bbe104c1df87172bde2dbc24894f4ab7f145c28d84170bfa10a44d783972d8d166e97e840b16d2145c28d8b6b0a322dec1e0891b123215d4aae811d271a1afc2cd8668ab530bb41b2538dad9e15941df84e4a6530544a8252fd88162da428b851b16d614642838b7a96d32d0c97e840b0a362da45b6842925ce269a5b4c417078217d428d840b25fa14645b493290a021454ad4938d2d0156a62ba85af0ccd4bf620b919f029e054497e54a5891a2e229e6c4d517114e360a9919e98c318bc31894f4971b19ac1e04b0b824e1af418d440b9616102c28d8517149110466d584751ac9102e20b841102a2057c2058c61233e146428b8b8d269719fc9294c618822057c23383c10d1a15d49a592528817104420584b918c2105c257840d09aa1a1c33f81650a2a0f04b408467078235c42a8866c9ae30de41e08417170e2dfa630c40b082e104425c8af3095f1c542578ad0897305940af8515082e1c9c1ca84b909b61032205c41102be1c7420584b6970f2d6c2c08b6f970e2dba62bc95d08522a7a5b7cd5f07c636d25a9c4170ff62dbc4da85f52bfe2d4a5c3c3e107ce35925c2c5fd073e104a208c3c1082e10445c28b870c622e261ca8af2970f1c7423383952ac92e1620b8b5496b70de42bd96b48823105c2088b55872a104a4dbc161096917e66b2846b08f236ac26a8db488230f042ba83c1082e26dc318871d2b2217e42fe84110ac926d61e0857b0b0226d25a9cd8d079a35924dbc71d15e612d42028b5a8823105c985851711690f061e08417261610441e089b718c2147420b870d0e161d2c5a98b55170a14cc0a6814f02f6139425b8b87074a4ce25c3cb47133b10a44ce4b85936e140c1e04b6f87a20f8c6a74b5589fe4f340a7853296a710444d9c41708ab1c3c386967288a715542ac839f16fd10461e089b72d3a318428e851b082e114c22a870f0e8e1d2c3a08b5317122e1421485d5136605ec208853309aa50fc27f94a51b55115620b83c1136e318428e851b0a624b9428084ff08aa5b144cf84290b5e2d4222ac3c1136e105c29884ff25ca114c28d845516de269c21485af16d911561e08417233e05444db85310a025a74630845526721fec2fc85f50bca26d6b6896d31a9d115662b83a5081d114e1e089b72d3a318428e851b082e11544da864308a614c48cf850102a22d545c387fa88a731844da864308aa0f044db969d0a3a146c3a5874116aa114c2088b8798ae4ce24dac3c1136e105c4da84ff29e526d64db83c1082e146c985874b16da10a44d3817b0a0614ca22ac68d078226dc630851b082e1c3c29892e50a0213fcb6285f52daa114e3468643136a10a45c343c1936e31846558d710782114c1ca93390a36145c583851b0a2e192ca9e8b8288a7105c6558c61136e35c41e09339081a103c38e85f502be494cb6b43c19ae232ac4db851b0a2e0f0422a839508a62daa22ac3c11956146c28b841715e62dac4db8d7108a7141c24f43c19ae232ac4db969d0a2a146c28b841706f656a41da95bf12322dac22a845329ae103420983c109ba13540a88165271a129aad4c37b195626dcb4e851b0a2e105c1ca839712322dacb67845329ae15941df87fb02b2141c2724d71995626dcb4e851b0a2e105c1ba95a91ae25a941ca839912322dac22a845307020094a6b83c101561feab52c3750a36145cadf891916d6115422983810916535c9ce841307825ae2adfc459089a24545bf4d718a36145cad48c6107620e9428e95bf10165a6c5e38d71009e0e34b38d6a50fe956fe28d85172b52205426255a9ab523184b4e89b71956315c1ba8417074a1034aef840f0e3a56fc0af9253195617d428d85172d9156fe28d8517111a26bc1ca845916fd56a6630969d136e32ac62b84172b524b549d24c5788ce0e14022847b18ae1354ad4c48308da314aaccc045070904860908024a9ab147451a533988fe11ec2368d5f09aa356a655c51d0a2e28d25bfd4d7081a104c1df815f2d1e15925adc15702be53542734ad182b2101c27349b78a3a146428d8517082e26dc5688b7b16ae5acc579c4b30962057c38e841295a3146428d8ad115e62df43a38b0a95e7146c28c8af315a22dfc630864316d22d0e20b93de9617105c9854ad195e6105c4db8c61161612d4258814f0a664c742868ad0962b) (q (ReplayFast.packedGroup 6 0xcfc37a42b394b206840d88a1104b60c8ca6e873b230e1f3c1ad86ff0fb21f0c1595355a4aa4792204c17508114c4e3a5930aa5fb129ca7e84a4821f043c34591b9059a06c417e52b38c4e034c95952c9892e496e2c0838481f3034c57182990a7e03e28cdd19b14ae106c51a519b883250f25d5c2a917560754634481b85fa0b2a269c52b1036134a86cc74d06c93f4619d96989e070a2c7d74e4d8e5a5822709d4e3043936de3a695249ae335c45218d9f8e924fc26c4c5490aaa19ba6bfc42b26a935c619c923d02ea0ce49ac9235148a35c44a0922d0e160d8c6bf82eb13f228243df8a17023645d49eb81350412037c33881010a9a066c9f14d7f82ea0ce49ac8a411ae225046bf89e506c648b491a89d104861a3452289f90cd655e417c906f064e285c08d9175026a099c0808043170e088a6bfc175246e0ecc3054d7182ea0ce49ac8a410d1a48d45228d712682285c6bf89d1049e27e43359579064e41ba6bfd3a3141227e43dfc3270f7d35c60ba833926b229044f282490bd628fc91a8a451ac713ec9204d618e9256a26a9c80326c135360e781d11c45351e7098ffc9a631c5c391870f29f647ca687ce4d2c7533d62a9855b04ea56aa63ccfa718f23a02669d0791d660f948474cc187d20f9c7714c9598f24b247f04c7987a60f947e84c6d8e3a59541654c1f8b860f220fdc1fb17bd300e1f283d91afd2ef65de8ec51d960f347644bbd977a436c1e990d8977b0f94b0b4b5587c62d525cdcb692b952e360c7968d21720a1c7ba4b8987ca0fc47f44b878ae62dfc2f24b85948a12f4527475987721d625bfc5530a9616da5bec5570a9e16da5b7c5590aa216da5b4c55f0aa2179256ec55d0a9e1792559c18b298d24568d7918a8f431f1c9e8941487531a041644371a6e604d20d6c181009a50220bfcc03035a05fc66982a9043a0dc40ea94e317790dc60d68cc102fe358c6698b690b761e843b482a906e22ef456e804d28d10dc60d68cc102fe358c6698b690b761e748cd82a90cea2dba0d6c351069a51546a6817f1ac60f7c601417f835a0c84669815302b605fc1098cc116d20dc467a8bd302690dc619082a9069a054c0ad834f06a20bfc55982a71a1e097e0f781a5a54604d20bfc1ad19a631e40bf8c03034a0a6c140945a834b31e401982a9039a06443c7877318f200cc1a8834d16d251546a68085012e0f4c05b8d5307662ef20bfcc79035a0d341a88915198251542e28d4d041e300c1b88085180600cc00e8cd30552073412f8cf5050205fc0c881a50f0e001c3c981a884bf0d341a7826e82ff300c669834d06a20a0455482a9039a00cc14081910f0e1e4c33a8d4704be05fc5de83a90f1e1dcc04b4915864207dc10c41ad99a60aa4698821519822da40d68bbd009a075410b8c0315ba245463c41ad99a634c410a82a9042e300c63c9481006606b21d4c0bb0752354a0d6c1ad00a22dbe1d58d46835b33041548b69039a06b25b4c2a9044e33025aac37d234a0f941f08f0296a70374568c03d0201291e0b689469467060c4dac0830ea526ce60f89b31b120f646b083d3075a367a4d9cde51b6e0fac1f88d9f075a3582490c56f192a195248dc627089524662be943e922b020c0d6c9150a7a14ec0d681fc922b0654427878710e7150c3cd81fc909f31b40ca47bf85aa096c33b86a90e5619143df884f0d251efe3df87cd24b51ac627988728cc7053c8fb45f98cfe12c22cdc6630cb6159225cc3510bfe1c9a257c17302750f066e48ddb051237121cbc41707825ac428c851d072e28ca092c7410a0214c2090c1250241102619c9358880f156c33743c18a3a145c51a8397880e26cc2fc851b0b36145c48c891b095e1024203870f0782105c1cb84b9170210a44d780a7262512e63a2873f0ccd0e5e28d85170b3617e448c891b095e10242038417072e4ea41df85652b7e2e0439f84070b36146c28b83970bf2102448c891b095e105c9d483bf0aca56fc5c087450cd20f021cbc5f90a36166c28b8919123612bc20484070e1e1c2c1e08417091a12e41df85650b36101c387851b0a2e105c1cb8413014e1674b6545f9895e0f042c0857b16de141c2cd851b0a2e101c1e0857b0b0212bc5b786df170626d45b585f90baa2e043a291848b3712bc20387410e961c2c1e084170b3613fc9d48533077e0534af784e309222dba2cdc4070e821d1c5c644dd82f20d8a257c4070a32146c28b8417095e11545bd44af878215d42038741095e1a3420483c11686199a257c407095e146428d851716f61d1c5be44af9366101a205c17b0a65102620584090a361464523440b878218c4203870b29ea141c20383c10dbe1c2c20484af08161d1433544b9881a2b443fd440b8a36145c5c08b8316d618c42a6855b244a17942ea840b09cd12be20383c10dbe1d1c335440b8bf236ac967846f18b5102620383c10c621c3c3868417072a5b6420944078782105c2cd84090c62101c1ca96da88130f042ba840a880f105c2048407279a166a205c4170b36102425c8b690816145428b84af122a11345c444b986f60de41bb957a895f535c2298b7f2d9e15941df87fb02ca12bc3934409880e166c5b4840b0782146428b8417294a2dc2203c59b072a166c1e08417080e18c45794407882e14645b48517080e248448f859b08162dc4b4e94d70826) (ReplayFast.packedGroup 6 0xfd426590b309560e343fa875b1b5e1f7c1f883eb21620ecc71883a7215a0f7c85783f3216a31842e7809129fa42cc0188f4323060fd402784ab071a1fe43c8842f15e6547485c84d325a2402450d8fb4806311bc0184c618fbe0fc481d8c61209536be3138dae98c31f7c1f883eb21620e9c85683b31c62013c01480b700d21f7c1f883eb21620ecc71880b7010600a46304c8f83aa3196a9981b498c31d943b780968fb340240da87d9012240ea269c17f19f242e426991a9253d1f668e8838f09560fd464790b28f5b075c036479d891a1f6212ac79d0f5a0952579c5cb09ae0f22571d33125b60f12529c0170789293604584010789286e0e89570933752b4a2f482f89ae599a40ec1c723da016c11c47df8fbe0fac1f983ad218a513c7a2480587ea132c1e147df87d61f7c1d6882e8fbf201423383eb1336122c40e87df0063034c018804f095629342a2839114361fe2526c0d3006212ac2248a1b102120be1d290ba900b201400896a0900b266c417928907d620141d68fb7218615ac069885b15c6319486390a7052659fc84f4a1b8f0203ca402c99b100a0fac1ef8a1a93370fac1f9899a905f20141f583df07e611bc417899b143713ac1d690be93370eb4862482f87d620761d690c2900b0fac1ef83f30ab615341c2800f100a11bc1d690c5217e53f486148058a9a0e14007855b07d60f7c1f983ad218a42fc1d294fd078e42ec8618af3095628f23efc3b1075a38ca3ecc63109d7135423144d38aea15dc85c443d85120a6c14f8f40880f101c14382992155101e7b482811e950c2e2a58406861309444bf42b38566258c1288a8685670934127899a8563493c33441e7892e56120dac2270b75050e2b9861d0bc9044e26a942680e30cec1b4403f83ce050c089803f246628ac9908a1b00e20c8c50140718226050c1588a5d007e48cc5159321143622f445f80710bc6029411c85c5047609344ed81b50aca06c450881f706a2280c17b92550566096c686909b0e8218da089c2b114ba00fc4a582510fb101c61588a5d007e050c0898071129609441278a2b13b63f4419d836902a24d1a038c0710562297401f88bf117a02940f39233145609344ed940d033a088a0f3c33f007d044e1588a5d007e050c08940718562297401f814300e2044e3a1874114560944126894b13b60294990823b022608e2038c03f0d5a0ac452e814306a2079c4a5825114560cec1b480710de1079e1a88143007e1ab41588a5d014a08ec11c81f7061610f4378830913b6079c515932114360324501817b056510f62a6968102aa5b3494f430b86a2050c01f86ad060e105c21c8a590616197419ed18514850c2e0a180a504760ac452e803f0de21bbc190830909d2276c0d881e726aa28aa184c24d067628aa183c52326c50ac60f385b313b600fc9a28a2b049610ec4a541e7a46a00fa038c1552d0100fe038894b007e28ac12589db04a216cc52e411383ee286c1598a0280e301c420b931480e329840388a5909f600fc515811329ba1cbc29591e5104620943e688470286029411c81f72642286c35483070d9e09fc501411382860c949908a1a807f298403882b11296044c01f86a9061100fe5308a590286029411c81f704760d449908a1b14060c9c0bc872f117e102419c966924d2534c52e83630e22105c0f384fb05f25a5415f814102d20c2c08e81170f9a294c01f885d26e24ef2089c2b11296280c0a180a5047605e4530835110461f3419e9321067259a4a698a1b06c61c44193811303ce54c219ec6a50d52134a184d34114350ac653082b12682286c354814308120ce49338a5d059e280c127832713b64e8c508814584b60512158ca6100e229642048a5d04ef13ec9174145904e208c3e187cd06120c1c0a281f70562068411b40778c6e09da038c071129601dc9c98a5c80ef09449e08a2a80e3147c0a18351117e22f4052817b047210f452e8071247a28ac12689db04064de4a69407194c20ce451587310286029411c823b02f60d4445f88bd049a276c0d981b12642080c5088a1b086a182c3548a3900ee17a49048a0300e229320a1c14314560ce419e41438286298419f833c828717dc52e814314b2180451c85d50e2e1c3cb0e8a1b2c2213aa3e7c54d0bc90d6e12884232c810cf63008a390bee29740a18a59067a28ac1ad8a610e2e587450d85d5271213ae3688a5286b70cf4515814314b2180451c87170e1e22fc45e850f261a1bd4379940f0af6290c9318c610c66078c5018a1b0646294cb0984f122190cf60a1923d14b1050e0a18a6106b613ec19e435b8f9e149c387832106b64fc4515433d8bee29743008a39083e1cdc387833d0a5620bc3ef84eb07f228aa275c14314c21f3c2fb8a5d0e2e4bec19284d3ac3a286a1fcc70f27e10cf60b892b51455050e3e785f714ba180451c841f0bce0cf427581430ba64b7c0b78171129648cc515414389d60cf42fb8a5d0c0228e420f87370e1e179c8f88a5302864ddc50d414387721aac08a932d09a620740a1880507f113ae19e87170e1e22fc45e84e90dea1bcc2bd940f24c6290c63084eb14a50cf63e7852706420cf41ad8a2a8fb348d451547cf8e1e4fc451585f714ba09444a5824d26ea276a1adca590c0228e42fb8a5d083e179ca6e92ef2c82174c2fb8a5d0baa298438b870f09d2))))) (q (q (q (ReplayFast.packedGroup 6 0x144445648f5856e12fc2d788be9177088c10e832d041d226e39c82470c2105160a2889a8f8b1f1415b483386ea0ddc1bd88bb106623d41ef890f1dbd22ee1bb837b117644f41ec8f0109563baa487c4ab1db123d61ba837706f20dec88c483387e20f5c41948bb86ea0ddc1bd913309564472419c37706f20dec77384ab1de11f163e288bf0a1a4bd425488f511811f1625e890e856f45d441982b72d6a1f12419c83322ea5ad42b0854f06ea0dec97a8add1176230428685d5115a199cb194833a2ea5ad448982b70f8b22dc16cc4c1117d0ade1bb95910e3a0de41bd84b302be10540ab871509ce49ac1a381030ce65ad427488b7115a22fc45988ab2cf61cd428884190772230435394070f8a20cc2f7889b028a0b6415b491386ee0decad684b2921f14344564907a22a11ac88548f5a81205dcb61837506f614e42168add122e241c48989250baa23d4b19490786ea0dec1dc8907121e110c2ea8f0107b244ca48bc37506f20dec89e85d5122e3bc41f89120a27b0ddc1bc837b229a12ac89e555b915a12ec45b5119a24212ac88c526b86ee0dec60b88a2a4a307440e68e20a38b1a7c33451ad8d4e1cc436751758ac2153c2ae8557115d2df60ee90be963b0574393479f8ae2556a132c681058d036606c82ff04ca1e7c928492f82360c5a495c28d17f923d62b0854f11d719a49fc866e91d31d241b248dd83ca071a46dc4a511b31bac25048d7a38a0dfa469c7150e161a8a467c5892c15231638a86f090ef04cc2524145828a05cc30583b326290516b5c88a916fa13a443b88dd0812051446988d90bd2233c462824f2782490446b48cf90ee051446c817509d248d49f688db140619dc39696b911a617a428e93412782233c46b8345104648ba0a2c87709d20de41bd93c126824e9491a93f1059e1c2c3878749235a2304474892f125623d458e922f064e0512474c7bf1149239e1979174887b4e949f8874905f1101e21e840691bb22a45be887709d248d419c817526820da444f87492782102445b88dd2d92239a46ed22f104a211cb6488eb11ba23a4354832724d55b262b0854f0aba155c1bb837b182e22bcb62c4bf117d4b7e0b792dead4b05d49f6567b8a3a22aa782c33b24792df6454923516fa05d49f695a51e092df620493f10e922df2ad2c5610a9e0dd41bd8669093d3c1619c96a49d7b3af478243318e860cc4ad29274abdb0804af646438c8659eab61c50327595ae6300837706f202c420a56b58cfe5642b59c1f125a14eb608e93ac8df302c437c5175a2ea4ad2b52c023002a040409e51fb85da1a04164814f23f55a7621b94f6ad1b10942ea92deace7462c9d555158e9a0bf27f1d5151fc559a61b082fcaa270b8c5165511aa265442b33d0f91fd60a34889565d9fb6438c1498f74aca7594c14d8406aca7594c78d82851e19594e141829d1f7959165738aed16220c948f2563b8dc21b5c3935617ad0e118ab04c74b25c54af619992bcab7f48248f74d8b87e20f646c543138b9a0c4c1074d8587de0f646c255a989f613dc54b47dfad1a1f7aabfd57f14e5563e0bd931c9187232c4618247118d55fe53d824714c555ee2df85c10e4d55a64638879048a230aa99ca7312a209145315531938a092449952c3a5860da2a38c54928e151fe2b8947e87370e6ca6ec68b2b1d2ceea6e8b3aa79b4f34127824d12795476318866e96772bb459d8982a9eb29d4127897ea9bb53744bd824f14e55376126825112a12cf64e0824b1679531e126898ea94b498c2b285c50471520626089d0a7c74f8c4ec54678e1618faa30c5bf0b8a4bdaa2dc22f043950c69d595c328612a7e2a59466951b2a342108a9ea87b05443878238a863460c11b54098e8e4c2a9bcd379141d4f8e4a4824b14514f3649989cd04a227629d4c10920754e9e8f780910439197e32c865f0ac94e9619c9266a73b2c342138982a7270cb4a49538d82f6032250aca2d064e28529bcca0105a228a259dc24b14f52a165428b3b049e09344cc4b3b937e092c59d4b2993522ca454a5375a756460a594c24b16514dc6127825114fd4d8eb2289d6a6c3016403f5355a1ba11b48714f719eea11ec7b853478dd659f29a2c48108fe3e320f6c1ed28354cb61f58e96959b1a041664abf959a2afc1218b28a6434c84120823f131d4c8655f824b12d54bee26a84a489a7156c269524f82be08ea4b8c377073655fa430c861249e25c2961c1510475493e120823f132d25c64b8824b158948ce20e8a8aa413029c05083c688b70ddc1cd8109096a116c2b251f19d0a0f947e151878c622d6a510cd71144135a6237943083ff0bfc6b481fea21b076485fc57128c142ce37395eea15f17d42c950ada11e11fc839509b814a08ea81dc67f0969402620d965c9b5f4b0c07a4b8d8d1655a250dd051050e3cf23efcb8d1fb51f6626a8ac889a708148f1406f9b5e1f7c1f8806f1f6a412c2b587df07e2286c93f8e3080df1f7c1f8904b07e21f7c2698a1b1c6201bc3b0879b0ff2134c1f883eb0fbe42c41f990b507be42bc1d381e50fb242b2037c1cb00de02dc8254daf8fbe0fc450d8e310052134c0e583eb21621dac1d3945f2159318602687ac94370fc41f587df076642c248ac9152559134e1f883eb0fbe42c41f990b507be42bc1d983a71c6242b40278c610b9e02448c1933129fa) (ReplayFast.packedGroup 6 0x4dc62119548a6df07bc90e5355892a50d29a4c4b10f8e1a0c13940018002001c07b425584aa16ea6bcc03b03ba35e43cf532b81a6112a993c5590b22163c0318024820713d42f48102a633123c93b530389f65a3296cc33f02794aae02280e109260402954d52f119d4a1e318849124e549ae2c881890aea1a6c8d4968124c717342b25247805601b200ac0152949197e00a865ea47f0054a1d5223802a4eba269c01509a5166e00a859aa4070054b674453802a114a8fcc0152d7d048600a812086e300541b84aa3802a2a8a8f1c01525b1477600a9372a3a70054b3c51c5802a4caa8c9c0152691169600a85a4a32300549935175802a4dea08cc0150231454600a94d6a29b00548ee513d802a53ba03ac01500e944d600a94eaa2630054a075127802a4e7a890c01527f5447600a940ca23300549315115802a474a2f8c0150be143f600a91e2a1bb005491150a9802a47e2841c01524053ffe00a91909f9b00548c94073802a01ca012c0150049159600a85649eab13d42f485d50e5a1a9c08188650d952b8e8c18ae31ffe5a0a781d4a914053c06a81809295072a0c7484ef79e063e6a778c3392c191f1601b86290f893b6616b88a0963b056c58e4acd831a0624566495b8a9a3b62461c73112b51f0e23d87c2913717ac44d47098e12230a775c3212ca52d5620b8b549a9b07346a64d318e4a34c2238c03b08e121be120886e975753845d5483f806620fa773c74d238d291e0b88a46989f0e5c6274ce1872e33826aac3971aa936761cb8d9c99070e5c6414c13872e304a6d0c3971b4136061cb8d809b2f0e5c6cb4da5872e369276fc015044a026495544578ac6115a76cc5552b75354e05795f498f34b6caa9491f86ee3e3c7ce81d71bfd23562b1855123891d662e9960d0642235449688fd12161d6448f48d5ac1a158c010818700264cfc8b488eb02664abc231909310ce31e446a8cd2966302645988245049223fa598cb310131351e986888c9a7b42dc0378eb68f4f14242574709813208fc12188fe855f053c166414b8f521e9c0a582af0e11305e35286a70d5254fa594c74b23b52ace0c6818905de099248bc7bf11a1244e1cb8d3c9213589445348ef8fba201c9af43f9831a06241fc48e185e223a244cc17526dd0fe61768264813322640c4818b2a360262182c01f0abe0f1c27684fb124654f449842ad846a1c3c0a891f6855712b444440998132226448b8913165210fa04cc899055a0264ac48ab311de1084594888e8133226404c958910e9026644c8099114e0fe4a0b4099855a145c44c89170312062c39d8305121209446a392f3182e505c11a871d0bce02649e382ab11c1351e44c8305121209440c6818b209a0bfc81a4909965222e2182c899055a0c140c681890316505c90d82350e2e56e447948ef922e06240c5921b12190c1639d8917031a094418292ef25e6305c4778127121213bc0f18910982f1f6c41e825125c10c16190960c855b244c45a42ab868e06340c4818b04a21ce40b6904d206a4004181830505560ab49434b298312062c90d4ab39226226448b8b2915662232594c9131132245c215842312152b767db8fc304fa3c5255cd32525de2ace20f888491d7158c2a888ea94cf581c281870b25c5258635484f507724c621adc16d06b5256e192835c924b106c2148884922f02c43008ab29227062c0c48899282e486c38792e30a1e2e6a487c5d32b95233627496089183445c7e68289215122fe0c6818b066624ba35ec33f2c19198e16382c50e1a198a093c1270d7908f62fd823c916f22dc235846f1e9d22de7aa848121b922ce4b0895b097e2572457c59103d64a02456c0152cd91e56027858903aa1e5230bc6170c3e5a0244fc039113d22ae57f842b12fd22a646585d511992296844908f1e6e216c7d348a38072034c44fd24706fd225e0a88159026d0d6639892a906b12186430963521060f3483a4861a102422c1ea907290bf41248374831802a1adc35d85a48f8b0a24a0e47c388fe11b489847c188f611e423491348d7b06340c586bd063d1eee4308a668ac33aa483883f1210915765949371298e25622abc739247d153e9e693e289bf10a420d893e86f715cc2f243798bd6354cb1143779a9a351a1bac7170de50b6634082ca856f45fc76742b58e2a1bca151d1511dee449c1ef8ee4828f057c20a414582e6182a081c8070fa6106c1dc81472605008e55c8824802b0dd41bd82b7004622b425080ef06f60adc1ba854f004622b425096b5002a5692011c5570a9e5ad416c40158a9e5ad41bb837b182e0adc2b0802306ea00540808273093e078c3208103059e3f4492a41038a9e5ad445f855706ee0dec2a784b3056e564438e837902be1054455851d0e2a137c0818673182e1cd445188b3113e22941a386ab04b60ad43e087c30f7620c415185ef064605122abc37706f6153c259814f056e56443868535116d0d6e2f4835a8a9f15842a7855d0aae1f1445782b710be22dc97a95a5115a12f445f485f856e4fdcaad93f9116d1f1615b837506f61f1424f864122ea5b1433093ad1182227c4598d9f1152217c16e85b5112d23d682a905907ae4182315d35508fe11ac87e40d98c560362419c5b50f951f1629385610a9e15742ab955b115d0ade15b87c5116d0ade15b84bb1066153c2ae88f50bca)) (q (ReplayFast.packedGroup 6 0x40ec51c4673801e49ea308c9e5098227b22acc9d72902276a270c4ab01a613144098755101236e21fdc57926dd0fe614b92b286af034c23a844883471bb41bd414b8926525205fd349021212ca04fc5750d3e531200fc89d0c22156400f80bf013e006c009842f00fe0d5c27083f9029621e405c83fa8297068cb0681d72576052a1abc5592c1a0ce41ab46118b5e02fa1abc099044a23ca0a5c099031a061c0c4814b06ae089c7c890190512401a2f7c3f320ed15662d980be8aaf3a1476982891d69154614f8f3e86af06340c3818b20723e641449040817f21d405f8357117913e65c682f686af027c27c8ef10aa20b3cb0683211172229c399816d06ae1f6c41e80990bd610a4308455182960b7c45344f98132092445c44e1831a061c256d04d211e0a247d343fb831a061c1a4ce811d3e0a2475941a3831a061c0c48348817f068c598801b002602fc2da807e817f02fc25643f9831a061c1fd40bf8396026445c88a70bd605b405f82dd05e6155c56684170856053c98e88b483470fe404f8099031a061c0c484ad0482068c45044ad8b6a22520a5c18d030e03068318f9d0512411a04fd60d0132158c2a880c1013e2cc425682490482052c46544ad9662583404c85630aa2223c121887902970cec270409f803e17d404f814b0182583404c85b110f208fc19c888282970304b06814b0b620ce4461414b803e17d404f40c18182007c2fa85af013f10bc04f40c1818213e433984ad119621e40a588c6895b19cc27c85ef2c1a1bac060801f013206340c4855916de47cc34a8a6d04ca12b447188e510fe56dc0b785eb05ba155a339c9230bdf13e40608563031a15440c486690bde235413284ad114117be43c8099119617acb068321115246ac19c88c689f3158c2a886bd09c316d433440c1882e158c2a880c1281219b4285866884b71d1ca0540c1882e007c060825b0bea16c404f425b84b6223c213892684b710a4212888c818306340c480c104b62dbc34f8695058e12b4472887f0856238a256c09903124e5a12dc8cb10f210ac46440c1882e007c2fa85af013d02fe0c3818906ee0b747ce409fac1a158c2a892492d7a19a200fc01f017e027c060825a87f737fc9dc8e208347068c1a4cffb1f1e0a2480240c1882e107490c88f6813f02fc04f801f018202fc04c8245003e105cb06856300421544009833f04b645a4a7b933f11d60e141a484630266424a1a4c41d12090c1634f943284b71074213890a8183107448640bf9de2221404f888f003e1064446874b10fa22fc4408883017e224c442809f111e007c20b8551002645a49ec88eb110e0e14445864b2aea1b4205fc885003e105c20c8d46813f249400fd60d0642026404f801f10ea092412d80c1017d096e12487370bd6481205fc875013e096c00f809904921cdc2f592ff0132583405f8911067623da05fc16f013609243bb80bf0e6e20ac29583dd25d90c0e22684b28557091c060425b813e007c39b8517013217acb0683210692096c44282ab048e2ae497981712c8213e427786c10fba1f54443888b0f0a201c33983fb070e12b49f0888885573bc4441425b813e007c04c85eb0492358a060d2f30fb620f444d401f8132027c2f5960d064221d41248ef1003e030447e401f9de21af404f8875003e026404d82490bd65834190891112061ce48d592f906ba0f7c477401f8abe027c00f83c72c1a3bc404c8875049217ac190814b2476299c47d414b813209242f5960d06420302093cf3d1e560a2478540c1921e46aa04fd60d0672096c18287592c1a0c8404c809f110a2234441851d0bde1cec97992ef0fba1f54274880726be0fec1db86bd112613e427788871116047409384e1110211341558344813f583404f80c102960cfc496414bac1a052c19f891082970264b0683210e764c8c97987dd100e568c97740c1ac1a0cfc481409f8296027c453960d06420c0a04fd60d064202640c3818911fa242c398932306ba1f743ea8777100e481c060935f07f6027c0328029076e1f840e891ff075a18747f147e1919e31fc3cc414bac1a0c8404c814b11fa242c398851d0bde0d743ea920710de23243f0833311e11f861a286770b6224a20a5d60d0642052c181c4fb25dd052eb0688f702960ccc476414b813217bc60b872f02de145c04d8349031a06240c58917120216c446381a310de3fdc7fd83030295096e18287592c1a0264778825b048a230c47e8333067e23b448188d10fc2237c3df85b112011f860c68189171a2acc47c84bf1201096eb068099031a06244468883047e0ccc19f88791102224c43e86a904b621fc5c68ab3111212fc448425bac1a0c8404c82d104b62b6c3f043058eb25834182833916610c16b068305067223fa182c9272c1a0c8418292ee92470cecb0648f3918655a411f88829187026411282412ad11d66b06833f11d6230c3ac88f310f91d66b06833f11d60ce43ac88d111e710dcb06818d030e55b499f475981320914b06833f0abe007c1e383390a4e572c21b94f70eb1230e2af801f2c1a0cfc19c83c70666223c48688f312622cc447f88c30fba1f4c533896112454f1e14a8a02a75f15ecad953ad8aea19ba19ec5f306794cde2d4859f0ac94c16396864505be1b3499b9304a73f477409b537b9f9e0a2c7d95373815e009240fc8ad103d) (q (ReplayFast.packedGroup 6 0xa2c12c872302ce221c2bc81ef0422067c3e582170472003446e8c2b0faa0fc46b648dd8a6e26cc0b1871f0dd61a7c33482f90aaa4c3a443c28701de096429b89b30abe59fc24b8c7d17c6221c1d988cf87ca3212443cbe30d3e059c28f852302aa2eb463580c3016e20ce4a38943097e252a3d6c259030214dc4d987ad11c630fc464855f185e5284b3f8c5508ce125c62388cf007615c412c83ab1066221a467cba9186e076ca3f48c98e46059c0aa94e303de08445d488dd047230d45ee8c370186089c0ea80b7129d06d69ca81b4918714dca2789b290f334bc1fd8c9290675aa4a6547ad8302343462087ad10f20fec63b47ad9882060468685b18a6e26cc28f852309361a7c19e41818a6e26cc46494a1118615e4a71872302ce16c45d88ce306e620cc665863311ca30dc147802b01a633445f888cf059e058c38f82cb192e09c40c0804d0f5a0c343b089b519692396021849b270d20ce2d88537136609f413c8c37026633422d8c71102aa0b3c8fb88c329c6059c0b1871f0b62030c41982c911da2ea45ee88e5016e0b4449c48ed82c60b3c38f82c91186538c13e8bf7176a02dc475c93905a224f2419c8c9118615e43918167106616440f287cb001a00440e2931f289520ce464863302aa230c0b182cf0e2247dc2bc871f059646241398011106523965d48155059e1c448fb816717ba030c05b893c8b631c440aa82cf23ee232446194e30a6e26cc0b3851f0a46010c24d93870b6209e41aa8bb501862fdc05b898f132a12ec4c845b180864d9c29b89b309364e1c0b3872304760b3c38f8163059604cc96894e3193e33cc1538bbb0e22055416791f702ce030c6008967016e16c469248e38a6e04cc4d948c982aa058c167871f11920684165871123ee1a8c8c448c9918614dc4d988c9052e0a4446e88b50266327a46ec5790e46059c6198c41119f07942c882110f9608e4465c00d0389232646185790e46059c65888b503ca164463187cb051e00346a294c30389230e29b89b3119e528446482cf02c6148c38f852511ba238c46f88cb051a230c0998d41059612ac9568d36919714dc4d988cf2942237446488e311be0a4c291852511964ab462a84ab1895238e0eb81cf19122eb425583ab1901237646482dd059e1c44291815523ee288a467c8cf059e232416e82e10e3e1c4435188dc91bf3224255949a91bb14dc4d9871102aa04cc1b38a2a919323244678537136623746498291026631da46ec8c9119e14dc4d98295051a04cc6a248d18a3e148c19e48c9919215d429b89b329420b3c0b185230e3e234416488df01de0a4c4508c8929361bac46e48df859e1c7c0b188d105961644acf8575059218cc2b2853713661c640ae88df185e04cc9c7949291bf148c29282cf0e3e058c46882cb255a0b24319853713660a3446f88e3275a119c24d849728fe311a471c5371366528429186eb1a6e350425589d291bf0b3c38f816311a20b242ba85371366237c37588a1093616d49e748df8aea16d4a6248d1919215d429b89b329420b3c29185251186228437588cb255a237c62a8c2f189609ec25588d11875237e46488c30a6e26cc16788a10dd615d4a508523052609f4644949b18de237625588d1a98a16d44e948cb98660a4c63348c9859e14dc4d981630e3e068416588cb1142233ca5086eb11920a4c13d8c55187615d4319866f04e6119c24b8019188e226c2b8803b1896235c43f48c9859e1c7c0b181a10596232c45085371366233c37594a1191230bc237827d18de18cc13980190aea226ca628c810d1a2322467c8cf19260a5c61748cf85260a5463148cb859e1c7c0b181a10596230c38886a3059e1c7c0b181a105960b3c388815526d1232643f96a724c1231e29b89b308ce1264a3f8d6c91870b3c29b89b3101a04cca578c6f04f231da45fc28b256d22f601681dd124122d62bc81e5243922a64548039005e2ea2454cc4700562f02450c8a1115230fc1468c4091530a4c14c8d0c914331cc617828f18ed227664491b3185d226e29185251119224e2c888dc91232fec1f88d28911f0754a94488d8b1e0e82445c4ab10fe3644657488999f20a1c623487990f235141408d0a910f312c1438cfa910b00e46d7488191020a64441cc9f03a22eea440cc3303a22ea243fc4ab23a121f6019941c90f30a2414d8cf290eb1484291855f1bea1ce462a486f8c4e18a4644942d18dd1f763ee8cca9027517468d48078d460cf23f0cd03095633ea3eecdf519c51f56684828b1b811ce66d8829f1911157e2af8c63185e0a2461d455fa9a2342c1438c928a6f1ce429b851f0abe14943ea8d5107c2360c1d9843f02ce534a3eac7390a6e157c1d686d11b051cee1d98d568e730f541ee83cf0e72301a29bcde50a6d1b4628f85252335157e39d85250a42157c1e186d1181e18741f48d828e771494290855f07861f541ea83db0e760eb46b347d58c3a0f741e78c148abf154c2ad855f232214da270c04f09c11dde31386290eb33574a168cf88e771cec1f383db1b051cee6c783cf1b451b463688c2507ba363a368c3f307b6303a29bc5370da20f9c1f98739875a3052368c537184a0fa41d68da28a6f14dc6b383f3180d14de1f683ef1849140628085368d833eec14f8f488d7b1af420f8a412a6e12ec81d8a4a8d7b28bc25d84c11462) (ReplayFast.packedGroup 6 0x54b49f445b191c6035a1b3c0d70a6e26cc09982a103ce21d425583ab18950a8638c81e701de1ce41d583b1094a0a842558d7d053e3202150c1e70e321ce4237851f0a4614945a08b6b076607b420f8b6d0b5e0cf20f6c1e71b4e0a7c64241e781ae06d429b89b30dd6027c32087ad0302035c19081e705421ef4431853713661bac0da81670a3e05542908c6f17ee07b45da8ccb018602dc4a68945128e1a9c39786ce860b52ec43f41e7860a00dc06b853713661bac09981b529421eb434f85752cfe027c0f3866908ce340c44494c90c4a15c41b383ab0fc231d21b3c0d70a6e26cc0da869f03ce04cc375809f111215c43d68bf7176a49fc665430581ae14dc4d986eb026606d43d6809f1875035e3ae80d70a6e26cc0da83670bda48a404f86e70b62125c233830507561c6440980370532350469b8d3510fe15c446b4813991232046468c7d10fe15a401c88d68ebb06d418283670bda48a434794b718cd17b606b8537136616c424b849b08ce0c141d581b506ce1c643d68c2f1896315461d8c47007615c41bf87e30eaa21fc3478c328b63035c0da869f11a10c1606b8367036a1eb429b89b30b622eec5d68bb5053218cc5d4849b060916c606b8367036a1eb429b89b30d3e15d42d88c6f013e4f3c3738497191a31f41f88be28b63035c2ba81b50d3e14dc4d981550b62072c0ed85ed0936220417e9359253d17b62ba81b50d3e1eb49e78cca8b63035c2ba81b50d3e0d9c38c87ad0a6e26cc2d885ed09364f3c43c8d028bdb06d406b869f0e46059c388851f0a4605549b185b303d20da411d95cf19a20a6461b45b1836a035c34f85371366147c29185b1067a125c69a8299188d16c606b85b10369035e1b387ad0a6e26cc40980d71926342c6a2829918c6037c3ae8ad117ae17b443c944f1ad921e6235947e8ebb035c1b38c931a8a0a6463187ad1a16204c0da85371366119c24c8d6d0076231c2f68bd7075635f49f487e30eaa21fc3478cb08bdb035c1b38c9303b633b206bc0d70f5a33cc1b38c77053e310406f8813036a14dc4d9846d0bda00f41d58d37020212646008d3500664fa43f1875510fe327c347c057084117b6409846d01ae0d9c63b829f188214dc4d981670a4605545dd85ed1a6a12641d283ad1a6e300469f80c5095602e44d345ed81ae2eec409846d06ce31dc2b781b52a121f8c3aa85ed03d2327c668887f009a223c69b83a71a7d17b606b836718ee204c23687ad19e606d42f682b9110651fa2f6d48503691456016804d03a201b206bc81306ce0a6c43c8c7d08e61eb463781b50bda1f8c3aa851518ce07a42c882b92502035a2f6c56d17c600d41bf451586ce0a6c40980d7075621fc640442183d217b206bc29b06ce2eb4409887918fa1eb463781b50e220554a8487e30eaa035c63381e90572520a06bcbe310fe32041d388ce81ab2e5c31385370a2a526c46f804f24c211241c684c500d21a3c06a80d7013a10840b7875d0a5521e614d829d118630ba409c3670e3232246d8829b1a811c6629b89b3088252846fe887486cf0d9c0da87ad03de067c67c8bf70a4214941f88d091bc20f6467f436786ce06d438c815d0a421494409831d03de15e40cf87cb001e004413a944b0ab630ac6b683cb07b23652409d45d06ce06d4388815503de067c1098369054606d434f82fc86cf06d41fd85230a42204c6fa836690271eb4679829d18750d9e2bc81b503de1f2c006889b29c60fec0cf88a906ce0a746a08bbb1a6a300469b837301a611dc2b6804f06fe1f8c4098d43146632fca2e83df1a75204e29085251bc20f6469d4367836a07bc1fd819f0a4214946238bdd07e231746f083d9189906d63d681810e32058c0ae871f19e20d9c69781b51a1a0a6c14e8c73187e22d4165886b063a517410988131a3506d60c0853713660d9c69781b518e60a7c0998c3e90272fec1ef8d28836b08440c094e317721eb467888e3187e00ac29085231bea348c069857917f60dcc3918167197a085c6948ccf0472060c64e81e50b22232c3e541838106060c02681b486cf06043d68cf10a6e26cc38c851f0a4605742ba887906ce531419e86e70dd6125c69488a11a2623b41eb881306390d9e0c085210a461eb46788df51a4621e461f85371366221c24b8d1306ce31cc2b8889188de228a1b3c1810a6e26cc44384971a261eb46788633031a538c4768367042e22421b3c71902ce1c440aa815d06ce0c7446e82010b4a333c061852891db15d431981630e3e512c1388011059607943e548dd8e3205749c748878302148429187ad19e237d46918879187e057423785750c66063429b89b30e3219bc3758d0d14420c8c50b938f266d21e62ba81810f5a33c4319818d0a6e26cc38c816302ba1c7c099880d2926126c165831d279e19bc2c882090cbd1eb60c085371366147c29187ad050a0a0c1408879110e30fc639849b25a216d419e487990f2318a443c69f06421c440aa888703de51f2443c69f0a6e26cc28f8523185e126c19e47ad84b206043d6828b110e34349148d450d3e07bc388815528f9221e3d68287051609640c085371366058c38f8887059234bc63994a10b06348c23788dd193a0794449800d0f9523760c085371366528469188dd1116345a46ec18117f60e9468983a707ca347a443c8870f591f963f29246910f)))) (q (q (ReplayFast.packedGroup 6 0x11b4367865310961e441508155175a035c29b89b328ee2e849698bd0854305545d68bc100760a82367c537136637f45e4846d0d9d1c660aa8bad01ae119c0b1844903f22f0228ac155175a119c3208449178200ec9f487ed17521294220882103d911260aa8bad08ce14dc4d9849909162ea45e480370c4e034c28a844909560e945e1451581ae20443c091b482c72f5c34f816281ef035c29b89b30916125c6d88c9318c6034c255802d01ee525c3bd87630a291b4626084bd160d079e1dd81e702c51b3e06b851f0a46184e57f84bf15f5130e1da858f0b6d107e6378c2f072231f21b3c54d0b6d079e34680d70d3e16bc2d48719005a107c26181e70ade184c3bb865310961e441b381968c271a3434f802d0d9d079e01680d703ce35b2261c537136638142618d6d18c611ac6fe8db08987381429b89b308fe11b46238dfd1ab9107e38c83ad074a107c3688da6883f14dc4d984c3083e189c1ab848b0da23662261c46706ad107e2b7802d01ae14dc4d98653108a212442587550efe1da440c8791032e076c39c841f0986315424583568987035c29b851f0a4a00044fb89ff1402184c034441f81ae4acc06b85231896314402784ab071a130c20f8b088e7314dc96a89b28e33055406b85371366324c4378719185e37f4644846d1cce230c63e471982aa21bc06b851f0a4a58c44fb89ff140231f420f83ad19091b3e06b81e7a17e076c291852119da079c31486270fb90eee1dd8bb902aa31cc01680d70d9e344c38c87670efa1c8ca5a8d228e4714dc4d987110a3e148c38f94a10916201a38cc02d0a2a52c40278069075a347c05c8bfa8d9f035c29b89b30ae258e469194a1285a34bc1c88cf087770eec61f46bd805a0744a0143bb8a6e26cc6fe8d2302aa31cc1dd8d1308d6035c0fc43bb8a6e26cca219477075a346c69483d11a3d0e462b688be82ab0554291851f01ae52a20dac1df138d055638f81550e2206d435180d714050dce5eb8bc908e62f020dac1b506af035c28f852313f227fc25d89fa836b14dc4d994a102aa126c24b88a9036a2ea45e08391179106d629b89b3092e126c45484672942055406b85210a4a06d46918d13187e0dcc06980f725321de42a0853f0ad220241ab932b1a5212ac6f094b11a3601341dd8752836b14dc4d98497093622a423394a1036a315435e8c61195252e40ef8ce28d7b035c2d8c7670efa03d20dac5371366125c24d88a908ce06d42d8868f81ae14842928c610ec21d9c3b587550efa1fb443f94b506fe312c2b483a718ba31446f083cd189916c60aa85371366126c24b88a90a6e26cc24d81b501ae148c292839118664ab462584ab13f50e4623380d70a3e148c38f852501a652d494c87790a7e202499589f72952280c9ff85af140a402450041b58a6e26cc24b849b08ce035c62394b50ef61d8c40a8c611aea52ac93041818ed6491a0aac1ef02a9059e2ad83ca82c7035c28f85231e0505762aa866c82ab15e43e58011033e0fec0da815d257605540b380c302c61c7c34f8339257a0bcc0c082cd0c4a09d2150c0d7178249c45eb41e781ae335c9388cec82bb0fec0aa815d026906d60aa81670af21f2c061800d033e0fec0c387230e2216449638239042208141b485650c4a0bf434f81818d1a035c0c08ced186e58c466b41818b5e2cea06bc1b50302157c0f381b501ae06043918167042207bc2bc821704721f2c00692c7195a32941f88be683cf148429187ad0542332c6fa81b501ae0c840c083fb1192079c67684830a6e058c28f85250b62129419e8a21147e4bbc2d786bc854306840b38723047606d40c083910abe075415081b503020fec0f380d70f5a08440f789d1138a1294113942d197116c60da855f03010e460da81810722157e0f7819e872306041c894e317410e460da80d7064206041fd88c903ce1eb41c884a5088250b43ac83f1042e1f521c8c5371366147c290833f0a250a860da818107f6079c3d685230a420a846858df5251d0a860da80d7064206041fd88c90f5a11dc244875883db148c2908bb51bea2f220c0c71903ce06042d8887503da324c640846d0a3e148c1d383a5072232120f6c5b103021c640f3851f0a460a841d383a503da3dbc1c8c4a5067a16bca1742a183ce312c14f8d7c8303079c06b853713660604099887483030a841c8868f0e32060425581e701ae14dc4d9887f0266157c39c86cf0eba013c1c683f7075a07b23aec1e717ae0a7c5d446cf836a148429286cf053e30cc6268a5308411b3e0f385210a4a1b3c5298d948e73079c6b6829f188d07b60f68c50830312ac1c381e701ae0c840c085370a3e148c1be846b0b6212945b583b5082e479419c8b268d9f079c0da87ad1a161084658468f81ae14dc4d981330ff21e041c882a103ce157c3478c6317ae034c237802b01e51a3e3fa875b0956035c0da872302ce0a7c2b7862708da2ea422480cf0d1e30cc15c81e904de52fc8f6468f805a1fe43c885ed83a206521c8c71903ce035c29b89b3192621bc64484ab08da0e443fa875b0892034c2f6439185422eb40278719191212ac3d68c6f01ae06d4391816710fe0e446338587057207a421081c30032560c11c45ed826630ba1b3c1db19ad0a861b382a103ce06d42d8855f10ea318c617846d07561a3c6258c3300a216241d88c470076) (ReplayFast.packedGroup 6 0xe47854c178592303c386871d231930562b59636924b3a7c037904e91db249447682951f09303e51982c8980f05449cf4c0182be465c11d4bfb82be4b725fbca3305992fc60ba9504975b277c5d689ec97cf2f040fa4be388a212ca1cec39d08b60cda35bc6bb0d6e4cda5eec53723e5216642c82fc8e6b1cd43958b929433283c52f8a5d0f7e28625ebc56d0ae2565c7fa4bd18aea1c643344bc9894a3dbc6b84bc3947a3e2a308c61113d12f062c8871097771c6438f84a4977308bc0fa4a8b8e3a1c3c35142a1869a07b41508a8a976b1c840b084b697630f347794bad85aa27825d4c16901c622a230bc57b0c2e19ba4dac01713692e860a9816501852e5e38c924c96db017c0e04b5382e604da3d6c71506220b32372c7ad01d11b6e36d86e4881710e42054b41946607b2598c351046e08e402d8ada964f016c0e3492d802e24b2583cfc71f620a2c7874b05a3b610fa57dc15f10352bd609580e895e308b41664adb883e071a55cd1d7017d2ace2e08a8b8d6e1592496c00d12590c1e18386870ac929b60f38a2094cf13dc8f243db9da23b241ed8ece8dcb1b940f64a53abc63dea524ce771cfa0f5c73c4a3d8902120c23e913894671a243428564942f109450b4a318e7a089404c86970972197a50dc5cb03d9285e213953893f70c1c94649bb8b8a15924dac01d022126ce212898081db03b476f49958db21b8c0f640cb82a60594065499182a24d4a4c7d50d2a1525868c191ee929f0684154852505861d742b249318e7a1bc2496c019154524a60f4929e924f1204a80889f0fda001c0c048ab91562c02492c8ed1e29248e244829f217d248686a829f1e9909b61368564917f22fc8894917a3a60eea488c7432585243e39e86a2921b1b7438c4905882a10fa481c1790191240614b8fce91ff14942b248fd81be009246fc8df1ded23ee2c084912a3923e614982971f5d23de1498fa691e7054c0b280c88ba308242e848f18e1a1c7431148ef81a652d425594cd0ef1213e124884e91db0a4c14b8fea8d931b24363915891c709041258aaa91bf0a7c50d48dd8ade00dc6f648d1a8025152467cfcd0965232e2cd80d491933f0c82d81cd2029231e89e86229187074c0ec8f94917f0a7c7b148a98a4a09ca451cfe91fce1b247e548a1a4061392418c34d106207b244ec4ab01a6189c6d4887e9137226c149827b1e89226e7a98287213d223e7ce828f1e15048e091811f004922262b9943e910f3a9483983d320e1220e8fe962b210a0f3483b4881820e03b2062d121018921d668e8ac890df101c9bd8f1090c74ef498084d090430c34909481588f2131202fc05f00b605a2075c0eb0c7a3322409c56d2589201e14593808fc312d408481008fbb02c43ba47d5811a05a23dec29f2c591eb61e383c50b96138a3c0d1dd02d11dee1a591fb0d1e1494931405980b249aa30bc0590c2d1dde02c968a8ebb0164abd475980b2585a39dc0592c7501de02c80768973016425c473980b22d4a393c0592d091c8e02c94de8e3f0164b43471980b25a02388c05922d51b3e02c89ba8d1f0164b48463780b2539a29bc05929f5149602c86368a4701649e9452180b24f6a072c05901c9147e02c938a8a2b01649ae444980b24a6a119c0590465107e02c927c87ef016491043bb80b243721b9c05923510d5e02c91b6854301648ef40dd80b203720f6c0590e4d05a602c816883cf289c25d8a2282ab274406bc9d30976275a06ad1d30d45016606b805901aa0f941e68c0e81af016406a83e507c6379461240d581aa0ecc0aa80d70956366402c8537136652846fe942d1b4e34041c88c5082ab03541d58d6f0766035206bc0d50766016406b81551b0637946d183f11829058e02b81eb258d035e06b85230a4a2bc20aac0d70a4614841dc8b0480b301641d880d481ef10ac545405981ee035c28f852515ea035439d80d502aa352c02c889a82ab0fdc6a88de51ace0fac60340f781aa0ecc6ab841901ae14944fb40d581ee03540f38bc081ab03dc0b182cf0a6e26cc388851f0a461c7c1be80d517ae1a8c348833d02aa37f428a40d581aa00ec07b80d70a6e26cca508bc908d64fa43f68781296a07b45d441e78a6e26cca4480f702c60b3c388851f0a461c7c5eb86a308920cf20aac0f717ae2f241b98627054103de0b181e701aa07740aa80d70a6e26cc28f85230a4a0d5c23390bf077635b424c80f7149228c420c83ad1b4d0eee0b180d503ba035c23390bf0a6e26cc2b794050d7a001c027941f1aea0e9424c8c4a83cf14dc4d994a102c603540ee802d01ae0eec1ab8467092e42fc06b8d5d03ce311c3b3877d29690eee29b81ed1365079e630945f1ae903560aa85371366035461781e703db126c1ab41e782aa03546178bad02c60b3c06b853713661c4428f85230e3e1a8c649833d230a21bc34884991cce31f206ac1550a6e26cc07780d503ce5284a16841f1925079e0aa8bad02c603547028c7d005603bc06b8c89113a034cb1c868f0ef214fc46f94cc81ab05545d6802b02c60b3c06b85371366148c3918c8908de52d43bc877b0eaa20243b1881518c2035446f8c93092e28f20b1c3bb03ce058c38c8155175a147c29186cf1752120c01b85f30e7218a431381ec8e7305545d680d728391b3e0aa8bad0ade190438c80d70a6e26cc6fe8bc90c4e)) (q (ReplayFast.packedGroup 6 0x4f26b1c2051ac528360b4822d05b112ee25d8a089417079c6c844bb94da055450682d70976282a6ccd3d52305079e23381e702aa0934569cad314ad36560f6909b06253646b258a21049a055255fcabf2c791f1679b8fa7211e413424187c49b1f4cc45859454821312dc25881090f392b3638e87170c7e45420d5c1ab100d0d9e2aa8366941327445048a2088eb4154796847520b91c2669f8708912b229c5668ed91129360e37c843e9adf35bcb004d7da5d2418a551c6731aae2a8c3dd4d75843217141bd4d6f88fe11ec83a4a8d82a604d24b5c243049e25aa07bd54b151a552c9b880f69adb446411d4d67a0e6413484783911e6d358e0de85649abb28cc66747cf8ab61f3a6abc011250535469e8859918f124b61d9892c9a9b41e484383d91d651a5e34b875d0b35147e094851e9a970f1c2a592f09a8f416475083d920a920c60a781348e8b1d1441848bd852a22f21fcc47707f135160508f0086f3106c1bc40159a7e00521b8d60d06e110ee20b843a9a87505c91144d38a96134a229c54908a5256e2ad895a9a0734fc88e4cb59a7e43f264fc0431a05075e0eb8c9e919332d446447358e661cd2280c7410a01350621192ec9a7f562400f4d3b89aa122c2a583c9003a1534231441f8342107a0d6c02b03590de612383789a6f170c97e4d3588ee4aca55ec24d157934be39992e09a5309448d5439b87361f1a07cc03701f11b3e2df86ce9a4b06348ba4075ac1a01d2691cf2d20aa3e743de90629a3720e49e84ca9a03a406c1e98e96925b16bc204892c946b10742138a34925b0bf449649b9a086447c7b6912f13724072496c3b1195224b486c82150e9a47dc0a892dd029e085c90c834b063616bc2ef85db0ce6007c30a83ab02c61c9c3ba83c718d64d8a617cc3f10d124b618d85af1952176c3398d1b078e24b45de4887985e221c84083d91d5524b62ed831b003e177c4348a33069e186c30a859d06ae30fc49691910c5e18e403f803d17763dbc68fcc6313a1346e2d78ca906364e0c03f803d0bea177c2ed801f0c3616741d591910eea05440af81650a721c9c5dd833c9a2f0a6414d8f5a84db009408fc11f04d932a6a718ca8978711e45e14a3d947a3dc2668d00320fa21fc8484bc388fe2f0a654c4090b5e334443482fb1951344e9b188331a1b092c685c24113c533462048cd10b5e0bf46854a69a64229a2685c163076223c4163821d19f651548f74cd187620eac2fb87dd043a0814b4491ee996341e47d0829f1e6129a65348a7e91db23b4a094a6992b209145344ca5a1b63d4c24490f898d72ef465288c298a30a6c1428fb8863716bc18d4c3b87da422a607cc3b13ad2ec660781890589216621d91471df60f64895443b98d62ec218dd6510876216430d85b306364fc498a82fd19a121662d9831b2b4e32c447882cd18a221641644d09843a33ec1074cb18b5e32c2681d4910a9a1f2a680cd011d624bac7554d019a0241cc1f8908c9a030fac1f2907699ff38fc0ed8fc299f708741868222996310ec6584cd7a3060872658ccb119ae0c6cad380c711e20b2c98a81629963335c18d82b9254a16cc17e874d02f248b4196843b018e32c47094cf98c2a186c2c88c3e94730b8c51c4cf3a3e23f02678cfc319db51fc86d4ce3a1e20f4c7694cd7863606341a786150c3614942ce91909143139c98c88a099a3177c2ed81630c3a569c16282cb031a28ca667d59f2389332e273848b1141236e19a921311b532fe8de85d6863716cc18d4ad598aa2b541f48ec4997b1c7c25a4cb9866a083a18ecfbf20a6076c71c426dac1a09b418e40e781ce05a20ebc2a903ae074c5d74c9f855233340ea8bb68637594418d8db7193e16bc4344cb58552073c0e98c689963569caf58622984332c41f683ef184132c66d983f1183532be6748cad87e22fb2504c2d71411232646482a8993f327c18d843b19530ec4b2c4ca598ba07646174c9f87620c6c6db85af10d218742ed926924122ef264ece3b07e2390264bc3df21d92c5682d905507ca3a8256acc5521bd2aee76783d321d909561138254956f1cc458a431b8b660c6a557cad7156e2b5455787bf15751a4e39586450d250c6e2d782f884db0824136831a992b3f3425a4c93991a37441eb8dd8991b0fc41ec8e5a811b0234107445b8042116a644c34b05e931d6189821c80471cbc011852a976331d492c8bb0860f0c1c0f648df81de237a626c3771f3a380c0ea8f9086ef0ddc6a681db03b23852464cccd039a31c2047c08f0789230e46488c31899321602f81c499031b147324c7f86221c8a63ed54511e212da63bc7192865300e38b86f481030204601817e883f0aa420f4af5a4162bd263ad12b24b23b82639c26905e531be0ab80931ffd07ee0fd8080936b26d40b44c5d992a31747434c6b87d20f3c1f08eda8ccf1c643334c6787de0f946cd47278e4e5a3c2b24c6398c60b741708a2a98c7318c5014be382122f8a43bc8770a25318e17189f498bb32547444c55acae43d41f28ece98a317dcb2a4c4d9f4e40040e7905a98973e8483c82892095311e7c98e2487f300ac1fc4c41878e47ba61fc34f0aca28cc29295aa9877593c5134ba9acb6589a18ac34d062a2ea261bd0d31d860fc48674c35938e2734619c2df13b5044633f8110985f221c1f283cd1d5130ae89094d2984b) (q (ReplayFast.packedGroup 6 0x112c07c95a71d5641cc01a8055125a174c2e183ab00ae1a34167958f020a22542cf93370c4a14042cd8633075212ea280d073211e42b414a92708897489c092905b05fa41cc7558055125a3e9c68095470b86422c34f837b211e42b437681f9053641a207cc055125a03e416780571a02170c2d4865906f503e66ab8673024a41cc755805520b60bf46809547183e37bc2e1908b09963e9ca7e9089158611ac5688bd91e6e1f8c06980f91012112c834891b0c4a4ebc66941258762049221ac0a106bd04960928055125a538c1d58d270a02340453c95a71a6e08744b08db3086a31aa69bd66f16fe36ba53cc5011a0224b402a812529c6349c1d586731b6e48644848a7903a607649ea951102c63e5a280c92d00aa0494a718d270756170c2b9837b1fa2015c28086592d8e30d454546598e7a007c8e993370cb21a8a280d19b1cae378428086729a4f0eac56a9659162a22242b986e70dda3f4410c91830cfe5b1c654ca8b2b3531aeb638a6b18da10949bc4c5daa62276262bc29304fa3e6a61ac6e90cb2583499b4adb8b9e0872487d1d32152243a558cf9d1e5a0a1c8234a6d9cae01521afc21d0b9e22ea092c3b1156204941a5805506be540cad38179120622c405092092b86172c1fb435f95620494176874924320d2c02a892d003e19cc9138a791596014c34f86990b52167c50d856507924bf435a835f11760dec19d83690de6053ca7e934b12d73dbc4b5435fa46a29b2092c3b1024a4cd455881252b1e0154496835f014249a255ed2fb094d0d7e8c195c31cae4bdc55e8d00824b2ac41798681069e0154496867306be1d1c2988a1b1b460f2433f8125076229b61bd8d0086bf489c33982f3156201544968a7915b6527433f83b106bd19fe1d593d50f750d7e5898681069e0b3c68085d30b8629b4523869f0b52167c1bd891d0cfe592c2f3835e95b70ec4561d22700aa24b43308a0b9a020eac6db46619aae19cc00f85c3183e198469b8a0b266d198633095ee9563015417e834b1562540cad38179120622c405092092306395c2a592f104392ac617e82f9125a486469383ab0f8d014e01e936100a52a8e196945494f756bc38c4a1b8b8e286a4b5c15512d6592a28fc0a71205014e1a5803d00fe05d4029851f08261c3c95a4a79a306395c10e474382c61d0a531c02504d60b32505d55d15a126e6ae18d9a932b2a7caf74983a9ea2c024becedd07ba447a4afc95f0852106c4be495f9306107457b490998ae109c212895e91f323e478582951e7923fe14f8fa291ef5544b4989b291e705cc95e48b9850a0a6c7db48a795da08fc55846ad91ee3cda2a9c30b2bdd115e8398fa7211e1ef479b405798c630d202ac055076247ba02ac05700aa4b943a0958f125a2e1a07bc68f15b5015e1d8805680f31a6410e832d2bae365202bd1ef00aa03dc479892d0ae6265449680550756577c07b859f0d5a03dc2cf8055125a221cad380570e12538c479909b00f231acb2340798d3223fc179405780aa15cc496859100f2154c44387090aca015cad380f707560414505859b114e2b0c5458d450842115a453c573125a16442a9870911e6245c2f248958132242444a88a7117217ac1af48ff8ae60b6416686a10d9e23fa4cad66f0d9e101a356c5bf262a180a33fc3bb132a583207bc3b101ed101ea6c85e481ef015470a83ab125a03dc5bf836716de569c8f79297226a0decb47909b29b2573a07bc92d253e15cc8f740d781be587a02ac3b1244e38541d58d570ce624b402a8e0524321eec00f91ef1c7215cc98e859f029e054408280150ab60dec854850b024a157422f8f6e8103020453d89510492298a040c0810482093c55840819306090c4b2405580aa47ba038c40f081a4f540a8815f2bd5015673b8e151cb6167c00f892d00aa1a5434d90a909a61d741a587ba80ab24b49138e150756396c2d48e7700e2167c6ab8081007a527403f805515164e945514071881a4f5438780710f75020662e801f0a9e0d2c3a48e6701021a8c5de8c6b15160d9433f80f7115208544dc94e501ae4432040c01f0a9e399c3a4834b18ba16a42e9859f0d9e02041bd86ad122e0cec2f395af0de60da49a084e902d609bc203919b1952073453d951914f101c6207840d02a201c4aff4e77a3de38544578e5b003e24b42a78e678d021d2417691fb0d3a1a8c31993369cb724b49138e150ce638e600f91ef0ae64a7c359854e8e87342416646b386962dfc1b39297170e44d43a1833b0a6e086496186b3041d388667d82749c2b0ec44434e139e6e0a7c8474e05a7be52726fec2dd14410b6e16d89f080ab15cc49686990d3e1a849f882f300aa1a742f2958d0e4f144424f469d869e1a043ae46978d3a1a5a093c8df024d1bee37d872687a338141e88dfd1d610f461f583d11d513816755908107be42326fec3d32109349e41984292b69154e2a9946126212fe65fc83f11a4d37b68bf8ec49bcb1c0499e4dc18eba17926dcc73d0de52d061a78b409b6f1eec10e8db3a7aa25826bed0551f3a35f40fc4db18e7a03526d7d5bf1205363ea188d8e9b53559419e4b2196424d947584da7a412240a040d3370d9e170c0404d9b905a07b2590c3d71b352b2eb3993d4957b29aca5e8b21157a10645654ca999523a641ec90269b47570c57981ec9b370f7c7524d918a12) (ReplayFast.packedGroup 6 0xa2487142d584121592054c5af01510a864e682451389075e16a82da815302a49d28056821b07640ef8e0a81531674054833d0ab204341d283ad033e247a086c0a90ab2075c19e859d0b4e0c6c00f82a1243a0ddc08696590bee0e9c31089c8854302a42ac81d7067a12a42ce85a70636007c15083b50c3218844e48e6714e21b442ad85691a8a50cc693837f07e21f8c3aa8d3685430e9cb2c40a98b4e195c21783ad074e02a49b182a12b0245ec8c1821d043e487c00783c5157a113446c92cc8153195c1d6842f0b4e02a4150d21d0d6502a632b831b003e169c2ce83a70c3218840eb842f075a175c4e4883308ce18145dd85650b724e94150820525ba02a410e921f0022009c8bd92a10a3e4b3435f95230fce38ec05b8ec48fcf15a465f837e85433c0c31086190b3a0c6c8f681c50542344c161800d243e2ac22ebc1d708ce16742d3831b003e18141bb8a710da2487490f85691a8a0f5c5dd800f06fe24b42b287e7078a2af42dc88350bae4b324e4ce670f8e0434102881c925b416480981d51c79195e2ce88f1125a4d8c4e48657074a59624e4c92d26c62724478831b282a59644e39363074a067cac08be3096209cc248895705ad24b6b2c8e8711e24e944964e8786ee067cb2c492d8b3a0c6c1d28e870fba195c419892d20b6092c48dc91b144d195e3e386569d0f0c6c0e2810d2706344c496905a987f00748934a719c82405c0ea90608da3415471d81d52021175e35f85d680ab015453842a18b3a0c6c00f85a723da30fc1508c548c27280c368861292af255c919895c9cf30fcc7654e77940613044ff4e678aca47e438f84b09cb70f7c8754e39a0a645bc6be4e159fc60a8c34893c694e31c245384c85883e321216bc2d7213d38168a084ab22a52e261d3890485c345bc1708b8920dd184e3098a029bf7104c05792c698fb3e9c71481dd20b5247e1bb87c718f90dde48f8c4d06ee37ea6f7d2572c1e416a6f6cd271e9e120c8714db78a6e15926d7c577253d369e51982ca9b474d342b24abb957643d240ec591103908f6a0a91a3265221a2106c20d0479366e51982c69aaf56ac8f64d4b805e01a26a2c02f0072379a69bce9523a23b1a693c47f09023d6a68dc5750b6d33d62e485cd06e5165e3e3859699af4f441da4657aa8a12da328c6570a7e1942669cd1b255933069b189c70f420b52636c29b21a1272618d801f270617d41ca841317c60ed4055838100490b564ed82d513910b5e87c82891f85015602a89f505ae27c2635c05f258d3156963801919e9165e8c5954502090eee34d869507761c649d641c1a35e462c25884b30b2e5512086c7a103824f440e1810d2d1d30d614a8bc384fe3e6a490c9211f7d2e2614a8f9e96ab039c13a42e1a2de414a169c2e105a52b5656a8c5521b526ce21489b2967345442064ae595ca0c945874a3d978628f258bcb17064e2ce259bc4ab25512c8614d9602917f22fc7e54a35a34a21665aa885892fb10a4b02492d946a20ca42cccc1226e0fac770443b88762164496897c933b106c4ce4adb88da120c78b4ad3840a28ca11ecedf04791d763ae837a95a33adc1448ee4958744ec14490b694f33c1caaa8e8e9457288c51584bd144129b67f083df1fd129ae89782892161294e89c8289216929263aa838e9417282c14d8a11850242e2505cfdb050a3ed2503c47f08da4412437ceeb10dd0496aa1812492d71b743698b408b2718042c9492d87de3bba48dca23097e28aa418c1571061240e098812b02d123fe16782d91411138e90184e291f30d3c07393b2915f152495f42db94060b6c4e348a784ea56bc39148959e6e0a74847424dac8e09344f5823f1451039e07180e680a70ecc029474381ba0402126c24d166d094e3d782528e13272416889cc81f303e4abf42b7a2fe0adc6f683d51d911aceab0821c8cff0ce409e46739492198652983df07e23daa32ccad32c9517be19d82228b9717545ba44eba9fa156c27545619e6623fc83f451f894a129c97e84d528c9140602b8ccc897723e47ce8f2d053e418a225ca1b07910b4e1698a10886b3cb4831828b208d0d7e0938f028193032475285ef20e9032606483ed07de3ac2064d09507e23aba05fcb210ac1015616e82d3140d014e1d880bf0192240c050851f00aa352c02980c9017e48dc02a8435120502fe02a80c900a619cca7183ab017d05ae2e385cb07ee2dfa092cfd317123a2a05fc50106bd014e02a85c30192369c06493a50ce6007c02a85c31bde04941d580c9125a15cc90c816b1cae0dec359943100a60cec61a82ed0cc208646c791d7017e25aa0b5c8af05da4a7a092c1250192240c050923700aa05aca71835e82d7049406489030142147c53641259a0204946f78fa700aa170c339907301920f1c1fa80531e6e12045ec87e30eaa0eac83d93d5071e058c80040f9914e09341218aaa8193489c07c83ab024a0154496844b059e12ec8f48db72b4e2b6c10e8223241225846d9938d01925b1c0b18a6b28aa31b40b585e711860cd49bc89dd0baa546225dc44b00ae24b402a80f90b860b3c384859f0ae6243c1bd444b8896596422583ab00aa0bf417986a10d320d3c50d84bb2b4e08740488db30e8514069ea8cd68977112c4968a0a889724b402a80f90896170c9049268889719cc33f8e5681f3489c68081251f4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1804963800d243d116e2cf8699087e25f41da8d51241a018422d8c791acd117e2b992972b36163429b8b1d1519115e523963e81ef0cfc00f83a105fa22b434f8db90d424a9c2cf8699059e0864a6d8593076a03dc22b87bb110d115e1da833f0a2217742b993ab12fa007c17994dd111a003400c89bd08be115c45f8f6a81ef34549e88061045e03da2c9c33f003e0e8417e88ad0d3e36e410c94db0a22177499b86250d7e15cc21f83a70df21eeca3a800f002e0074963868d1dd604046239165123a31446a643a18ae6177400f85a3247e3ed42da81ef03d20cfc10c8e89076a164ca3a801701123ee41d0839b05ed3ee63fd9541110d164e1da833f003e0bdc51994dd1e82164c08582cd0c660dd4288833c9f6b07a421f93ab074e16d40f7833f043251d47448089082a550417b9595067a144457e4fa39f4641a27ccc5a31f313e8e847829b1f4d3e6691f82f704d328cc134956324e931e63dd8b3b25b631e44be8a17084253741374f9182fe2eaca3f8c689d134dd4a2a496f9d1225ba7bdc96d024d3dc64b78ac7098251b27b5cf6f061116c62d8806c9ec312c419e4337996a0cdc7a4cedf0469285e50b8f6322260a2c8534f45849e35fa503d08b1df602dc730486790ce3bda307c7330c1d279e00787ca897f12fc4f34907940e241a4b6cac712da12f4a364f4180ba08ea79fc7cf0aa64fe49244f33a0f20fbc84b4f018266049a5caca411282094451049c3972a2cfc12889c29def3a8c83283d920cd05ee0bd860a9b8314b46e04ef3ab16467a778d2db26621be2777c02f00723772586d50d1726542a575caeb04a22c32775c2f307360552574c93704a227d2184cb0106122ba234bc7cf28e21a5c2a94ee58dba29ec3364e1b9c363d722cac40f081a02bc2ca4ee1816e3a4263ccd5118f13b6e021945314393b660219386942f285c7a2829d218d285e14182851f0925f650b897c98f332d42aa8c7890cf219c14e8d4c9d9348fc841863e9d4b3a04a3f8ea49d87144496c4895912a41a274bd5471d4a0f847554e9583920bbc0e24e89958e12fc4b64e87953e2fdc17b40ed82be03b2733c1591c9f054409a435b94762534516835b14bd22ae45588c08c2356f4a9b82470c212e4e07e80ff1855287611b8cb5046a1c7438b8edf01be586a50acedf0471022e0458e56937b2ddc0808fff01be0b32393d21329261c9a34bc69727950c8e50a8323065228724d0c63d093d25f64be89a1083654e23c0c9bd08522e4a39ac7350e5e1cdc5ca441f883e07b2055c0ab26e512beb0684af01fe47721bac70f06e901de0738076837f583409e918122e603fc9f981bf0f010ad638682b49bc346846f04c6fa7ba31ba590cb21096938f686083d91d813146a7f856d257122e645c95e696f329d48d7497f92fe2c0421488c096ef003ca1b441f883e180a049c0931f992d2ea38943f1a6d2d262b7944703312cb605c91ce942314dc94b48c192fe2ba45568b0102da314231cc63914222302595c7cf087e4d2c93b46399c7a18e258fd60d0bc6420c37949ad9f924294144910a8c7721ac338863b27ad26ae4d6864516562ddc4d5835b16912c5e7ff82cc935b2cb45bc8b4b06b626b2201c26f0eee09c407384032b5d1f0e00c914e8f831f043e14a1188f211ec5088fda95cb2b9458b832906462c7a71ec47908f6442a56fc70d15bd38ee8d7833c9c3f27cc502832513e92b965728aea8633347456483188f871f0c89c846b22b518e688b847f220d0c6618c83170c72557a628c5eb2c7d2b7e38a871d060d29d66288ac88fe32b7c57f8aad14ea2c043f8897e98a3347490948c198a2230270dce7507b23d82708c2712b5e1dda700c57b0bba44c44b54da38d9e0dea45cc8b92bd131466288ff30502432a590c7150e3a1c84183487590ea510245fcb21117d26ce4d9939c96432c847f5829d1e29363e9228e5107e6373269bd20309cd33b686d847321e5145628a829704fe3d0228acf6904fa42aa16ac51505aa33b2689d0830de133ce4348ccc8fab02243ea4ced8a2a368a521ca4314420b7c4fc48eb91d624da11ed0f91da60f9487140a9847a02a430e93128da31b444994cc1a306087a65fc5f10c4532f6a2a821e98df10040b44b0b9616144a626c3f11c9d30be70d82271c3d29c673780b91e6d29661a58500949f089c4b24a398122363a4fdcc9d1b95008e27d80229393141c99849b782be31ba16dc9ff05b6289a4abc9c912ae0fbc1f890fe92af3b441f68ece905b0a1414e8f3e85b70b7c52c42d3a8ae27ea0ebc1d705a60b6a11ec5af015220b418d801f0b6618542b9861b0b3a08f42ed8377042e084c86c921b185d20b6054831b0c3a16cc1da882d189a4d8c2ac839508ce33cc4ab8cec905b02a42d98a390636007c2ce91910c3a0ed42b9821324362c546898ad5177a0e543418de1105a13544db83569473176c30d85730c2a0c6c00f834b21b2541410b814f189a23649b140a98b6602a24aeca4f14b612fc530423da6c608f466046658cba19942b2495592aa47944ae49c9a1c2437c1f98ec4925b099402a42a1854224ca48fc2d900a902a60548437262602a246cd2910aca47e465e48359c860a7c6f347e78e3e1172368c93d05c6252a359ca39143d195e7da827f1fb5175e2eb829504fe38022ebce3704f6384228fd09d1f82) (ReplayFast.packedGroup 6 0x15f4a3b814b278a0ce491a89192bfe17942e28a8d1db64fc48c091730e1a12d439c8f868707374c1c18e5e86b710a420e8b6684d32b6c7f7846f1e35096e14f8dfe815f0d6c057874701ee0eb49854185885a096a095c98516220944577411f817a02ec076cdc51b860a7c6ed40af81ee047c1d68919025603b47bd80f7015e085c10a811f030a0eb409580ed0afa1f3caff801f04d20e042518333242653945678b3b196a08e40d98c0684d31f3ca3882170afa0e140088333112e09d400a8b1c825715f41d28c7881db03dc2be811f0bca1704aff835b075a03b466f83f681db047c3e780f70afa57fc0c280af042a0eb416782690702122c199812b0a5232d411c94a701d909a63e7821706424abc008833304ea5394184826915d6299c4fa42699302299c4bd411f867e02be07b857d015e01c6038835b0bba1cf458f8555003e4cda038c0f70afa01c4057c5e50b8a157c10c407193624c3407b855f04321b5c1ad85dd165a26c407b868d003e15f40388467070214142cf93310aca0e94312886712fa20e408f80af081d01c610c80f70afa0d6c00f85dd23a62cb44d88185070a50a4a24800d0e7616d499b83a51692536c452897d003e0bcc1348070969308bc9634b2d86b616d42a749b1875a03da4d2ce671209267e60f8c7316923e52056c5e528e21f3c26980ad0029165641c93d10b290d6e1ad82fc91bf4764826435b83de07a407b83b1030a15f41d283ad1c563aa41ad88a527be31e2452cf37211e3e9c14f8fa28c931924214841d16c919264df841b13490f4e1e98429083a2d421e9c9b10836267a1adcea901ee15f471585e50b8a007c1d687cf074a246459c81ef03d20ec40c285d3070a08640088321114a0d6c3e38f371f4609cc46f435b87a626741ad84830c92378c7378f0b165a3c727d1d08f1c523e9c800856f0d79229693988a507a62674241846d1e713aa607b8e2b0afa17940f4801f09a614a2715c1851d8603dc0f4857d05ee17741cd92f50679350e8bb8024967b3c7414f8f8e87a7421c1e98eb2909b10fc4be90351e6e423c7d3884d210121f60fe87b101063aa2159c2b3167a2a9240fce2b01723aba0c2c01f01ee51dc0c2887d05fa0bcc1a786810d421d7419f881e90fb525407b48679d56423c7d38fa310f9061607b80450afa0e1423383a50b6a168c0a581e9075a0fec0f9947705ee46bc6a1833f12321f3c19980fd27be09d44338c790309350e1d68d431ae93e662e282189a8701142be814b070a51dc00f85dd06ea142c764923f04d2037c6a1821922e63a242948f869f2328cc4de47e18d061f827c3cf87120b0e8c4824f878ff625f47bdd08b21020f747554b37966e4222764c2b51d9106167148fa720f6422c82690811d564224016804f03093cfe07088ce932314c44c8853281ef03dc6e0c1f300a531e600f87cf287e2ce44be4b4780222cc66648555229d1126096812908912c76a728ace8f031e04212842713812b06055841294d728e410c49ab94d63f4a460c34d04dd04860908d3690e3080c7a4473988be20cc12495b484db1ce409a411f843209b42078071023e02aa22bd53708ae56f221dc43b2662086203ec07d00a5206e1b087508fcf280449b824913bd13e65638acf0c8a097a22dc49f08b6119212fc871158103de07b964d01ee2d1c2b9837b2bfe17042e2825f042e3cfc27c87470b6a0fdc34e8b31103513e607b8b472782007c12f8f3f0666085c1bd85c10ae650fcb0387cf02ee2e1c0f484d30fce14349d8849f04ea13e423247e7970e072c79f832106f617042b9943f2c0e1f3c2e982cf0fce53cc971842d074e1c34ab2845d0f8251b4752897f13563cca3f3cf3f06f617042b9943f2c0e57fc2e982cf02660bdc63c834f082e0e9c6e0852d0f8e0af43f38f7b1ede2b3c460425f968e0dec2e285c10ae657fc07b81771f0e1d1c34f86990b6a0fdc34e8b1d1662097c40d4f87968e0dec2e28b8703de08627b5c48d2889206e1a5817f0f76206a780ce53051238c2775c53b2a561d826b7d46d15f931e663c946d110d31e6294891c968f4bd407b49a99f5e40140e88e2e933b26744d4841d168d2e4e25e8942897f26cc5678f8688bf27a425f89ec81ef117c1a580f71726368a639ce6503aa40ba60fc1d5039a382a5c9c45f01ee07bc1bd85c5151b0ce410c48aba8aa01c2433c01f06f6134c4b7481b9f2211fc675445f88be03dc179834f1b45164e6b781331239117e07b845f0b261a7ca37459381ee164c5d0881b0d421a643ae481b8b262e8407b87510eba2e6c22f821503d2546c0f782f7057a1a2c19e8b930df3573c1af45938b6a007c22f81e901ee0dec2698573287e1d440f782f7069e1d743458f0305ee1a2c15e85291e020e8222fc1ef01ee35d216ac6d317b903de91a80f684db5834a2a809104d903de2ee857301ee0cfc0a2898f29a658345d080c72a1a0fec050917328ea1b5c37085372a1e0b5222dd5f9094d0e86ae78afc81ef177400f833f01ee078c1d0845b18e64cda22dc1e3069a15cc93292972b360d9c2c6873b027a460440d8670874303dc00f81e9067e17742b985b51f3103de1d0833f0bba03dc1fd82131b22399c09e8ec30dae1b8422f845b046a0fec37387bb123a174c167921f1156003c60f886688b71a6437383fb0ae60b3c68a873b08b6)) (q (ReplayFast.packedGroup 6 0x15cc46985b51c12024c2d788e90f9e50fc4dd93f727ae2bbc2878b1f29220b840af87c107521fc2049c5af11d2007c04993fd0e8e16d43408573111202b43dd87a126160eb448e8a091a8d1e862da87a08f8b22341da47a18ae61f3ca3889bb25460862049d4710f9e23a4346801f0a26489404988890ae616d489a89bb169622843e292891cce00543fd87a10f7623da3e2c72714ea26cc59d87c49143007c3e791351cce2e22049d2250a2651c43e788e9003e525444485b50ae64cdc89a89bb169622849a68219163e0384b3a8043193e25f41b8809307521eec8f6905b215a23fa58fc7cf0a1e057c5954b118bba245a465c59f11952bbe1d38d8295d3024c2594ae58dce154a555c769000e01b2133c2671a8526de4db82d889c311bc27047d78fae1c9a203c31b080d1e9e08e87a6951b34fc6b648758e1621d239ac5270e69285e24d958489a734fc26948fd831a23f24ddc18b1375228690188a0873b15341ce477b8e921dea4d2d203199523be23788ee929f06344a741838052060a4bfc329260921d638b8c7e8f4311843d08874924315cc5b248f7907223da338c7270ce245b21ccc399158124161b2943d06c5024e0ab815f0125240607f80fd004923de47b8d6690cf02f405d8dd68e67280c55a89df140227dc04d8733084608aa363cbad2a9a19fe124954e8a1f007c89a8b88890b2cf48024285850a3e6a23ace7713f10dc676f911904710ad66788ced21f1036606c80af247a0ad406c80f70afa17942e285c127ae57fc057817502964a541a589190f9e007c546948d29664a24023867f1cce20c49f88371134a122c5aa870d1aa632544be8a171e05045e2be80db9f32179206cca8d04260ad42bf85e50b824f5ca1f87cf28e2174c24284751c12010ca4881170a1e4e249338acf01b21b1c8c0890081b3499c567850d2d5a040406d890120ba414c819905901b2411a08bc2b50f9e2a34109857f0bca17049eb9471090a11d40218e09287e045c287c1e51439045e3e7949102ee499c28791810276045c08091db0e1a0b2492a852915d1143e3e7949115c911d69c4817724ce15fc2e9813d1cce20c4891850d002a09d4231928916a22b3c480847512fd12165468213056a15fc2f285c127ae499caff943f0f9e174c287949110ce12145678b1d155651dc6a34867856a1f3c54682130afe17942e093d70a1e52440219267003e12fc96d8a1d2516219a242d26715ca45cc2948ae912421214482917895cb51dc294892195d23bdc1488d4c8a1f499c3e794710ba604f473384e9002a2bbc4d98acf1242143c572905295df499c5a846c7a0a6418c82f86c715de2c444c2816d0852416cb1f842d0bd22be2555d05320c6417c3638a048a1f0d0cb228aab0a1e25ea58ec37505b62b6627d8a0494ab13b452a4a8d856a35d2490cab515b20dd4274813c9203280c92a8ab514020b14214873303424eec4ef47278e4e2c7c49089011e212486148828f1e351c9e4908d171f8e0a74787450f8bd64b7a1bac2db156a35fc50042b5856a48d405742b5856a0dd410992db26ee3f442f1801f097e1c9c7048043151a2874435928b0366477443381770a1e04ea433c43f12fa37bc868903f213e45e417f89788e4f3f4409e8ec30a1e4a2458e4375856a4ddc1ba801f0bc63f443938867151a21ac25f8b2d25aa525424991731d9215546814b2d9fa22b6c71c486780a6301c4e3472786ea007c15a937722da1f5ca488a8d06cd0dd61ba850f25b10dd600f8fd1056a12fc1ba89b31d861c9c73b83088e4f2d9c69144bf80ae2a3492a4375856a4ddc8b68b2d2426463c77883951d860cf215ac4bf04263f4415a8417261a26cc4be85e30bba007c2428867008614a46398ae9074a4b5406f8375158112fe15a8417261a26cc7e88b48890b0b6c2138ab485c31eec17042b5890a0ad40bb850f22c204ec96c81170086040215ac48504264db47e885e30bba1c9c0cf92890a223b0c07e8375056a460424984b51e0614a48c091730ba6007c7c3917d0276054c25f918917620b2c5b2852503421ca457544bf95d221ac13a852508be56d441984bf05951c9e24282131fa2178c2ee801f194a2b3c7e88d7d008622d43938c9913f23e4492a862a8e4f4db47e885110e4e46045bc8bb124a935f648e8ec313f1329624282131fa2178c2ee8867008614a4639cfd118e64db47e885110e4e46045bc8bb1231131ce08080df01b62ec492a8ae896f3417c75083ef20a9219e7e88b50890b12147e88b4914062b3c43344bf83421ca49dd4485a5ea3f44242843f16922b3c6be925516263c0a242cfd116f22b3c25f908f20e61214845850904324cc44434b7996f2599c14882951f9531b694f83671969301e94f837696f3599c6368fc296cf0eb482d4b658b461592546ca8d27324e8438a871d0b8a16b45a04b518a5220e25a4c52905c12cb621f897d11d9219e1d6905b0d22423a41cc86710712c7e149828d052a3da258ec43f12fa3294af8830920b52bae22f95b5277620ca28ac5152ba52626386898895d3414c8318285208d2b6e5748a00951b4e640d88203042607d4165807b1ffd299e5bc91b8930306e4165486790ce3cf4147906e90cf0a4414b8f2e9073414c831829d1e5914167a990f91f861ef486d40e781ce09ba251c9db097a274a0a5c0af01ee) (q (ReplayFast.packedGroup 6 0x50fc0a995ff0eba061434a888728ee229426f89d8855f16bc2b9837b2bfe1a7440e401580820c8403880ad055e052c2d78573287e2424aff833905aa085400f8055002a08dca0a89b70f7605541c08886802b052c2d785732bfe0dec2e0804100e202b415789090b3e0ce4190943f05aa01541a783730d021f3c10a82170b2a0ccc62a8225002a057c1d4949111da2cec42642d59bde43ac76583dd12a90abe0a585af015a15cc0388041042e0ddc0d2943f0b2a25f20d2cc7d021b043467f414b815a052c5c3861b2615053625189d0829702b42b980710082085410b801f170e176c2ce861b0c2a15940a6814b003e0d2ca828525029e305c46c81d71bde22ca0a6c6150c3615cc46483770a4a207467c8a3317f60b22056c57300e2007c30e83ad029a06941b5874706f650fc34e80ad0f761a5a0d2c14d075a18742b980710082085c3e7943f15de143c0ac815102be059463582d906ee271c9f387bb0e12351a0a6c61d170d052e029801f126637bc0d2886880e30104038814b029a091634f92c0829b01c4020814b015e0d2c6d1414b86761ba405740dba59e052a049ce651dfe02dc84740718b5e4aec020c01f00e215ec04985dd0da61b7406d8351029a0abc12282d50cda243420f92890c5e0e14117804103e9107e00f814d00e215ec04985dd0da61b7406d82af2d32091425f82d50cda1b9c1a8890d0c02178456a92f5087d0b562ee85be848b007c038857b0126177436986dd01b60914157c65f23a612e2122c09301b60d4403886dd0da61784508414d812601c42f080f70da6036c2ee8a310dba1b9c2bd801f029a140417b8e0103624f3c1d68b8d0a620cf20a6c6d30bba28c42f080f70dba15ec0a6896b146638049e7862f05fa08bc1578368829b1b4c2ee8a3105f1036e03880930bba007c2a9814d048a024c2ee80710af6007c16a80db083e25acaa0850b070a19b4007863328ea2ec40ab9274883f15ec49085a3076219740fa957d0709036e00f80710126053416a86dd0bba1b9c2bd80db124219743188633235e2ec40a785350679036e00f8071012609140a682d52d321b742ee85e10dce4954490865d0c6218b406d83b3075614c47b040db803e1b4c36e89210c5a18c432e85d303ea036c68a8bc5083e105c48684b1085a25bc2f3845685ab024c0a6969900e21b7436985e10f762964508414d80e21a7c04980710bc203dc12286dd0bba1b9c2bd801f05aa140417b896b2a82142c1c2866d279e003c318947524ea053429a8e3a8a17024c2ee801f00e215ec4b592cf0bc2199424891af0bfa0eb42858f0312fa3e9c83482991e6d140691a809285ab024c2f080710dba0be41a782d4848b01c404985dd003e091428092890b7f168c3324501848a16d404985012d3209140cd80710dba17742f086e70af6007c49081e50cba18c43198d9b24aa2b542df853502a610b477245bf827a1f8419e450183de091604985dd0bc201c412296990f765a6436e86d3003e14042a9c59f0cbd14062808a10848b067c07b40db83ea2f141da409381b6024c03885b5132906f624e949481b706f404980710af6036a0dec071037a024c2a941bd80e2024c109857b048a26543e5800d037a0d4400f859b0b7e17041b941bd8aaa32d40de91e6848b01c42bd87cb001a067c90e8245012651c40e2857b287e265447487bb11d220c416c869780aa351a317d289043115662358f16889f01ec0fa4357876607d2122c09300e2007c07b8553093a069c34b40d98e561b2a049c071003e024c967859d0c3618548c881a70e31024e2d9801f00e2024c02980a903420aa42ce91910c5a18bc1ab40938b66176c038801f0af61a7c966861b0c2a18bc5e88b41191101c603880930bc203620d2d3630ab225c43e3408d848a2992044c20f011a02244da41178b66014a049c09326b6045c0298093034a2ca408b81a5012601c400f82fd00ae1bcc418859d0c3a46446f7844f10651bce08b807100ae0bf40d28093003e382410c859d0c3a46446f7955d26622ef41d295811065196647195328bbf25444bd823f12c913de05b8e7a8877281c433881e834b0694038811705fa48f40499359029e007c3a6834b0bb6177c30a82f191b20cf20d2c0930bbe045c02981a504264a243e580a9001a479c5338d510c3a0ed20d2c0930c3a4c4c0388093022e187486c805700a6007c0d294951bde1c9c49b41a58c3a014c2ed85df01520ed48c585990c3618545a092030a2610ea08bc5b301270364038c01f00e216bc049873d115a144437940938b6a06940cf85b5034a045c04985730b3e1f3c4dd837b00e20bc405785c1003e13dc05680550f762c5227bc4a510624f5c90983a885e316d495141a58ae6167c3e789bb0431045e1a58da311d1024e03883ad01ee4fe461883b30ae6167c3e789bb287e0dec2da850f15de05640a8815f18d64d3416c81a50fae0ddc4e340718d1a007c04981170d7e17842ee80710bc61cf478280f705e235841b4949525120e141d68053029e459400683a5266e479c082862502aa196427b8429084a251a27bc8bf133e229208bc5af0b6a024c07b819f022d0b861708aff09fa2c3a170c4f709f62c0a049c01f012617742f18db08127024c09e80930b5e23a42da88d30ae60b843e79495287e4c2494287c10aba2182170c3ad0b3e) (ReplayFast.packedGroup 6 0x16742d985af0812207c2b28633243e4bc4006883105fa2ec40e380a8903f0cfcb06919325261cfc2f086f50a2216bc9c247f18bc20cfcb069193252616cc96882228fc339440ea901e8f8701340e8872a8e6707bc399474996ee083a30ac4390081176618d80328a9315342a487c3199102be37380ae8ab3176424085588bb33f542378f1288271cfc2ba86d30bb218544868db686d30da420946f39f3649447fd4659ab3a2e32219c433234d13e632c91fe82231a3c0884413885a0e5422a937f08250da621683950e1e3bca1afd31b00a6031a03cc1790fc21d241b4803d06be0bb427c86f306964754021800f00f11f861af86f3007a4754021800f06362dfc45d435f8de60d2c01e91d50086003c9f7835f0bde2a7c45d46f3808a1bca3efc0f70c150086009802102011f5e2478c988f834074996901e8f6324b402b47ad9b16472460547a18ade064c3c688370ca650ac31390c28f3b1cec1a792548f2f1c3c6014781867624423b8c0ff026d1d762b985c30286187494b80f7121d0396072879c8e6707940f880a88e5700b468c469d8bc203da1cfc39f096d16c601585b088bf0c6c9b1845f048656d234bc5b506bd19260b9950d02750e86386946686bf0c6c06383ad01ee0d7c1fd83a10c170ce411143a1a9a60284a93950d02e622c4305835f018e0eb41fd831b0446087434b83330c9204cc8c1869d041e4c242ad928508720e9c25983a08d3b18dca6980a112010d7e1af80c7063626c21afc35f03de088a228d4d3028a028434e435f83de031c1d6804903d2549c1d395db087216b42da831b0d2e03dc1af94d905ee1f1c78184510e56236c19e472b8636573c0934451814a426c54696210e3a298a1afc339063616d40638439103610c40f783ad01ee087434b8049074e16b4a9381e905ee1f1c0a28f0308a233ec10387ad04120d7c5a0445185ee0c6c40d95272a1a05cca6995eb014244846ca82bd08a22202129ce55044e094c3cb435f86361c74aa095e527ca0d7a228c31b024e573c22886108e2305cc3b881348e1315f407b46f3863603da371cdc900de38d236cca1b24111b061b394328a634094298469d91e64c5a34bc0f72b95199e0f18b0a8cbb1c3c38b86f08cb3307c70c4649814231d2323c59f2c520fda317c04d0a61186e5bf920885ab324c16a45fd8d8243347fa82871f19179e5eb92168bbf2e74695415d8a9205722edd60d210636e2267c4cf01e516fe735829d1bed164e7b9829d2275154e7328e0b051238ca298cd4b005e521a292c89b15b9136670a917a811f1364047450f81ee0872285c8ad126114162b791cc8a0338d470782891cd513e61a5950d23aa2db225fccfb1732342225cc8490efe35ca251d0772132413c1c88f3a88cb19642ef445d82c6335a22bc7c708c9107e20485af0b660bf20a9ca4702a6289a1f0c3e120ed0dd66238f931c0e073470b435ba08a020c77142d59ca239241ef8dcc856b1f1c55c425b9bc6096c71742af941626b211ece6f1d660a2c74f418598ce306c1f08c1082a705bc49e412b918222a206dc71d171a0b3408590ae815f15ec333403380820cfc00ac0150b6a00ca02fd07309023cda019c03302a62652019c041042e00540e5805f015e04ac1d281850066054c2be801f01b631e44af84bb28ee53ca019cfa71d56423c83d856f006606543c7876928be06861d88e28830b02bc09583a502a624642be805f003e036c0d08c7912be19241b5818519c619141ad894c83430104057812b02a6246402f81a1067206120d0c0150396010410a8217207e3f0c87c8ecb21d615bc01983dd032a2aec3c394770f3623b43d882250fcd04ae095805f02a62224443412b815e017c0a98041042a0684157836b030a2b545de823d09f204ac96d84ff15c50abe3c089b312fa2e4496d8645047a1b1c58987388343054c3e780af00be00540e58041042e0ce40c28505056a2b546248bbc825713e409592db1339061600f84bf0a5104aeabb812b0c8e270a06dc7cf287e2ce2057c153132a054c0208339015d017e0a989950082054c0c280db055e0ce41d6801f16ee04cc094805f085a4b8c3e78e570e16139494287c11ade12fc15b405f808206141578333042e085400a815301b60d5c09481a1055204b402f87cf28e210fca4892db039246e419e42af88ce010400a821702a6061406d835703420eb40e582150ba61f3c157836b085a0ccc8ed952101fa03fca48870f142a14a47528b791e6630d439942af82a651c43e78041002a085c0c280db06ae068415483ad082e08542e9843f25b60ce42948333026604b40948b7929221c4416d91b90e6a2baa06dc0db01ed06160a98041042e06141d68995055e0b541ba87cf083e12ec5ca8f6f08ae140c51e4457959211748dc87df24aa349a20fc153008227e456d859286eb0b540a98041042e06141d68995042a174c21f92db0a5212ec58e8d2285ab0ce402042af82a6010410b8185075a265410a85d3094e13a419c850d087e4b6c29484bb06ea348a0c2c9b102a716cc00a414ba1c60a2484e40ad886e0cf2038c5170a3614745a740158082085400f80710ae600542f0833b0dd2177437186d901aa15cc00f8c6d2b3628443dd8b4119e500560298071008200541b5814b0b5e0854056931d02a21d1cb5b82af046a1eec10b83770ae6)))) (q (q (ReplayFast.packedGroup 6 0x7423187590a9a1b8430f943e86470c8c70f4763a372253ca0a474982be0b24593473da58e02a239dc2eb24cd1c8627d8a548deb4a7c5bf8d9a8de316cc0cf46af9a5603dc6de46a38396014c5d5469d840608bc38e8bb90336333a33ec465063655fa338c2b508c119b68258f31051641e22acc559052609ec7a1846b1e8d13b627684f5154118ee08d863b062d11de899913b08ee3dca332ce851b96076c750465f8d2e0bf20b0cb2102c20c1a32ec33310d517865d485e08bc7048c93745e1a1ee396c765404b800a012c0fe82250389177e38682bd025516ae81881d11fe90ee61dc8d41100634ba25ad37d10d911d656f84b088e3122440943cd8b6a280a172c7eb2a11083e2bb9598838f076c8e64197854a0b920c0c56f005a0a540ee819680a3014425a90bc80a311d480681811c6e01341078fbd03a200b402883cd2172071c03587610ec61d543c4887f2192124ca4a90cd2ae23b020e3c1811c6e11c40e390c6896b0e941e690b8838f02f48284181879a071a028cf4b00a2060471b83b1090242e20c0c05108ce3d2c0c090c1079a42e42bb8385001e004423e846f219613ac86443cd88e2431c1f28ec0830311c48638181079a42e20c0c475201a01341078fbd03a23d2c23890c7074a42f4a4f81810ff101468288475201a083c7de81cd00a251fc85c4051874a083c7de8f4b006e11c48638475201a42f42c4805120a20734a3f90b9096a15ac86683b11c6e02f48e5806b10de1d843c98e55042a40f225ac20f1f7a11c486390bd20a211d480681cd28fe42e402884b5076238da25ac0bd239911c68288475201a083c7de84b50f0e11c225ac4b5041e3ef423a85df201911c623885e0896b12d41d98e36896b11d480683ad2172089c81e85e3219a01341eb85ab0969177e3c981cd0cea177a2f1c5e11d8211d41078e3d07de432c2e181430dda29aa2f0c3ad217111d6828820f1f7a3b042d08e3703b6178485c84750f1e55c420a90cc88eb414476085a11c6e02dc1078fbd03b61da423a85e1074a42e22f0d0511d82168471b80b7041e3ef40ed898b0f1e1da41f290c70bb6177e1d390bc8bb7013cb4b45ab841e3ef40ed802d0ad606548e6878f017a1fac86383ad217216ac1f68f4b0266432a2d5c20f1f7a15c4a8045a183d6014a285c0b5006512be255804f239a3bac0354415875a101e0638032841f101c10b820e880f3b0420394e31c6d101e8558415214601bc866821320a240f405b81df06aa020c20384af04a70d540ef804d174a089c12988730f55101e2bf84152146067c90e90b91e9638f414785c314e6101c4a844b594724302257c1e5201911d6b4b804f2179105610781ef033e0f262ec80f6863f07bc90f420fa19a01bc760420b89aa4cc20f1c4811109071e1d890b882b701f4019413b956626ec4a7831e825f20b4aea8f5a81bb277c4f182df13d9029e8c082d880eb20c425a4041867e01d402080a701ba583439e85a10b56344a06ec33f0082029c37b821f29b619740e392f501ba399c09d8b89025d04ee03e94d2825f010419f80a70cba037473386f7043e536c3fd9665038e4bd44be91ef251222fc23a40dd867e010410f80dd25ea029cb3286f729b6057c37b813b025e0e9c25b833c825f513c8f740dd80ea0cfc02080a70dee04bcb32960d0b4616b4689871301ba088c0cd8100814f0cfc1e4918122e64b64020879726d601d410f85b5082a07940f7823b059620340f180a7270a1d22053c33f00820f249b58075082a07bc8c081e5059645cc3cb823b033607c42ba960d0b46420c92192d902b6087c2da81c725ea199407e92550416029c0128d53041d105619f804104450f2619f80750082087c2849331130e4b2403a85b50aea144433686df067e01040e392f5044607940f781f11fa2087c1e48173028a547c5d08a7a879316d405f82f127563dc2178c43f12c1083e21f897d12de416a053d355192901062ee85e300ea071c19f960d25ea010403e8145161a534c5d0952722e6029c2da86e10b160bc2020c33f008104ee38688c480eb0cfc03a85730af2088a03ac1c7067e01d42888ec322e6460407f80fd027601f42578017264e16dc8fa85da827701d4761833f25460356019822280eb0cfc1e48223038e04ec2db858d2b360d9c5bf80d5079201d419f960d0d3a01047e887a7250a056c36b90b30e761b843ce8b410ce205fc63885df03f1056e03e864882771054019833f2c1a10542ee91d300ea1a7439e81c702e61a8c39e960d0dce1b4c854813b02b614da0d3c6af041d03560d3873d067e04f403a81c72c1a10542ee869d2166035220ac3c924f1069e19f813d034e0f240e385b72b36163439d82228793538c95181c7067e583490f800f082a0f242c785b721060e9c39e86f4882b0cfc0d381c70d821a5419f813d0daa1b7c373960d03da14dcb24865e87930cfcb0683c90e7a105438a871d0e4219f458886f0882b0cfc03a873d2c1a1a8c34e850a87930cfc7338d9100ea071c97a8b7f2b360f2420a84c3131e10fa03ac19f0bc2144419f8ec3093a0ec437b807500651c4636f86d50e3236da03ac3ad00ea513c38846f58e22010437845e1875a0ec419f92790066525438841c7867e583439f85e123261bd428881c72512088a0e3c1c70bc249e20e3c7f1067e58348c992930b4e) (ReplayFast.packedGroup 6 0x3ce5f98bdf0512309a06dc07d174102ce0bf813303f615d46108d850dd202ae2ec943e812f09740c14095855236b468340698b22355a033c0ab081d012e75880b9211900262489586800b538c0f7831f033e0034008802703fa00147288ee30012084483b835b016e012c89d8069216e2cc4033406983de067c002804b2276538c7288009063e009c108832103fa0034298404b83de002418f80110dbe1862004c3fb027a00140f7819f02fe00242ed869f01b5002600281ef033e442477194e31ca207f418f8027001a0fec89d859320ee02dc025901f1126108415290b7100e22143db84770ee6221c04b4005a9c600146ec8069012a00241f78e6880130c7c00886df00110256a7181ef000a37640348bcd03fa0c7c008800f001a39ac2449245191a0f947348e63012a0a2c71a8b31286203cc20080b3078e0c6c0b540f382620ccc48182bb01cd025610894e31c5a0c7c00781ef012a30bca188aad0a0e0ce40988a4d01861192034d4e3000a38b40f781fd07f6391c0348e6b0b7e122404a898f1cce03cc59d808126a64fc2079c4092346119204ac1fd063e009c00694e31126108415288851c6901a60f7800529c62f3418f801107f615e434f8069012a036e20482fc812b1a7c0f7821f063e003c0cf83fb0af24a7c2ed80da80d31b5409e404b816e07544c78950800b07f40f7831f004e067c1fd804b00d202540798005016e128a079c1ef0d3e091434f81ef05fa1a7c0f783fb284615e40cf831f001e087c06d935b0bb5036e158879705fa490c3c08331034d025603481ef284607f418f80270022067c2bc809501b6426436a80c8812b0c7c008806903de07f4013819f012a036e05b8004812b15b444883e52122423405f80c909aa475c31e83a708ad01a602581fd063e009c0088e9b0c5e01342409247124e1d843b3853b0ada1e4c3be8f07035e03cc15280d12bc23afa025c1fd063e00340f7889308420a940258ebf09020e44068889f1e0e14fc34f8c870506091476b404b863e009c0fe804b000b120400240098dd6036a002c00900d2001400384cf012d00263b387650efa1dbc00480f2809707bc0cf831f001a009c0fe83e5084216441b680b7012a12041c7889f01e614f42a087790ea61e6c027804b206e41f4846944d017d0e3e068904e83fb07bc18f800f001a067c1fd857929c637dc73e838f063e00340f783fb0e6a3c8c96382251cfa067ca718df7004e003c79380831e764b6c05b80970eda19843cd83c70b7207f239ac7e107f61f74129831f0022087c36f87348fc3538c1fd8df703de39f40cf831f001e00342bc838f9e7602dc7b983ef071e3e223eec3fb03de067c7b9856d0c82538c6fb804d1cfa3cec9a280b703aa51ea2edc57903de061c34f87e0871f3dcc62c866107ca460c5798f8307ea0ffca2683f71eee0e3c79192c70fba4a7a1c7c1d5071e52b42ed4543816e02f477e4531851603448dd91d90efa0a943f491e72a12150c83b904506b602dc29847e1a58234c45bf87108e6b07bc30cc69f048b036c19d82fc81b71a7c108857903de538ca11819f0cd209143188619076a1cd4a8a8bd101b60be239ac1c11aa11866310861917a11b7ea258335013d1b562ef8633013e5784a2586df0daa07b48a68bdc8c5f07547584543a3323b8c74d9509009a07543f24067890618bc39a853100ce150c74d4735a0ee150c801462fa08a3fe42a1c56d0c5d14c624180670ada1cd42984067a03e1f84026822700ce1d843cd879303fa150c72a4735890615b41f283a70e69221e1ad8085041644921dcc24f0771024e04980b9017a3aca442c62925951cd6731912d0c5e40b2295c7350a55220e8a5915907be3bfa03fc07d00fd1d763a6862283ff18a40ff44c38af2130a187c75d1e2a00ac70540e3863609bc1878e1101c622c220ac3b10829220636282b290eb18cca4c44eb9a76122c1c2800f002213aa439c79103311ed601b88dd283e2aac3c747a785260774a0f466f8c62123433746d98f6a06a232ac46d0ca91a1e3c78037053e35a21cec55b0739178eb0685e2873300bc630416582ca1b6200dc01b073110ce3a584328bbf1c742ef439f8d0e0e7a19fc33f0f4d1c6e38d887486f70c6c1bd486d86fa220a434d4c51d0d0eee2ba83ba90cf072c60345c78b8e48c2010c021137921861a88a0c8df72ed437d439d8ac60e723bdc18b0ef50e66006839886e334fc1b8484d8316358a416c4390029207e18d822306f608623fdc6e90dce3d9208cc1192a19188e2ec86228fe316b45b2479d8d2e0bca1bdc5c500820dea384c7090bc909ce8b88565037209ca3aec02d006e37c2203c22319720872129c4071eea094c7c683f11cfd094e203875d1eea094c78d8571006602d403e8c3d1bf11d761298f1b1e7a076c3f842538ff6101c07b8e7f1eb61e746fc857f030e101c7ba87fb18be0f941ec83ef1f0a3df47c5943f0dae1b8412985370eb9101e73f83ad0f3a207c2038f8c903f0eb41f58f84902700b40ca91cf0f0e108c52447fb8bb23e3473f87fb07e23dd2401c04f038d1fee3fd8e7f0bb20fac7c647fb875a3e12395c1dd0e551fc63ce8df88f57072c029479d9cfe0ec47ba83b307ca3e123c4c27b00a1094e10981e5042e3cf473f8f291e4a3da405b808304a51d6605c91cc88c7170c26a94fd2c26)) (q (ReplayFast.packedGroup 6 0x10e45ab86df067e50fa36fcda50daa36fc01984390d9e01c46148213030e364c1ec83dd1ad636ec02383a315022ba236ac6d51ad60fc461446db8a3a146cb4f46d983b6065236ac3ad1b491b3e21880328d5f01541d480568d2f0f943e041c78cfe37bc0e390611c463e74950856b074a47340279056838f59641d28697038e1a8e7208e3f07d6372a34bcfc31d0a0fac7e241c7838e439c02781ad0a0a43ec0049100838f15ac0e3804f21ca0fac763467f875a0e9c2ddd2a122f6255c2dd8ec51d0a51fc43c847f09023b3476981131ce516ee64e8661016e16ec2b883f12bb2439a330cfc107e23f122ddd0e121ae15ac40141998b7619aa078c03701e206622acc559116d197e27e95d08abb143497a866a82332afc2ae8225023109b616793a482f7279408cc0a50232014ca69411993ca02640bd8321014a05cc0a2811904d905ee2da89e5014a288404c8a4302e60464934865f16a6105c27491e5240228fa039c07302f5197e317803d018516ee360873f0b751546583855104a6191e14380508aa30a242a8463d9c52423c79b8fa7211215bc1fc43e58c7a0f941f8902c8c7b3a6c1f18e98811b02343ce40e3811a038a231c08d08c518de04695668c5f02343a14619811a197a224c08d0891185e04687d48bc7023438840af811a02ba209c08d082511d604684748bbb023434b40e5811a03922edc08d17cd1706046864681cf02340734089811a0222136c08d04d906fe04681be80ef023403b4403811a100a2dfc08d18dd16ee0468c768b7302346424593811a31aa1ddc08d0775162e0468b548a83023467a444b811a112a29bc08d120505ae046816a8a6302344534523811a26e226ec08d1435133e0468a7a896b023430b4307811a0c1a257c08d0db5128e0468bba88ef02345e84457811a2e5a207c08d17810fde046890c871f023448b4373811a1dda1b8c08d0e450db6046871e86b7023438c4351811a1b3a1a7c08d0c6d0d360468522869702341fb4331811a0dca0f6c08d03d905a60468168862f01f494e422fa43e067c006873c80b30234117805885a30a5412942b1a0da3a8c1f8906484f3446497b401586f600520dcc00f037109ce046807d0f39099e2fb875c84bb029469f9399036223e4101909b00e61a7212ac6770d2501261c080488373007443841b780664cba0c1c08d0a6d048e10f9455017d03ce23f848104a5031e0f085490f95029e04685750bb21b9c85995ff0b820dcc4ca4097a0e603cc96890db012e084476e910306aa5acc72580c726ce02dc80e80a7216209e4153897b0e7625da053d2d10086160c0c3863329220aa44064097a5a2072c82180970372440c10b8edd225a07c472580b704aa22d480e4097a086436c96881cb014e440c10b8edd225a4d9c0f8901d1c9601341138097054a0a9c40690b0814f181482190db25a20c841aa80a721620bfc13c8123036e24140c18ae0836f24bc5708aa911c2137433f41238e764e645708acf2a060c5a053d2d10086160c0c38633101a037c4728371014e005ca7481b71aba1a0492685dd26d5029e47280df101a18cca4892d10086160c0c381230bc64d34ae08273014d06e696880430b060c84b0680f321b609741aa86332922203406f88e50e7644ac154904306e23474a1391290e660234b068ac51666089c80e84cd058606e40db911f0aca099c50d42a99a4a06dc0c2425da1620c8486d835504f21ccc576873b11c255320fdc281238506ce2fa93d51bf502d673a80b51ece06cc1f58f62836707ec0d9424583e24bc2104c0a90f7507ee05a81fb1ecd07f60f2929e83f70fc473a41b3875a3d7205ac033063601f46f4881f016a3cbc0ef81d51e9a3c7ca5980f6816b00cc03e8de903663d7c0278e750052031c05a806b0ed61fb41d68033103e15fc73a807d1bd20c6c7ae8e1b07de5424a1f87fb04a506ce019807d074e031a0d6c02d095d069e1468279051e3c320c2c209040e35720c1c201062e056425a417f83663d22098c2010412162a079c1ef25a1036e0ba82f2819715bc059c29f0f6902562b586bc811b02341d687250e26188c046809506a20d2c1d880cb0a51025604a8ccd016631a43518095199a2fb404682a901b61a7c675856f07620eb45d78cdf009a1d6206dc0951936333204ac34f0696329c02a408d811a05fc1a68351012a32f43d6409581b600ca046c08d01b600cc0bf834d06a203ca046c131012a05fc1b682a90e4a1c4c1a780db0306023410b8211030a2a9ca2883f10256538c62c8dbd179a331c06782970912020c0d6418597e601bc6834183816605fc10b8bf8811b0aa41a783510696074c15389670e6629f4046895282632fb40bf83e5195e337c30e8130816707bca114095812a2fb40598ce90bb204c60bf83ef07b2339466d86ed111102ce0bf80951959025e36c85ba812b036c5e9817f06da0aa41a78351069602cc2bc821707f64874a7182110e66259c5678131012a025c15382d1196e2ecc11380b712d1025e1548cef1976025c5db40b382fe02cc2748183184218740c24183816613a406d8bd302fe0d3c1a8834b12ce0fbc61080f702630aa46218bf2816705fc1a6835101661764079c21d28aa1eb2059c0b301b62f4c0bf82a9069e0d441a58acf12ce03cc1f88131054e1abc1448133191504c65e981331a09) (q (ReplayFast.packedGroup 6 0xffc0a18113093601ac00181090bf21c3438a8a17015e58341f8808507fe01ac0a185190a2e36ac2ba846b02c20efc5b840719956050c24d8113055202140389183021217e4259862d284a285c0af808704410aa61d3808480e3147428c851b169a140c038418d88d636aa0a4c06b00060fc41f78db4820b524c319880d031a160c96880432cfa046c9e782ef05524fd2055c4950c624eba042c00300d6050c1f88da10af6021437383d901563602042c06b06fa0522035c085062e0cac21880331aca021418c832b085e0cfc28c851700d6141c2888b8f0baa2e2a035c08506320cac217833f0a32145c0358b7116e614242e5406b80060c5c0358c45010a0c0c18c832b08620cfc00f83950a32145c0828a50867f0c5c181832b010a10c400f800300d6050c6af94ed24a60e7c31683dd1a9e2d6c1f98d648657145ca6a831980d6021418b83030a3a14641b4843725ea20b46b2811d16b217545ae4303862e021428e85190a360c0c18c842d0a062d3218cc5190a36145c5bd80710a1210c42178b8300665b045c04303862e02140358d5f063204f421c842d02ee00cc57a8136823b140c08e8177026d04160a1846f1ab618c426a83031aca15eca129151028e041218cc4e9027a0c8400183970e0e146428d851716f601c408e83f3085e10c409b8b81135e05d46948b2e862f0eb4042c06b1aaa313c0018143010a3674b558d9709d635646c083df1b41021627494f3189e11f40a185172d56365c2488a3e80d7050c0358084810f010c24d852f0c5d01ae00183a7028601ac9678d4880d7050c0358085a59e3552035c143062e15d404387f90f2201ac6b280850c3a353c2e1943f21661b4c37486dd2c1a060c8c38b5b1bc20ffc1fb408786561b6c65185a1177d01ae18b833f062e050c014804f0db61fe43b58cd5016e597c0358c7b03964b42042c1430fe61ffc3fc87910a3a14640428087077a0f74661853d1abe084c10a948b18f634cc0fd8cf6862f4b3c0a1400382860c645ed8003259e3012001c00318120e9c609400386322f6c0a1800308ce11e42358c1d183218c46248c0d07ae0eba001c3170eaa1f8c3fa875b06322f6c0a185190a362f645f080431942306422284470a7e000c1bf431786322f6c19586db17ca2e7c0f5831686330e4c3f48817082a307418c8c050a36145c40a4393882a307418c8c050a36145c1c9881710290e4e1ea8c0d0fea105460e8319180a00e41c9846701de050c28e851b094218c41bf8bd907da14ec5f08c230716061c5ad858f1811105618c8c0500720e4c2338143091a3064b51875b0fd2029c611856906fd0f5618c8c0502860f5c61183d5014e30721eac31907aa301218cc39308ce0c621c9c415183a11f460983b3074e0e4a20acc13082a0eb460244158902304c20a83b3173d105618c8c050286146c28b96ab1832131431888170fd254042b483af8f06308a18cc31918250e4e5cf822b18110c661d18c0904560ec45cf414382860eb41c9422b8a36145cb3886da82870c641d7822b0286308c1f68c1c875f08ac602433f87662efa18cc22b067e301418c8bdb082a0ebc5cf44158912146c28b96af2a110c66115831917c208ac01d814318460cfc1d78b9f2a121fb43c891bf02662ffa1d7c3b307250c66115833f06323064239969b0eb61fa4a719509173d0c66115813306320ebc606431984562ffc24783930a32145c26a820b0fb23124b098beb06322fd41b682ff0a5a2c6a1d7c22b02860f5c6114393982608ae11581431b420e4c1f98d9c872708ac19f81431b420e4c1f88d5487270e4c6cb84eb07be36021c9c3f11aaa0fcc6ce839309325aac627439387e235541f98d9d08da5a6c40887912512320c9f5883f189e04cc489432b8a3a146c1c9430387be0fc46a7422b82860c0c1d68d65006a0e9c6bb8143067e11fca7f87e307661d541154303875a0cfc28e851b07660e9c1f88bbf1a92013c1c687f90fea1e8c40b83df1a9e0c0c233848308da11ec99c8c451ab6357c564820b19ee330c92e81331a650c0e28d8517098908ae36d8bce83ff0ecc5e341438286068c0ff85c3074615f41d7851d0a2e00cc21884392a4e242c03891f9096d07fe0a1833f034615f41d7851d0a32145c0198431074610e4a93950d12162d5c03892911a6e26940828459247e2d145b18b608287050c0d1c35f0065050e0a1851d0a32145c019807d08620e9c21c952700e22d141818b568293304c6ce83ef1aa9050e1e4833f029211fc6888c050656050c63d81a308da356a0d1c2131986119c20a8d33052235542318d4f010e16f440087a30f7207fc53a8cf682870cfc0a4847f1a22301419584151a660a446aa818f034608643c685c50fa208ac35f8142882b355410b82150dda31ec66181a30f0e1fbc0438d4f0b86050a195c33f08fe5aea115c3550655068e2b781d92a0d0526019831b17de05241158cdd0b86105466a83ef0346339a20ac3ad19c108ae1ec841519a905265f7837b1966174c10c86d519ba021c2de88010ffa1e8c3ab887d19c20c6c1cb851d02921bf428d8517087210c45af83d9045633548e883a319b11b562bf831b008250fa19fc33f19221b546df8da507660eb41d3861d17aa35ac6bd80f70ae2013c3958d2c867f1b546df85d90daa36fc2bf8da50a3a146428b80330d9e) (ReplayFast.packedGroup 6 0xdac294447b806a4b1a239c21d08c74a848bd9659289a16ec3328c9d03b6198222dc579043911660e585ad0b6a00cc0e343bb82324a820ccc59103120eec0cc4239813208e21d1c129025a05a21bdc0df1c4102be05783a306f50f5601d8eee879f00e401b93be86f702bc1d38533091a46bc90c82f70a6612348d79219015e0dec22392552cb10e8e1d3931c86f7125c1d18532815f0f3c05792f506f50f3eac092f5091a59ac966437b891a56042fc92cc84bb215412e4341853e3872036c037068201b21b8c48311390d161f383cf21090c4658084bd16110b66276834515390ade0f6831106e109e6ad48aa109fa2a4a10cc2950f11022e019807d014e022c10b8648811704ec16c89b1006601045b487cf00fa1b3c05382192a1a549c0b98145069e0ccc5a994d32922028404583a91202176c02a9495056d0866019837b043104ee019813b00fa029c324413b806601f4a868217088e0b640208751136251c45b487cf06f6029c2b983ad170e44d4a1f8279056e07d457e92550276598cae742d9936200cc02087cf00fa1b3c05384472cde05e48fb89952a1a1c34385813f2a4e022c27283ad074e12dc22d8da881f309d435740a7814e00cc03e95272a1a0f544d893a500821f3c0a281730b6a0eb42c982d901f204cc704881e81f301540a288f3131e09c410b855101f2348a1eac041132a00cc020947116d205cc218807d088e030ca8680a30142022c1ea89010266144c40f857f00861f5c69b43d5806610c40b9807d2a1a111c4d88041274a1d440a2961928e2263c10b8b870ae607d42ed83d50ec61be2223c4470e82112e019882d06bd111e9738032886f246cada8251106510ae26f8a37083a2522209d3d511550ff6361910e84971e4c0668c2d2791021615282fa806b16cc01a874d0e96188438685d90b5e17dc18d824b074a4f541fe8047043a460c04285e087fb0ff400b8c3e87fb014c00f93e51066015c6f7424b806a1d3431085d90b5e16cc02b9658806b17642d985af0bee0c6c8e380350af20ecc1d383ad086e02a41fe800d0086479c3e39363067a20cc251884d25ba0544a828c631236092c95043fd8b66487c01ac5d90bee0c6c00f859d043a081401a85d9238e16bc10e842f230617641d684d887b328042ea8a04830f27742ea89d882b7056c2098f4e82b73cb40c38f0f08963d640ad83fd1bcd061e2158f5308963d6430e85731ce6056c6a28447030e0f647a885c3111242cc10b86bf0dc21b5c1298459030648fc1d380330c2a1894a93851118a21bec2f9445988563d4c223844b1eb20df423384631a1d0ff61fe842b1ea6112c7ac861d088e51fc2338ae51a4d112e1f88e72888f39cc7ab842b1ea60fbc1d68f4e8827104c215ce73082e068c1f58f58882b06e4a184413875a3d4a208c1db017a30f2142c29b05090ff60ed81df1e1d0fde34a84dd00690f8e18985c087c30f84115883487c3380ca788ddc844308846ee81cd1bbd021616785b317e202121ebd1550d8a455a1eac5910ae6253a1dfd51313b90ef621785f50eb9041624e8104875f189c477439f88c250548eb438981be0e221cbc0412cf90e4e0ec829328210e2e96685750e7e104c65f435b817e171c680434589f62a6a19fc1e127a10cae2698d5c8633088c10e833302660c5ea2a80e8860f126424e86ee860707b4901844a86033d4c87c885b21e50bfe016962e846708cc10e42ef9ba2396405d8e268097150c02542d194e202f427b42c39cca1b0c73142bd9dc23eba154ce8d016e3eaa119d28d0b9e342431f422b85260b42110c1db03aa3c220ffc1ef05f9063615e82c303e9058692d80110601026611280992231000e00183448293000c3c24143828630947d04143807600dc7984109821242341f090948213042483983e720e904261f18c3a81cb3cc479a83d71e75021e11985b8810b16bc02b4071824e0ae425d406b8856183201ac57506b6159200ac001248d001e01685ec800700541548149000601ac01a851d0a32146c2358071088e1114003853f11ae0e32038c06b0552052400a846b000600d428e851b10161d6c3ab87e9174e0e2a00ac2a90292050c0428109010e01c429780e5002a01ac6298481045607fa072c4d5149a03920a4c06b010a01c4001843900660fc46bb408780e2021421c808682130584001806b07b20fc46c6808500e2050c373882c810f00cc0a4407180e2052404286cf195501c665580850d9e01c428b851914a101c665580850862021c28485071956021421784e9000601ac26a83f1002a01ac1be81430c820e5c38387030dfa145c62d841116e62dd430492390d95005603580030286147428b8071021206341ec83f102c23634a4586e719fa04cc3338d3904422c6400a82ff19890636038818d0285088603880850862021a0c6c49b02c301ac00183d907de361a084c071010a10e4043c06b00060f641f880331b1901c60388087029102be25889890965021e0388143010e12542ec8143010a170caf786cf1bc1021e0a180850b8602bc2bd80870c6249dca1380ab09b6583418385f1008257fa043c143010a01c43678086815f15ec36e861f0bc9021e2e1857b1bc212d42f24071810a01c421680710286044c24d808500d6000c28c851b0a2e021c5bd8b6b07e20efc21790b30319021e042807107fa))))) (q (q (q (ReplayFast.packedGroup 6 0x98c07881f506d6164492a81c900e61162078c07904c64f0417b4079808a03c402181c30b66143c07b807903d203fc9d582f081ff03c40218045038616cc07b831880f3070c01e85dd00f23482078c1c3008600f4022800d03ea16440e4826301e2475492a813b08e503c6131803d0086070c22c954f038600f4021803308b2098c07885ef24a903c60e1803d008616b400681f50b220724019821d045a340ca2d82630b6603c41b693a50ea103c601e80430386098c01980d508b200340fa85910392087410085ad01e208140228013026628d41d3847501fe184a078c01104de070c0e58043007a011415e866b08ce0d4450b8467008600f402280f1055238321a8d47f04f638c405b8eb681e30d4405b80f107da381a1a8d53b1d1d0af610c85d7016e0af4181c27f1d05098e2da81c383864e9402283c90386010c30541c385e601540218045037a087401e8462837b176404541af8fbe4e920d1c3ff060506869a28f73090644ea0cbc88b1f29042610c82d680cf577c00f8066820b17dc2fa956e81e3383ca3f8e5081c74f7c1c240a581c6029407340b58baa1cb432280f110ae182437f80b481e31914382870110a21a4a05ad2390d9902ae8c185cf0b7d027e206806701be2b32036c09f2a11017e05a95fd052609f47d940379cf243da000c109034200dc84781090002422402088fa8003017c000905b01561ab47d38f370056042423780d30f4e14fc477919c800302ac79b806d00be416c0328001006e423c08481e5200203c43b08755020a098c844410589220e7a078c06d03ca40040558f3700be416c0158c6080db04240cf80ab1e6e04241d88e290056017c82d8fa70d5a0694a0881af0f1d017e0848037211e02ac79b855f00be1a7c7d3819700da36bc08285d9209a4234068856b01e101b608483b11c520e9483d804f01563cdc2af8fa700be13e4036419781563cdc08483b11c52157c7d3805f039607a4800804d00d904260d18d00820b18cc0c485750d3e07a41c5929e806f02ac79b81051f4e0a7c2b7803720e604240cb81c3037a13e20e1c7ab032d06f61c89639209a03ac8444197806e41cc0558f37020a248c7d34109806e41cc0828fa701563cdc241905b28f202ac79b905b020a3e9c241803720e60a7c5be87ab1c5100de1d881051f4e15bc0558f37053e190401b905b034a530434889c70f1a18f400087c9032e475a01bc0ab020a190445280ab1e6e04147d380370b2207a4084868d1b5e17640cc82a50572237a0ccc1c31dce0bd2084c0ab1e6e04147d3856f053e00dc2418d35211203ac82680d1097250aa082c105008e0c7c0558f37020a067c82d8691052e0f32082d0730ada02ac3208105112a085c68041058156078c79b40ab815604242c28043070a04240de81992002068c8468105211e119c24984992112422c313864d108a1d54131c87f233906f6082908f01561a441fd905a833322d40554109820a423c0848e29015641cca8487ed0ed60fec82d8399116a4002082c1a31a0202ac9b3900107f6416c96881cb020a127482683a501de41ec1538b368213538c055c0ab21120424235846906a241ca084c0ab21123e9c084908b0332416c0de8263211e189c2b7869102ce194c714884907621fac5ec907284c73e9c084908b0332416c0de80ab2112098c826838920e6137c83d8b7d075638a2131c10921164b3ca458d00837b0a5413d828d211e41348348575093621d20ccc389037a3704084908b01560ed413181e90332483424d84ac84c741cc7d38bd90fda1e442b882631c5106660f481c1122a48346698405033212b21c4c10906a3513c84541bd8212422c2478fa70212422c0de908f015642243138dc11c520d448d8908d28ee0f221a8cfa70ade00b4439884a837b126c34f80410cd5042674b80ab21123e9c08481bd211e0ec43138e2902ce0d4482d41678ade0a5434894190301042602281090f66423a084cfa7211a15ac05590890c82189c36183b11c5222f482d81090f1e212491586550c9a41a4256868d02ce098e003900082cf037c022859103d20ae41c48daf222a4b740e14109815642247d3908d0d860ec471488bd20b6189c3fb880f074a41ec02794cb095621fc8268445071a400406f8421099613341fa8cc9002e059c84040ab8156098c9558108815702ac1a8c04106a102ae955905b04c6422c7d3907308f20e5ca3c90bf211e0a34055906884c7068c131944f1f4e41cc01d90ad211a423c5ec87ed0f2246fc247c13320d10e5e0e580530349098e1cb92cf04c641ca1cbc631091e1e0a131c11310d903be318839680bf3e9c077805f1c2506462a4929e813f1fb43b5839880bf3e9c143904d0082027a000d04d04fa034407781cb00023e9c0c890730ae2017ca0f4191a09a38a40008fa7005609f40e582630f1e0642131c02b039606be3b4945f2339000600081e520010006826827d01a2072c15380011c5200ac026824b1795000682681cb03e23e9c1d882a704fa034407790730f3e1e1c3c78793019a1dfc1318545035e017c00044dfa9964b5c5ec435180660c6c03e80f7259e1c242ee835089b714349d8424785220a3c129408b8116068a09dc5d90276068a0bdc17b1482091c51044c58b6a15d425ac041298905ee0bd8b94894725045208a2109434cec517447d8e72) (ReplayFast.packedGroup 6 0x10c64c40b5a2f659640ac81cb0cfe16d40fe85a30b8e56c495083a7037e066c1538321274a460c20b82ad087e2b1c567825f0a5a191405a845721d2406482096150f2a390a156c4390c22573c5f18c2a82b34a84b2c917b17360ab409fd65925420e9c8bd81bf082a164409f83ff0862100496d8ef1263e082c23185cf09ae15e40fe82110aca0cc447484050c560e2464f8abc827f45ec20a92a12cb206fc8c18ae3027e087426a81fd116a22dc08c84ff02b24bdc21f42ad855a093409fc36b087e04fcb37861a855b10c410dd3a50f75029e0df821b014e2ef210dc0410bb222220dfc1bd12ad06be1d6915282bb03cc89784831ed9055e1568236827b2e4c4a54139805e15a4a43410ba98a2a7c20341079b320d42044c70d2be501d62d98049015200d403440498d3e06f42ba81070aba042c2d981f303de07a42d1804111aa19a4a62866b0c5a126c24b80751036012423b8339043a0bdc58b82032a820d6a03ac1070d3e042c020866b093615d446a81e900ea20c44344075820e1a7c08580410cd6125c24d85750cd218b47b58a9f298a168c0f481ef03e616cc2ae81bd02ea0bac47392b50e1e114410d807501123d049d595f68217041c34f82fd02161b04ac2935a82171a7c28884092581041e09c83390aea1a7c0208a9f11aa12d417b82fd06da53b434f8139008219ac17e88d5153e15d425a82f706da053c0ab8771020e042c01281ef037a127410e833304060c5a09cc69f0aea583409c82fd03d201048c0886882731a7c020866b027a15d434f813926b616dc0f7849d035d04e60ba869f0b46057417c93570272512c0df44079b36495204ec09d0bd2481498343cf879e3c4a17dc7bb00010b4e0de86a3075a27ea02dc05b07450b0e6cf811881732bec17d40938002096c16880b901260a7c74041cf85863982092c99b10fd01ee16793328067014c01983b3075601ec03e83b103e24864680821d1b6614a203dc4470067014c2da807d00660ecc03d8053000207cc0f581f100fa0ec48f793a72862596439c94150d8d01ee1d9807d076225f41d593d502c6370420380330d2e01ec48481cf29c6049203dc07d076625f41d5803327aa007c1d8807b0b6a16b40f885a31a020b4caa08ac085a700744be93d51dea21646808af30e72550410e845505a5101e0199658820b04141b941598bf62a2c2ff859a814705cc0ac80a10146240409b44058cf618fa1fac96104390efe009938687534e6c5699398873b1a749cc410584de041407341b38b664f440d9438b8b6616bc1c543978636007c34c874487174d6c17e407faa2a469a01ec03d089201fa195d39904060caa0d0c1a129c63fd21c4ca69006a04620d0c1a11b8244020d0c1a1007a42640ec83b1227651fc2338c992c65068611583b1227606848869098818f031c0068b4685af0a948c5410985ae0424a9a412f825e145213cc041029b13a41c4838b04f20e741d483f509fa258c0bb969d154a59ac54389db029a0efc1b4839687eb0ea41ce838b04f20e242748a7f12b24fdc68f969d152a4cec544842d29e50ea61c5955704f10e761c5839d152e13c454e439d89fa13d4548438b89d20e2c9e2838b09d20e7416c438b87520e2c4ee43a993ba0e2446689cd07524fe44ed89d90baa24cc2a789c7079305b4214897f0e0258fa1d4d3f900ad0e7619c8898872f4cec547438993ba0e241c5c4fb13ad0e26274840a870b247c02b436d83d216b45fb435191a24cc218ccd8f0631008617b8fff0042478c0b443199bae31347344315803a3cfa189c52101cd0a9e2d988891981092e06882a704950a161429048848f1aec2e841b38b6606ca0bfc00d02fd04be123812e86071a0c1ce41618922058217fc17709b5029e30e80a685e300b436c403b80760bfa0fec57903f900262c080088037006400d410586360412077c49501dd0b7e5b786f4822304440f64077862a01da0a5c21902950b1e2ba85e2857f16a446542bd9496094451142a9829e057c2c542658aae08641818e9084c710b49ef41c99bca59020dbc74b063606da0e1c4fb276d04ee397956a81ff16d40cf40f98ade15ac8ac40f794c20b7c5024043837a010c0398133008a004c06440f18b9217341a540e98de60a244d440d59042127a060c0c104322f0c7d74073903e0352009c04500260f24009807300860114111821d06320ccc0948133025a03a474482bf045a05a2045c15f15e1004e0de801280f30c6c04540138086011403c8013044604cc51a4079808601cc00885550d1238842c882c680274e94006800f008a00f4021807300f2004407880f7006a004ca93854e802700340078045007a010c0398079002203c407b8035002603fc10e820105920ea4342813b01f219fa09dcc630086087401e804508c503fe03c8043043a0804111807329220b041b38129025a2182009c03500860874100807900e600f4009801106ee19fc07f944b292215346d38ca9249d03fe33187b081ef071445d8d0901520b14a9387ba81e308742ad82051c420714054826516fd01e60398043007a0114009800f03ea06c42d985b50b5a550403c80f10446087407b85cf01d2285c26c40f78446087418988bb1682101c3a840f18b6a04ea03cc073007a010c0fa81b1008a0104225831880e7010c01e80130022003c00681c300f2)) (q (ReplayFast.packedGroup 6 0x41af83b103ea084401683a5066e4e94294402d86be00042d985b508fa055c4c88436804301842da800125560e9401080490762177400f85b3008a0c7c2bb81290b4604cc271802d0a520d849f8402d803e00040de8a1d27aa2644a2c81b9119e220cada8f03010200b2010c5b5008a0ec42d980490bba037c2ef92ab09620efc24c80df0bbe007c0948041025a53cc40d873927e206e4010406187620124022831f037a4aac00092bb0d1a16bc1d289d90bf20184016837b010900b67f28e5f205244fc07c802d2046020a042c08514ee12ac7ee914308da1e82042c553204602047f5902f228603e401680838b12213c40140818aa611b40408fb7032e3f72040c0f905120bc480583052175018695d92ab0b5e0e942fc89d90d4215dc03080010092158c040863f115a1ad495580452d42119c24c96b705b240ac0d78083228102060de83bf01be1c6c24c8307029a455470285d5153101860de858d0d3223c42db40278016072c013819f0762018404084f88107222c862408181024aac0248577037a072c0c48591010636bc0cc82b9227a59a4311408381021a840e592ab0382465c2c88189009215dc0de804500020334463812d0252367c8cb81cb263a05a42c981e71dbe03f41614061804e002c04180452d42072c040819f009201142c89197019a22e40de80850762126450288a300c2076c00040cd81be0ae488a80db06250236b5b933f1b5d020e041800a810b513c37b408383960ec40cf84f8810300040e583b1033e0432030ce6319023912013c00b2946009a014c0110e35009e01481cb001600043d581a509f206f40248061004e076c6f88e65053e4fac24187870f1a1a1c06688371cbe02042d780eb1c66021440340819cca36bc08c868d0916073c328406183963b9c6cf8dae804f072c0d2830f09f23c540248feb004e020417a85af00c10206024808c80c3153c00040298396002ca51802900a600040ed81cb034a13e46f8804923da399415282b927d606ac719402983963c541d881a509f20c3c02491ed1fd6009e15282b923b23eda005c0270016107c01a400b801606f400080830756392c01382250b1e00a42618d1b1fa644bc90a802d03b606544ed87870d221e4c86d8061203a013490881a880c3002c041858f0052346c89780010756392c2618fd303b6276c34890db037a485401681950f0e0334013806123164834152840121623db41308043019e516c8934029837a44b404180270016163c1af801f000216a40148acb27564b6c30080d1040a0164108838f0ef644bc440910280531a34005802706be007c040888d0052010c0ae88b501a105760dc84d306064cda068c68d1fa6020c000800b0756392c0ed89d901a2436c024835f23164834176838881a3000400580830756392c0ed81bd225a15ac01681950f1a1f243c7876906a23184128901d05ae0b9a014c4a9001606f4896800101060eac7258f6d00523f4c0ed856b2ab257244ec87c30f1e1e34128901d10321f248c584c7054a0574173804921b500a6000800b01060eac72581bd06be0344024831f005205740078b3b130647bc5e4844d02d60f2a068c0010016020c1d58e4b06be436c0ef925f1db9020600580610101025e02188fc8107002c1d58e4b0002025c0f28fd3062e020c1a84097804e4eac040c1bd004e134c0dc8c40804f00041af800b012e0b3c0f881f3004e3f4c068808083e70eac9e8820883e3009c7e9809701020a54149828d04f644bc7b69103272642c2040c097059e002c1af800103e20eac9e880a9010107c61af80010b661f9a04bd0db03e207cc72580271fa600040de8049242a07a404b41f1a1b606f40249215004e3f4c005800107564f447258097a03a473c041c0b71db9009e00580010756392c01390db03de0cfc014901d03aa271a013c00b0756392c1af8001059e077c01393d101523172013c00100160eac72581df037a44b40f2901d009a020c013910304223b749079043016e3192041c1e5203a16cc00583ab1c960d7c0008acf0106084476e9043016e293a041c2cf0105022655191ee810723841b2836301121b1a013c291051e44bc04b8f6c801710142d980270106436c1da800b06be000456781f11fa6034614a827b225e1314858408383e60ed2013c3b504da07cc86d400b86da101c0f7800b00a6392a005d11b009e0db420381bd06de0d7c000921f07f6012400680271dba3db489780b70052254443d81d5203a031c44990b1080203443db800b010636cc8214029809244bc1fd8f6d1dba06f4896828b053a42c488180c7042200a4821440786be000486d84071dba102c72581df24bd102e203922706d9101e1b682252236072c0f281f1203a392c02686750f321da40008edd241e51a2202c0530769100615282b9100e42c21c4c9ab16750db69ea81bd07e90c5e2b5831686a3076c61e43318092177218bc1bd225900a680e804d0052000405b8c8e806f1784351835121ca3b2c01b833121ea5664275831686a30db4275835125aa056a1a8c02b06a23b3476384e10956013c20c8427299e0e321b6c36d07d60fa487f436d9da20f9c767435187d6439c01890fa86634394765803721ea4b54245831782b600c487941c790ce071a156c9dd0652271a153c0f31e26120c7ed427f886a0a5c13f8f2a84bf) (q (ReplayFast.packedGroup 6 0x2844e3400d802a00e41fd8e7b00923bfc244831f001a00f44498ebb054a18a41458c868073538c0518eff007207940368e7b1ba63b2c14b81b50001028e01c859103ca01b473d8ecb002a0df4000848129c6374c0ef89d108ba06f401a8efd23ea061a01cc06d1cf63b2c2bc8e990002074c01c82451ba500e600a8481000200e402692470ec21dac3c987ed06fe14ec2b48e551dfa084c74e406d9d96538c6e9801500da3bfc9b380ef1d323be40de839908d604e477e406da9c6374c00a806d116a3a62050c1d5000100f60f080c6802b0054745803d1cf6028477f8483004e3b741d880cb1ba5005600081bd1dfa3b741d88dd3007a39ec0508eff01463b2c348856707f23be42418027002a1b0c77d848b13a216cc0bd40a38abe3b7200ac483052e1a4432888490efe1da400a40a19dba028c1d88dd3007a39ec0508027009200041af919528be1d843aa879301fe02942d981e51d32474433a84a9044a11f2052cedd033e028e76e803d1cf602840138e8b00923b2c00083930f1e1da41d88dd328be3ba201ecedd259e00f476e8027005a06f477e8ed51dfe159c0528ecb0d220a44051864f10961d7c17483550001028e31380a2814b00f476e8027005a06f477e85671daa0fec745829b03261e3441b865501474aac77c40a180560ec46e9408f8876254202fc05f034e056c14c82831f61021e25f821d040e30e2042c2010666046c9a1863b1c9d01f60cd819d03620caa03dc46f08da094a03cc117006501567458fe907e63f9a014c02900f21a6434080c30b6a015203cc085039601e403e80c300521c74020870d08ee18641d683a7010e16ec04380290e1a01f4061871d008211dc30c808500f610e420b831b24aa0b6ca8b825d01420372043c02908621c7404281e5213601e403e80c300821c3423b8619075a0c6c05a80290e3a02140f2909b00f6030c0208439082e0c6c16d951701ba3c0c4ae80cf123501ee03d80db074e12ca042c07900fa030c014871d00821c3423b861900ae0c6c2188b6f075a04fc05a407b80fa051401480c300f61a0434c808500ab01540208079075a01f418d8158810b16d403dc07900f601f40618619010a00a4ae5950d2a4e18d438e83ad0872105c18d808724aa0b6c06e95170d16023c050c81f06420aac48d408f83ca15e41628da7073e37d490982472722470455e408780f201ec03e80c30c3201041d6831b086202d2042c041018601e41d6807d0636015c0ac407b805218d40208695259900a6020807900fa028ca698145014201ec094866f00f201f40a294d3014201ec09480292a1a549c31b81730146572c02080c3075a10e418d80850a0e04441e286690b6a45ec2c98384810b010421c85131b120c2c90180f909cd01ee03e950d028a05cc02080c308720c6c03d8751010a16d42c94085808210e418d80c300f61d44014807d29a605cc051952700f20eb416585b500aa45ec0558a4d043e141c26a81331a1e0eea03dc02900fa534ca9380c300f20eb40b28085010e01ec357917a80f700a403e9527018601e42da807b0199021e03e952700520214164814502e65434207408580fa534c0b2802901425434a93834f0c6e05140b980a300f2572c02083ad08720c6c04b813511e6029490985310596004404280eb0b5a048443b408580fa05140b98592805301f4a6980a12a1a549c1a78637028a05cc06180790636021c02482730bba186409b81ed010a4b1c047821f059a00a490f413780fa030c02486a10c3104a62a585832b99021e02487170e1e01f4a6980a12a1a549c1a78637028a05cc0618079063609cc2ee8087059a025c47995c50e1e57ac10e87cb002214c208cc5550b224d42088c4cf0cb61d4207cc431078d03ae2ee8980814701e4ae5807d2a1a549c1d6817329a618dc09b80a10146097c37240db80fa549a068c3c3078a152c4f340c39b3e05e403e831b01a22dfc1d395270186475490480eb05f2549438684b701b503ae0bc807d01a2475418d8b7f018648241d387c701b701e41d6843908be02fa068c07d06624e92067c329055503361d6917a818b175459f4085831602142e0408f88620eb403e831b0186143c40f80a107c5021635b934e81073fc474683f11fad00767f88e8f07de3f6200bc82f011e0f14b098a4d02d2005c00e8110810317540e4403d8102002c01681bd01064b3c01e83fd2225020e88892cf00790206005802d09324a24a3b8222807b1b241eb402d8016009c01e802c80bb164423d85b6807b4b3c01e805d037a04cc1d283b10aee00dc34891571dfe0fcc8ac405d807a1a340f492ba807b00f4955804502660174040812d276216d42c89197222a0e8a040c1e913b501760c49463020202041a6808300ba38ec19c82f680bb16649d4805d1d29020e18a833d0b6a055201ec03d041d020609994f2807b0e942498499093a06f401e8189008a15dc45a8591025204b4a7993b1018a138c04085b30002020c15a85b5274a10da041c109079902064ed808d11a639b44ee85af05b227642ea9154807b07ac01e402d804e002c010c021005a4a8c09992ab06be007c030821501024aac04188f1074a16bcb0484b126c5020e10d8000810315dc02289910372134c1d288cf1aba4d8c0aa865d266e0afc24e83a080c306f410e402d804216cc09980450aee) (ReplayFast.packedGroup 6 0x3cec240856d213200e41d3907d1d6202fc0648031212218c4105848d268e087a01cc00b000210a42138a4127be295a01ac00b20ee00bc240837f0fda1dac3f48817070e0194002906118c2400c2c881fd076a1a342648527015641dc05f83ff03c6058c14b90988017107c005401b83da015487f400b801600d41d685b3037a07cc05f400b806a16cc0de800b04ce03ac1e8400b8036002c01a85b3037a2ea42d78179083a022201ac01b006a460c0304035881216cc01a80d10072003c1e386b92b860d2c17e40398b66487a01ac035007107b6274805507b60f7487740a79d0a029c0f683ad001a06f4768856b08223a82053c0a72cb20e9c10286650b75081603283b305a5080e03c82d283e700d407541f1853e056a0f6c3b105a507ae0de860a83a306f48b34029801600a20e1c503113105fe00c817e82bb01f40ae41a1834239aa002c1bd0009068e0d18522836b07444094105820a100a0ccc425038501ae127806a8313108c1dc41638d3606d208bd19b0156000204cc21d0132021a088c5d514510406021810081d703ac0f8805281d703ac0cc8243048204fa029c05301d60444120824913b243640c4411180a6044408b90d90331045e0c4811181d608fc05880eb0486014c86c813e81d7014c03e89c503d607b407581f321b20444171812121b2044401c8041022e0ca418e8fbf02c6073480741f383d607c6029838a83db07ac029935b1a1a27120f5c0ef138a093c4f5405383d607c411f81ed0812014a0f8c1ed03d6102468680ee83d707ac0f6c339049907ae2048188803710bc00d41e782d25872073c41b01fd02a613782710032397203ecd9f00f90266073823106e501f62d7815880bb026411c881d0d021d22029cd0b016100de0dc8cb50606066c227401b8b5e16cc03e85a70b6606f42d7800b00360ec41d28775077a054429c81e7006d006e2d385b30b5e17d400d80530b66017405441e7981e109c0bc407f845a340a01dc3d500760f3a034c069009501f60de807e805300a417d401f803e01f209ec0290279078601488ea8217007c08541df805210da0eac01f0751027e00f809e8347007c0d141d3805255ba0e7c0290855070601484a2836f00a422c41b5803e0fda0c2c01f030906ce0148b04835f007c3f841ab803e2fda0d4c0290565069e00f82c682a700a40a941a580520f4a0cec0290fcd06660148c5c832f00a44d94193803e47e20c5c0290611062601482a0809700a4025417980521b420b9c029106505a600f86b682cf007c5194165803e4cda0aec02915090566014854e82af007c8f1415580522ad20a6c0290a5105160148940827f00a44a44139805225e209bc029130904d60148936804b007c0124129805224ea090c02912c9045e0148974822300a44b4410d8052268a084c029127d03fe014898c81f300a44a640f58052269a079c029132d03be014893481d700a44b940db8052251a067c029128503360148938818f00a44a540c3805226fa05ac029138102c6014893c815b00a44cc40ab805210fa052c0291289028e0148992803f00a400f40a18a0e2262014c02906bd024682a8fa103ba3892047c5790b6d022635989ce80db2e14530406994561284520403f945600a402580ad12da094452082bd097a00fa02ac3db07e6325a025c13d1281009e2d58e6a8043440414490a0802b0b74619400b837a008411181bd0042002c02a85b30096009c13c804b004e0054016800b00423e0408b800b0b660c6c047400b8112045c0368021037a003403480150096002c013802d0aee3e0c6f8825307be3de42758f7f08da189c0b38301043a06f42d9831b28aa02448c193312cc223c416882330bea10cc1cb8453116502260368021037a16cc18d8f15005a0df4034801500c200048f7808928aa0c34232841f021101b608b81bd00da008400a8fe922b20a7c9f5878f0efe120c07a407581e651fa036c1bd001a00841f8800b00da382c53684eb1fca00c41d28fdc80db00341f8800b07be00540368e651cb213ac42d8e5e80db15ac00683f1004e00848b181950f161ebc03485b30636181400080b704ae0d4c150404b8ae20df408b81bd001a47ac1f8806d07ca012c8e7406d837a008403481b307e901a601085f7037a16bc2d9806906fa0e94013806d036e00d44788c01096e590a036c069074a4f541be80270b660ec42d781bd0636007c0068381036e087400088f10406460c9f288b3016e0bbc1ef8e6280d317dc0de8a35044600d460083f5016214da010c00d004206f400286f107e2002a010c0210073538c2d9822e804306f40068021008e002c01a83f10009008618f8034802b005402480350b66506c11740158aea0c6c00f81bd043a088c00a80210c6612d42a085a480430004024810d0b6600d40de88f100ea01a40108525138d00560de85b30002088c10e8049006a15d41d885af02c628d404484b51186285c292867c801b06f400681cb002900360068e8b037a014c6e98eab03b6005600a800d1d160df4a3f887908fe12048a48a351df23bfc0898e7a801b01b4006803907f639ec0248eff063e004414e828b1daa3aec199826e801b15e401c948d1ba6003474c804d00923bfc1fd8e7b002a0a94036829d1daa08440008e9d03aa089c0d482e50f3101b60068e99007215e4a468dd303de)))) (q (q (ReplayFast.packedGroup 6 0x9441ae87db107a34ba040c077000650249fb841709d202d409a816d04a2020203bc1bd000604d497a807701e6023c57c4111837a04d40798251003101de001806d037a0c9409a832100ee0444047c251011d01de001817702721d1c08d939102d25874afd93d70306045c347812b03a601da09cc0b50272280c00195791eaa4e244fe4139800605dc286926c811706c40454137a7320782090c1bd2bd901ae3548198800704d40208003037a06441054003808227fc56c8003138e01044ff80b5245e20a441e820700d5000e00180b5041e27fc9d189f504a20d0c1678214800727c405a800313ea0944090809f016904860208a04800710f4001833903a24e92001c9ff016a48bc41180031b3e280a001c3470cee4eac9a0812113fe02d439b81bd13e635c44fb85e90006052450286ab06761e04ae389fc824339dc02081e7026e089c4ff80b5041e08bc4fa81712d2a2094423812106420ccc72681388243086c0f38121008204dc11389ff016a083c11789f502e25a544128847037a087c1008139064a39320f3c21b13be089c4ff80b5045e27d4992804103ce0c8a117cd9f1ced086e10d822788ce0104170421b826a02d42f589ff0492490210bc201043d085600f81b106ae0002109c001041f10a409a420b840e006204fc5d5013d06ee03e802a8107020c1f9953a809f013c01540e183621052061c0e1083a030a078c0f102c503de0158d0080db06ec02080f7085a0da49ef806c81ef06ec9e08041006628b407c8a3b01ee4cea0ddc7472c2250240bb8535085a005c0de81bb017f00ac05f40c9805603220ddd3c100820824019825101f1022e0dc92e30e1a1c3c0dd82370476022c04b889684130104516408f8baa0062005c00b011d01a60058068840f002c1ec4205801624a20efc00b03bd07f60058a4083f7002c4ec41cf8016073a0f9c00b062107b60058a18830f002c0c3417b801605ea0e3c00b038d04c6005813083cb002c0fe41b3801606ca0f1c00b0a5506a600581a88383002c16f41a58016219a0cec00b18d9065e00581a48323002c0ce418b8016062a0c0c00b258105e6005919a82d7002c1b3415d801605720acc00b02b1058e0058b7e82c3002c421414d8016053209fc00b253d049600585b6822f002c3014113801604fa088c00b15cd043600589ea81e7002c57b40e180162c8a069c00b021903460058a5c8197002c52b40c3801603ca05ac00b140102ce0058b088153002c50740a78016030a04ac00b016900f60058a288067002c52f402b813e002c01e85d30066513c1d6857700020fac6e38e6f07a200ac2758ead01a611bc0548e810ad61e9c05380491d6600bc0598d35012a072c346929f1d2502a6005944f1cde00cc6e3802b008e0e9418f92c91d4e3a847598297075d00f61d6800107d60f9c757402f853e001a002c0051072085c017800725420a5c06540058152001418f8011037a087c38d803d01a20c7c00881ef037a087c00794e3076a02fc005871b0bbe06f40b580c9078e10b41ff834b056e12bc40d40d1801607bc0de858f011e0d6c1a54005800e001414e81bd04220ac2002c00501973cc4055c3f11cdd02a6003866d04fe00141f8823c813f06f400c4007800e41e40de801907e23aca046c00b032100be00c8005042e20e2003c3b11c5e00bc023831f10723acc10b8007075a0fac000402f9f5e06f401783ad00020fac759408999f6019615c80a880c3002c0888a2c80bb002c52d85d514ad0166005811680ab002ca8b404f8b6a01f201cc06701c2027a01ac18f050a217c018c28100a100660058007006638b2003c031000e00640228577075a5a8496a83a50002124c84a8345020e0872018c019006216141d692d51d6200041f49094803300640028fad006a012484c90770f7a3cea01ac019000a3eb4017c00b005e42541d68f3b0032012484c829f182a15dc16780791c5a00ac35e9003090607a4494868d1a6a4244275848b0b2a0702017c00b1e7600640249099053e305403c8e2d09d2121c1d680cb0d7a00040e59003011a065a00cc0791c5a001c00c83a520f9006679d80791c5a4184015804f00323eb4149946b03ba35e429f853b182a491c83b88ef0ec242443aa94210952058200cc0791c5a001ca51800b00f238b402783871e76491c3b08755003250848e88587200607940fe859713a5006603c8e2d009e3cec923876120c212a425590910032426424182970b610066005857920c201e47168f3b0c62124494384610032413c13e824b200607942c892c703fa016402e4007a0ee00c47d68571000e3ceca8087ed0f223eb42b8802f032a1ef40ee909900924182003c039213241dc0188fad0ae23ac405f80c9006a2f643f68791026641b40fd80071256413c801948f20c100e6005907700623eb4a84847f0fc61fb43aa88090f2206048308d01017e032401c90910c4e0e9c83e8cd1009e12ac0f4838d088a05ac402403984160872018d0770062340405f80c9006a00e484c95090fd2205c02a9091041604cc10f4055800a0e9c830907d0d22498201cc02f25a2072c0899091074e4d9c83e8125200500d623f846b2132044c84840319a0200c479d8039006900c679d9077090205140188035806a0e9c83e40319e7641dc2b69099074e41f475880c9006212348484039a0ee) (q (ReplayFast.packedGroup 6 0x1f400380030f960014007869b01ee068c05f40258b6a01f40038695001300140014007800e4e94004814d005500260038003001216d41d88577003646241d680a280370e740ea4009800e06f41d283ad0aee0ec400d81bb027e067407580010032002400b8003002a067c1698f9d20ae3ff40d2856b036a07ea004c577003606ec0ce80eb02d6049400480071fa20cb4001819f115e0274060401b837615dc1d880070012084409281bd038e05ac0eb81c1061a0272004c04f037a088c944800700824e941d681bd0446011c2bb80e303ca087c1d2800900364aac24c80fd020e460403384b303be016200dc00300ee20e415a81de80130024964810b020e006a003c1bd0abe088c1d6800700720e9401280a5004d009600383ad00720094013c14d000100962bb8045040a001c2af8049037a0eb4012814f02be300411a870f0262009c15d8098804f0df401694e5000500960138577008a081426981af03720eb40038001007201241d283b10052014411a823b00c61c7417b800d059a2084135802507020e0c05b804a80a315dc1d28045040a009c2698029035e0eb400380010b4601241d8805102ce0b34ac6826b1dbe0e041c1804b016e0032028c04500720bda014c193096d009e2bb8045040a00e400383ad005204942c680b9004d011601c8007075a1a342da815d000100e62af81ea804f08149254007800e011400392ab075a0e9402485770abe06f410e96a10932041c01c81ce800f0ec41d683a5009215dc03282050abe01ec0de821d0446000c003802701da0fac0454027837a0874111800300a217f44108093004e45148ae81ad1fe9024e812809501263f7a04ac1db0a09024e7cb8f1906e23fb2028c1bd043a088c0018607014e02b402886450126025419a841280a3094c028828707d62a0a056c607037a087467d841301a6024c8c183eb1dd9024e05380030c8a025497a8178800f000c2af8049037a0e941d88019000e096c2b08127090a159c41091cf016501ee015800300f64aac0de821d017a02ec6e783c11baa0ad467d84ab0826065a03dc11f012501962da807d033e01240de83a5075a15dc0328381043a01ec9558499020e5adc01c817880f706f4058940902f101962da819f009201940fe85b500fa0e942bb80032b3201ec0038127090619c479c40658aee56641d683a5037a16d403e8019033e01241d880ad00060ad433880070ac2159c001825b012633ec0328485036a09a47d484ab01e902b62da807d033e012405640b39f520dc478540b1843a104c67d80ad824e000a052c3ad27a9028e6f78022813b16341548118811f06f41bd408b834237dc14f8e0e80d7116c0ce406180564a8201ec199064e000a00bc017144e00f44e6802300d601847a2406b89f60822030c04100c1005e00b806b06d2098c515406b807a4bd451692f50116027404785d50c1a210403580ff0206028a035c08b144a4bd40458017013a01ac4e68189143d01ae59f80c5166a02b4592872d00d502764e681a9049e03fc80480a2811f023c0614017a81210b404581770e8e4fdc00b807d037a02fa047c42901cd022e28196112d621ca43858417085a4c241db802302b200f404e8a1e8103147c0a5865680ef04bc00140218432008202fc05f000501b6393800280d759dc08188408047044c001806d01b601dc02080f9004602c40a98329010253e403581288103010407c802300da020203bc0b30226175403680db0226109405286a700da036c277802300da036c00180b102a60ca495840239b3e044c03680db0e6e000c063804101f219142ea842509f601dc05286a71eaa008c06c8109028221943e9940709a20edc0b98441072a5684259871d028d01de03680db008203e427d81130baa000c0638645098205140de955d0a0e4b348af406d80da367c97a80770cd6051400180f9018e191408981bd0baa13f48af8503014a3d540848369027901de9e1806d816a4bd407c8003022602c4045806d028a4fe406385d512fd01b604592f501f2000c0588329016a01b403b864b011e02942798359059e598c0f0408ba5ea03e400180b1065205340ac80cf014a022c0a2806d00ee13cc3258129235a21743e6867923c2033412c9593021d022e97a80f9000614349fc80c723b61c2cb0e81290f7e022c06640cf82b205340478145019e1c2c8ed408f8a064bd407c80030c964fdc04740cfac0e53e409492f501f2000c9fc80c70f7e038406640b5a5ea03e435286a70d52029409480b5019e58740a640cfa5ea03e408986a902521a9c05280b500da05142ea93f902aa000c05883290e022d0c07d40b5865e070a059c04101f1023e08984670d7e19ac28181bd0cbd01de08985d500ee192c0014077819e023c3a3806d02521aa403b81130e5a1b3443287d30d625844052408f897a031a036c12100ee02c408980ef029a02042ea84fd011e02941bc806d0212110c1b480ce811f0ccc281906a8103044c07785eb029a036c0a9930280ef02c4194800280db044c39680b10d4e218c0a0811517462adc094814d02b20b3c10081368007000c03693c113e901b6001806d085a5024501826306d204d41a9807704a2062c25e80b280ef000c036842d2812280c1318369042607ca036c00300da01dc07985d5022101de0408a030e6201dc09a80b5041e) (ReplayFast.packedGroup 6 0x4600c801104220074004800f03ca15e40038051006e012c02c80670e1e1f140d9803e803b002400781bd00a601aa00cc011002f000c004800f02b201440fa8021036d0046001800900220014004800f0af207940de80170dd6032200bc009001e001c0de810b254100460018009001e00442d68017096a01d401840178006002400240118012003c00a80308013005c6cf8017003207bc2bc921f02c20794004816302d601ec008805b005209d40d582f8803301cc19c801780f2005c00c83fb00e5006600b81bd000e0fec099801c802f00640de8223002e00660f781ff00fa002200bc1bd000e01242f3833300060b3c0378017039607a42da802b05ee196400c805100b201a200cc01903bd005e0de821d000e01242f3800325760bcc00080f10b5201f4038837502ca0e6c01e802f12b611844488016805700ec019802d00561fb402694728073129406b957300ba5632017c045005e00f41c8803880eb315c01e405780a201d2010c05700424622012c217004901ae03580248037006c012400d801a223a03dc22501d5014e1128052806f00dc012407580fe0092037c00d054d007e00f802480cf05fc0124065844a048a031ca1d00490176106802480b730040124059a7560092028c2250299013e11a8024809708dc0124045801a3e8201ec00d1e1500e60068f9a806b00347cf4033801a37fa018c00d1f3900be0068fae805700347c740218362009200bc00d1f51005600a8016803b0034041801c80330bfc2868177094e047405787a4801b06f4006800100060064006802b00f2063c0178377008a030200cc00d0002000c00c802b00f2063c0ed80490a020f0400383f11e010066018802b0006006402480350042465c2c8800d031e00cc02d81c48067087411683a2806300340004021805601e40c780e8803301240158079031e049c0ed8546801b072c0018019000e00840de8007005601e4018827b00661b8c4c5878f0ed215c403c800717d200aca2f892524fe104475c83a7001900ce0158d3c806315d403c818f001e071a010c003037a008200cc003039600ac0c78019000e012401a8031055e21bc009947f120e1f5c31c4019837a001c0c780490bce000c0e5802b00f22fa40ca878f0fd600640f4803314f2140405b80392a125774818403980562b0a019c0330266012400380030056063c01c83ed07e23af201cc02b14a60fcc0158ad08067000c0de802b031e012401e85fd04a60a240378e70803300ac0c7803900310086015818f04ca00841f88080806300ac14d80308057001c015818f00e500ae025802b00660214435404b806606f40c78086808f003c0b540338056037c02382bb00660e8c0ab8100806700ac0de803301d6009a023c0330056010c9c381bd031e04cc10e804701a900ce0158133031e00cc02480df011e26840804033805604b40c78079031a06f40fa94e90582025c30b821c805700ac0248032808f01e40c7800106ee01162ba800f027d00ce019802a805f01e4025402b831e0114001804700ea072c01781db0056013a017c003037a006401780aa809f01e40c7825b039a0d041104047808a000c0c781bd0bce011c65887c3009e07a403e808c809f408414f8f20808f01e46f5829f1ca5011602281bd00f2063c03a804707c2076c25d404b83b607641694045808a000a023c07917fa07e43c7804708ce1fac0ee81bf00961f64687404b8ce611c4151404788ce0c6416a87d91be501160c7822b03e2597201ec29f0c8d00e662583f1069100ce0208633001e4b32016c143196224741bf402b837a0222004c049000e0fec0044029a6820092000c029000207ec01589d7005a4d0402089cb13ba1aa401e4029808200a2015c02b247a4bd4014c159002e0ab4014402ba5ea0c8419c801702b200a6011816d13ba07ec0c3827908520722000c041005203ac0fd800113ae00b401285eb26062772014c0250002010401480cb06724e9447080d1000600cc0118427005a04ec4138853059e0bac12a80a88053008c04d81bd0bd610a4124801900ba175401696a50672298410f84c103ee291411480a10f521c8441581e28003009497a8d9f0e9e05f40de802300524ed41b5800305d607b421482490002006408285d514262492014c0230e9e367c97a802501d607ec0c389dd13b617ac214860f0e5a20ec42383390386476c4ea86431ae100960158029276a0092014c02913c500ae020802b13d100a60018047021a0d4c06e8023029a27b401489e925ea27bc2ea83c88057011c0224025804a00ac02093c115ad00ae0238028804b4f0435f802b004a05d401c93a527da012a01cc175005600949f68038809700ac01282eb155d011e01585b50049011601c89ee805300a401cc0ef13da00e404f810c8073043413b882710a600ac012814d00064e9416782eb0d2619dc4f0402b8046072c075810d0a1600aa016c16f004500ae00c85d5005301044f74025837a07ec075801900821754537400f80f2003a002c007000a12ea007c003001e05940148024801f003c2da807d037a006400380290976010432d86310c66061c2ac8dfd156100a62da800f00fa06f4111802782660322012c00f0b6a01f40de8019000e12ec34d8695008213740c380e511ea02441498fa4801f16d42d4921d0b3e16d42d481bd004a))) (q (ReplayFast.packedGroup 3 0x28e48bd4003802201ca000c009001e00042bc81e5000a000c020810a800706f4004801100060004002800b000e080c0ad8061004630dc02880b70506007c01294391d69002e0078007002a058c0b08181034e255a002c009001e00040f285790022000c00280770016066c00e85a300ee001400380511bda00e40bd400b8012003c0de80470016014c012809c800306f4008821f00060024007806d0aea069400081f50026003401a401380be18cc02b4011802200640098016803b4954028801a8027004c90f82110af222d402880130012003c027804b00c600dc0a8870f142e14d40ef4017802e006600881bd004d) (q (ReplayFast.packedGroup 1 0x3c0f28579008606f4008821f000e001492a805502aa006c0c2824900c90016004800f0006079400081bd0022087c0038005037e45ec4e48ed8800b) (ReplayFast.packedGroup 0 0x493a500f2000400192a30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34518 : (runProg 6 (evenMask 217) (s34518,get4 s34518 0) p34518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h44 h70 h76 h78 h86 h88 h90 h100 h102 h108 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R Z7313 u88 88),(R u1 Z3 1)⟩,⟨(R u86 Z1051 86),(R (R (R Z4976 u12 12) u76 76) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2007,(R Z6060 u70 70),Z2007,Z2007⟩,⟨(R u127 Z2852 127),Z6751,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z194,Z4002,(R Z7539 u88 88),Z194⟩,⟨Z1293,Z5264,Z1293,Z1293⟩,⟨(R u44 Z2151 44),Z6200,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3051 127),(R (R Z6903 u70 70) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4546,Z7687,(R (R Z509 u76 76) u90 90)⟩,⟨Z1454,(R Z5569 u90 90),Z1454,Z1454⟩,⟨Z2377,Z6424,Z2377,Z2377⟩,⟨(R u63 Z3238 63),(R Z7025 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4822 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1753 100),Z5857,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2575 113),Z6603,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,Z7154,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7361,(R u65 Z31 65)⟩,⟨(R u86 (R Z1127 u70 70) 86),(R (R Z5005 u12 12) u76 76),(R u86 (R Z1127 u70 70) 86),(R u86 (R Z1127 u70 70) 86)⟩,⟨Z2039,(R Z6094 u70 70),Z2039,Z2039⟩,⟨(R u116 Z2902 116),(R Z6793 u88 88),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4070 u12 12) u76 76),Z7576,(R u79 Z328 79)⟩,⟨Z1310,Z5309,Z1310,Z1310⟩,⟨(R Z2184 u108 108),Z6254,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u116 Z3115 116),(R (R Z6947 u70 70) u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z657 79),Z4696,Z7742,(R u79 Z657 79)⟩,⟨Z1500,Z5728,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6470,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z7058,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z917,Z4879,Z917,Z917⟩,⟨Z1817,(R Z5956 u70 70),Z1817,Z1817⟩,⟨(R u116 Z2682 116),Z6647,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3524,(R Z7205 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,Z7433,(R u65 Z65 65)⟩,⟨Z1188,(R (R Z5039 u12 12) u76 76),Z1188,Z1188⟩,⟨Z2083,Z6128,Z2083,Z2083⟩,⟨Z2965,Z6827,Z2965,Z2965⟩⟩,⟨⟨Z378,(R (R Z4120 u12 12) u76 76),Z7611,Z378⟩,⟨Z1381,Z5458,Z1381,Z1381⟩,⟨(R u44 Z2254 44),Z6310,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3185,(R Z6970 u70 70),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4744 u12 12) u76 76),Z7778,(R u15 Z726 15)⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,⟨(R u49 Z2513 49),Z6512,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3293 127),Z7096,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z964,Z4902,Z964,Z964⟩,⟨Z1912,Z5992,Z1912,Z1912⟩,⟨(R u113 Z2731 113),Z6712,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3574,Z7228,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R Z7510 u88 88),(R u65 Z130 65)⟩,⟨Z1248,(R (R Z5056 u12 12) u76 76),Z1248,Z1248⟩,⟨Z2133,Z6167,Z2133,Z2133⟩,⟨Z3003,Z6865,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z441 65),Z4438,Z7650,(R u65 Z441 65)⟩,⟨Z1409,(R Z5521 u90 90),Z1409,Z1409⟩,⟨Z2343,(R Z6375 u88 88),Z2343,Z2343⟩,⟨Z3217,(R Z6997 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z752 79),Z4782,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1645,Z5833,Z1645,Z1645⟩,⟨(R u113 Z2537 113),Z6556,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,Z7120,Z3351,Z3351⟩⟩,⟨⟨Z998,(R (R Z4953 u12 12) u76 76),Z998,Z998⟩,⟨(R u38 Z1935 38),(R Z6035 u70 70),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u86 Z2794 86),Z6733,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3620,Z7265,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3697,Z7322,(R u1 Z12 1)⟩,⟨(R u86 Z1058 86),(R (R Z4984 u12 12) u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2019,(R Z6067 u70 70),Z2019,Z2019⟩,⟨(R Z2880 u52 52),Z6756,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z232 65),Z4026,(R Z7546 u88 88),(R u65 Z232 65)⟩,⟨Z1297,Z5285,Z1297,Z1297⟩,⟨Z2156,Z6212,Z2156,Z2156⟩,⟨(R u127 Z3062 127),(R Z6909 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4630,Z7695,(R u79 Z551 79)⟩,⟨Z1470,(R Z5574 u90 90),Z1470,Z1470⟩,⟨(R u78 Z2384 78),Z6444,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u63 Z3247 63),Z7037,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4835,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1782,Z5862,Z1782,Z1782⟩,⟨(R u49 Z2610 49),Z6616,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,Z7168,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,Z7377,(R u1 Z36 1)⟩,⟨Z1153,(R (R Z5009 u12 12) u76 76),Z1153,Z1153⟩,⟨(R u38 Z2046 38),(R Z6099 u70 70),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2921 49),(R Z6799 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4080 u12 12) u76 76),Z7584,(R u79 Z340 79)⟩,⟨Z1345,(R Z5419 u90 90),Z1345,Z1345⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R (R Z6951 u70 70) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u78 Z703 78),Z4714,Z7748,(R u78 Z703 78)⟩,⟨Z1513,Z5735,Z1513,Z1513⟩,⟨(R u44 Z2465 44),Z6488,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3264,Z7081,Z3264,Z3264⟩⟩,⟨⟨Z938,Z4886,Z938,Z938⟩,⟨(R u100 Z1851 100),Z5960,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6658,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3542,(R Z7209 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3848,(R Z7490 u88 88),(R Z87 u70 70)⟩,⟨Z1192,(R (R Z5043 u12 12) u76 76),Z1192,Z1192⟩,⟨Z2107,Z6134,Z2107,Z2107⟩,⟨Z2982,Z6840,Z2982,Z2982⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4238,Z7622,(R (R Z403 u70 70) u88 88)⟩,⟨Z1390,Z5463,Z1390,Z1390⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R Z6350 u88 88),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨Z3197,(R Z6974 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4748 u12 12) u76 76),Z7801,(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5821,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6535,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),Z7105,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z969,(R (R Z4924 u12 12) u76 76),Z969,Z969⟩,⟨(R Z1922 u102 102),Z6008,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6718 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3585,Z7238,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3881,(R Z7515 u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨Z1274,Z5215,Z1274,Z1274⟩,⟨(R u44 Z2137 44),(R Z6178 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3013 u90 90),Z6879,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4464,Z7659,(R u65 Z450 65)⟩,⟨(R Z1420 u12 12),(R Z5535 u90 90),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2348,(R Z6394 u88 88),Z2348,Z2348⟩,⟨Z3221,(R Z7002 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z757 79),Z4802,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1656 u88 88),Z5838,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2547 49),Z6566,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,Z7127,Z3357,Z3357⟩⟩,⟨⟨(R u116 Z1005 116),(R (R Z4962 u12 12) u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z1939 38),(R Z6042 u70 70),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2814 63),Z6737,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,Z7276,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,Z7333,(R u65 Z21 65)⟩,⟨(R u86 Z1107 86),(R (R Z4989 u12 12) u76 76),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2027,(R Z6074 u70 70),Z2027,Z2027⟩,⟨(R Z2884 u52 52),Z6763,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u65 Z239 65),Z4042,(R Z7555 u88 88),(R u65 Z239 65)⟩,⟨Z1301,Z5293,Z1301,Z1301⟩,⟨Z2170,Z6231,Z2170,Z2170⟩,⟨(R u44 Z3087 44),(R Z6916 u70 70),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z562 u76 76),Z4646,Z7716,(R Z562 u76 76)⟩,⟨Z1480,(R Z5585 u90 90),Z1480,Z1480⟩,⟨(R u78 Z2393 78),Z6455,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u127 Z3251 127),Z7042,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z885 u22 22),Z4853,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1789 u36 36),Z5869,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6626,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3496,Z7176,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,Z7397,(R u1 Z40 1)⟩,⟨Z1171,(R (R Z5030 u12 12) u76 76),Z1171,Z1171⟩,⟨(R u100 Z2063 100),Z6106,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u113 Z2946 113),Z6808,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4100 u12 12) u76 76),Z7590,(R u79 Z346 79)⟩,⟨Z1362,(R Z5428 u90 90),Z1362,Z1362⟩,⟨(R Z2236 u108 108),Z6292,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z6957 u70 70) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u78 Z713 78),Z4726,Z7755,(R u78 Z713 78)⟩,⟨Z1530,Z5740,Z1530,Z1530⟩,⟨(R Z2501 u108 108),Z6494,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3268 63),(R Z7085 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z948,Z4891,Z948,Z948⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5976 u88 88),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2691 116),Z6672,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3553,Z7215,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R Z7500 u88 88),(R u1 Z104 1)⟩,⟨Z1202,(R (R Z5047 u12 12) u76 76),Z1202,Z1202⟩,⟨Z2113,Z6144,Z2113,Z2113⟩,⟨Z2988,Z6846,Z2988,Z2988⟩⟩,⟨⟨(R u1 Z414 1),(R Z4378 u90 90),Z7636,(R u1 Z414 1)⟩,⟨Z1395,Z5499,Z1395,Z1395⟩,⟨Z2318,(R Z6360 u88 88),Z2318,Z2318⟩,⟨Z3201,(R Z6980 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z744 79),(R Z4770 u90 90),Z7817,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5825,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6540,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3316,Z7110,Z3316,Z3316⟩⟩,⟨⟨Z973,(R (R Z4930 u12 12) u76 76),Z973,Z973⟩,⟨(R u38 Z1927 38),Z6024,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2750,(R Z6723 u70 70),Z2750,Z2750⟩,⟨Z3602,Z7249,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3885,(R Z7523 u88 88),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1283 u90 90),(R Z5222 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2141,Z6186,Z2141,Z2141⟩,⟨(R Z3017 u90 90),(R Z6888 u70 70),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4498,Z7666,(R (R Z480 u12 12) u14 14)⟩,⟨Z1438,(R Z5560 u90 90),Z1438,Z1438⟩,⟨(R u38 Z2353 38),Z6404,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3225,(R Z7010 u70 70),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z768 15),Z4810,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5843,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z6579,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3376,Z7133,Z3376,Z3376⟩⟩,⟨⟨(R u116 Z1012 116),(R (R (R Z4966 u12 12) u76 76) u90 90),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u38 Z1943 38),(R (R Z6048 u70 70) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2834 127),Z6741,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3644,Z7288,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3730,Z7342,(R u65 Z25 65)⟩,⟨(R (R u86 (R Z1123 u70 70) 86) u88 88),(R (R Z4999 u12 12) u76 76),(R (R u86 (R Z1123 u70 70) 86) u88 88),(R (R u86 (R Z1123 u70 70) 86) u88 88)⟩,⟨(R u38 Z2032 38),(R Z6079 u70 70),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u116 Z2891 116),Z6772,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z300,(R (R Z4062 u12 12) u76 76),(R Z7566 u88 88),Z300⟩,⟨Z1305,Z5302,Z1305,Z1305⟩,⟨Z2180,Z6242,Z2180,Z2180⟩,⟨(R u116 Z3106 116),(R Z6925 u70 70),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4678,Z7733,(R u79 (R u78 Z646 78) 79)⟩,⟨Z1495,Z5683,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6462,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),Z7051,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z889 u22 22),Z4857,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u100 Z1798 100),Z5887,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2636 113),Z6632,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,Z7190,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,Z7411,(R u1 Z44 1)⟩,⟨(R Z1179 u88 88),(R (R Z5034 u12 12) u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u100 Z2074 100),Z6118,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u113 Z2955 113),Z6818,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z366,(R (R Z4110 u12 12) u76 76),Z7596,Z366⟩,⟨Z1369,Z5440,Z1369,Z1369⟩,⟨Z2241,Z6300,Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R Z6962 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u78 Z720 78),(R (R Z4738 u12 12) u76 76),Z7765,(R u78 Z720 78)⟩,⟨(R u86 (R u78 Z1540 78) 86),Z5749,(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨(R Z2505 u108 108),Z6503,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3273 63),(R Z7089 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z952,Z4898,Z952,Z952⟩,⟨(R u38 Z1873 38),Z5984,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2700,Z6698,Z2700,Z2700⟩,⟨Z3561,Z7223,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R Z7504 u88 88),(R u65 Z118 65)⟩,⟨Z1235,(R (R Z5052 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2121,Z6162,Z2121,Z2121⟩,⟨Z2992,Z6856,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z426 1),(R Z4412 u90 90),Z7644,(R u1 Z426 1)⟩,⟨Z1401,Z5506,Z1401,Z1401⟩,⟨Z2330,(R Z6367 u88 88),Z2330,Z2330⟩,⟨Z3212,(R Z6992 u70 70),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z748 79),Z4777,Z7832,(R u79 Z748 79)⟩,⟨Z1628,Z5829,Z1628,Z1628⟩,⟨(R u113 Z2533 113),Z6546,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,Z7116,Z3323,Z3323⟩⟩,⟨⟨Z981,(R (R Z4934 u12 12) u76 76),Z981,Z981⟩,⟨(R u38 Z1931 38),(R Z6030 u70 70),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2781,(R Z6729 u70 70),Z2781,Z2781⟩,⟨Z3616,Z7255,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3982,(R Z7530 u88 88),(R u100 Z180 100)⟩,⟨Z1289,(R Z5231 u90 90),Z1289,Z1289⟩,⟨(R u44 Z2147 44),Z6194,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3037 63),(R Z6893 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z484 u14 14),Z4530,Z7672,(R Z484 u14 14)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5565 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2360,Z6412,Z2360,Z2360⟩,⟨Z3229,(R Z7016 u70 70),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z792 79),(R Z4814 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5851,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6598,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3412,Z7145,Z3412,Z3412⟩⟩,⟨⟨Z1037,(R (R (R Z4972 u12 12) u76 76) u90 90),Z1037,Z1037⟩,⟨Z2001,(R Z6054 u70 70),Z2001,Z2001⟩,⟨(R u127 Z2846 127),Z6747,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3651,Z7305,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R Z7318 u88 88),(R u1 Z5 1)⟩,⟨(R u86 Z1052 86),(R (R (R Z4977 u12 12) u76 76) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2013,(R Z6062 u70 70),Z2013,Z2013⟩,⟨Z2855,Z6752,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z200 1),Z4006,(R Z7542 u88 88),(R u1 Z200 1)⟩,⟨Z1294,Z5265,Z1294,Z1294⟩,⟨(R u44 Z2152 44),Z6207,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3056 127),(R Z6904 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,Z4550,Z7690,Z512⟩,⟨Z1464,(R Z5571 u90 90),Z1464,Z1464⟩,⟨(R u78 Z2378 78),Z6428,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u63 Z3239 63),(R Z7032 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4823 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1754 100),Z5859,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2576 113),Z6604,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3460,Z7156,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z7363,(R u65 Z32 65)⟩,⟨(R (R u86 (R Z1128 u70 70) 86) u88 88),(R (R Z5006 u12 12) u76 76),(R (R u86 (R Z1128 u70 70) 86) u88 88),(R (R u86 (R Z1128 u70 70) 86) u88 88)⟩,⟨Z2040,(R Z6095 u70 70),Z2040,Z2040⟩,⟨(R Z2909 u88 88),(R Z6794 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4072 u12 12) u76 76),Z7577,(R u79 Z331 79)⟩,⟨Z1311,Z5310,Z1311,Z1311⟩,⟨(R Z2185 u108 108),Z6255,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z6948 u70 70) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4698,Z7744,(R u79 Z658 79)⟩,⟨Z1501,Z5729,Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6472,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),Z7066,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z922,Z4880,Z922,Z922⟩,⟨(R u100 Z1845 100),Z5957,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6648,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3525,(R Z7206 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,Z7446,(R u65 Z69 65)⟩,⟨Z1189,(R (R Z5040 u12 12) u76 76),Z1189,Z1189⟩,⟨Z2084,Z6130,Z2084,Z2084⟩,⟨Z2977,Z6828,Z2977,Z2977⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4194,Z7612,(R (R Z400 u70 70) u88 88)⟩,⟨Z1382,Z5460,Z1382,Z1382⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6311,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3194,(R Z6971 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4745 u12 12) u76 76),Z7781,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5818,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6528,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),Z7097,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z965,Z4903,Z965,Z965⟩,⟨(R Z1918 u102 102),Z5996,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2732 113),(R Z6713 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,Z7231,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3876,(R Z7511 u88 88),Z139⟩,⟨Z1259,(R Z5208 u90 90),Z1259,Z1259⟩,⟨Z2134,Z6168,Z2134,Z2134⟩,⟨Z3005,Z6867,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z446 65),Z4454,Z7651,(R u65 Z446 65)⟩,⟨Z1412,(R Z5525 u90 90),Z1412,Z1412⟩,⟨Z2344,(R Z6380 u88 88),Z2344,Z2344⟩,⟨Z3218,(R Z6999 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z753 79),Z4783,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1653 u88 88),Z5834,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2538 113),Z6562,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,Z7121,Z3352,Z3352⟩⟩,⟨⟨Z999,(R (R Z4955 u12 12) u76 76),Z999,Z999⟩,⟨(R u38 Z1936 38),(R Z6036 u70 70),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u86 Z2797 86),(R Z6734 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3632,Z7270,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,Z7325,(R u1 Z18 1)⟩,⟨(R u86 Z1059 86),(R (R Z4985 u12 12) u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2022,(R Z6070 u70 70),Z2022,Z2022⟩,⟨(R Z2881 u52 52),Z6757,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u65 Z233 65),Z4030,(R Z7548 u88 88),(R u65 Z233 65)⟩,⟨Z1298,Z5288,Z1298,Z1298⟩,⟨Z2167,Z6218,Z2167,Z2167⟩,⟨(R u127 Z3063 127),(R Z6910 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4634,Z7696,(R u79 Z555 79)⟩,⟨Z1471,(R Z5577 u90 90),Z1471,Z1471⟩,⟨Z2386,Z6448,Z2386,Z2386⟩,⟨(R u127 Z3248 127),(R Z7039 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4838,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1786 u36 36),Z5863,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6622,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3491,Z7169,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,Z7379,(R u1 Z37 1)⟩,⟨Z1154,(R (R Z5010 u12 12) u76 76),Z1154,Z1154⟩,⟨Z2050,(R Z6100 u70 70),Z2050,Z2050⟩,⟨(R u49 Z2932 49),(R Z6802 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4092 u12 12) u76 76),Z7587,(R u79 Z341 79)⟩,⟨Z1355,(R Z5420 u90 90),Z1355,Z1355⟩,⟨(R u44 Z2191 44),Z6287,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3140 63),(R (R Z6952 u70 70) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u78 Z707 78),Z4716,Z7750,(R u78 Z707 78)⟩,⟨(R (R Z1526 u14 14) u22 22),Z5736,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨Z2478,Z6490,Z2478,Z2478⟩,⟨(R u63 Z3265 63),(R Z7082 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z939,Z4887,Z939,Z939⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5962,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2688 116),Z6667,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3545,(R Z7211 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3849,(R Z7491 u88 88),Z88⟩,⟨Z1199,(R (R Z5044 u12 12) u76 76),Z1199,Z1199⟩,⟨Z2108,Z6136,Z2108,Z2108⟩,⟨Z2984,Z6841,Z2984,Z2984⟩⟩,⟨⟨(R Z404 u88 88),Z4242,Z7629,(R Z404 u88 88)⟩,⟨Z1392,Z5485,Z1392,Z1392⟩,⟨Z2295,(R Z6352 u88 88),Z2295,Z2295⟩,⟨Z3198,(R Z6975 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4749 u12 12) u76 76),Z7802,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5822,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6536,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),Z7106,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z970,(R (R Z4925 u12 12) u76 76),Z970,Z970⟩,⟨Z1923,Z6014,Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z6719 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3587,Z7241,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3882,(R Z7518 u88 88),(R Z164 u36 36)⟩,⟨Z1277,Z5218,Z1277,Z1277⟩,⟨(R u44 Z2138 44),(R Z6180 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3014 u90 90),Z6883,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4468,Z7660,(R u65 Z452 65)⟩,⟨Z1425,(R Z5538 u90 90),Z1425,Z1425⟩,⟨Z2349,(R Z6398 u88 88),Z2349,Z2349⟩,⟨Z3222,(R Z7007 u70 70),Z3222,Z3222⟩⟩,⟨⟨Z758,Z4806,Z758,Z758⟩,⟨(R Z1657 u88 88),Z5839,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2548 49),Z6567,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,Z7129,Z3359,Z3359⟩⟩,⟨⟨(R u116 Z1006 116),(R (R Z4963 u12 12) u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u38 Z1940 38),(R Z6043 u70 70),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2815 63),Z6738,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,Z7277,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,Z7335,(R u65 Z22 65)⟩,⟨(R u86 Z1109 86),(R (R Z4990 u12 12) u76 76),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2028,(R Z6075 u70 70),Z2028,Z2028⟩,⟨(R Z2885 u52 52),(R Z6765 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R Z244 u70 70),Z4046,(R Z7556 u88 88),(R Z244 u70 70)⟩,⟨Z1302,Z5294,Z1302,Z1302⟩,⟨Z2171,Z6232,Z2171,Z2171⟩,⟨(R Z3093 u52 52),(R (R Z6918 u70 70) u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z618,Z4656,Z7717,Z618⟩,⟨Z1482,Z5605,Z1482,Z1482⟩,⟨(R Z2395 u102 102),Z6456,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3252 127),Z7043,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z886 u22 22),Z4854,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1791,Z5870,Z1791,Z1791⟩,⟨(R u113 Z2632 113),Z6627,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,Z7178,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R Z7399 u88 88),(R u1 Z41 1)⟩,⟨Z1174,(R (R Z5031 u12 12) u76 76),Z1174,Z1174⟩,⟨Z2064,Z6108,Z2064,Z2064⟩,⟨(R u113 Z2947 113),Z6811,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,(R (R Z4104 u12 12) u76 76),Z7591,Z349⟩,⟨Z1363,Z5431,Z1363,Z1363⟩,⟨(R Z2237 u108 108),(R Z6295 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z6958 u70 70) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4734 u12 12) u76 76),Z7757,(R u78 Z716 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5744,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R Z2502 u108 108),Z6495,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3269 63),(R Z7086 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z949,Z4892,Z949,Z949⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5978,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R u100 Z2692 100) 116),Z6694,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3555,Z7216,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R Z7501 u88 88),(R u65 Z115 65)⟩,⟨(R Z1203 u22 22),(R (R Z5049 u12 12) u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2115,Z6147,Z2115,Z2115⟩,⟨Z2989,Z6847,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z415 1),(R Z4392 u90 90),Z7641,(R u1 Z415 1)⟩,⟨Z1396,Z5503,Z1396,Z1396⟩,⟨Z2319,(R Z6362 u88 88),Z2319,Z2319⟩,⟨Z3208,(R Z6981 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z745 79),Z4771,Z7819,(R u79 Z745 79)⟩,⟨Z1606,Z5826,Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6542,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7111,Z3317,Z3317⟩⟩,⟨⟨Z975,(R (R Z4931 u12 12) u76 76),Z975,Z975⟩,⟨(R u38 Z1928 38),Z6026,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2753,(R Z6724 u70 70),Z2753,Z2753⟩,⟨Z3613,Z7250,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z173,Z3886,(R Z7524 u88 88),Z173⟩,⟨(R Z1285 u90 90),(R Z5224 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2144,Z6188,Z2144,Z2144⟩,⟨Z3018,(R Z6889 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4502,Z7667,(R (R Z481 u12 12) u14 14)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5561 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2354,Z6408,Z2354,Z2354⟩,⟨Z3226,(R Z7012 u70 70),Z3226,Z3226⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4811,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5847,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6580,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3378,Z7135,Z3378,Z3378⟩⟩,⟨⟨(R u116 Z1016 116),(R (R (R Z4967 u12 12) u76 76) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u38 Z1944 38),(R Z6050 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2837 127),Z6742,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3645,Z7289,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,Z7354,(R u65 Z26 65)⟩,⟨(R (R u86 Z1124 86) u88 88),(R (R Z5000 u12 12) u76 76),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨(R u38 Z2033 38),(R Z6086 u70 70),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u116 Z2896 116),Z6777,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4064 u12 12) u76 76),Z7567,(R u15 Z308 15)⟩,⟨Z1306,Z5303,Z1306,Z1306⟩,⟨Z2181,Z6246,Z2181,Z2181⟩,⟨(R u116 Z3108 116),(R Z6930 u70 70),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4680,Z7734,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1496,Z5698,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6464,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),Z7052,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u86 Z902 86),Z4858,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u100 Z1799 100),Z5947,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2678 116),Z6638,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3517,(R Z7202 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,Z7413,(R u1 Z45 1)⟩,⟨(R Z1180 u88 88),(R (R Z5035 u12 12) u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2075 100),Z6120,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2956 113),Z6819,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z369,(R (R Z4112 u12 12) u76 76),Z7598,Z369⟩,⟨Z1370,Z5450,Z1370,Z1370⟩,⟨(R u44 Z2243 44),Z6302,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3165 127),(R Z6964 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R Z4739 u12 12) u76 76),Z7768,(R u78 (R Z721 u70 70) 78)⟩,⟨(R u86 Z1541 86),Z5750,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2509 49),Z6504,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z7093 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z960,Z4899,Z960,Z960⟩,⟨(R u38 Z1880 38),Z5988,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2707 49),Z6699,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3564,Z7225,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z7505 u88 88),(R u65 Z126 65)⟩,⟨Z1236,(R (R Z5053 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2125,Z6163,Z2125,Z2125⟩,⟨Z2994,Z6861,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z434 65),(R Z4420 u90 90),Z7645,(R u65 Z434 65)⟩,⟨Z1403,Z5507,Z1403,Z1403⟩,⟨Z2338,(R Z6370 u88 88),Z2338,Z2338⟩,⟨Z3213,(R Z6993 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z749 79),Z4778,Z7839,(R u79 Z749 79)⟩,⟨Z1629,Z5830,Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6547,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z7117,Z3324,Z3324⟩⟩,⟨⟨Z982,(R (R Z4935 u12 12) u76 76),Z982,Z982⟩,⟨(R u38 Z1932 38),(R Z6031 u70 70),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u86 Z2783 86),(R Z6730 u70 70),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3617,Z7256,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z3993 u90 90),(R Z7532 u88 88),(R u100 Z183 100)⟩,⟨Z1290,(R Z5232 u90 90),Z1290,Z1290⟩,⟨(R u44 Z2148 44),Z6195,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3045 127),(R Z6894 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4534,Z7676,(R (R Z485 u12 12) u14 14)⟩,⟨(R Z1445 u76 76),(R Z5566 u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u38 Z2362 38),Z6416,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3234 63),(R Z7018 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4815 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5853,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6599,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3413,Z7150,Z3413,Z3413⟩⟩,⟨⟨Z1038,(R (R (R Z4973 u12 12) u76 76) u90 90),Z1038,Z1038⟩,⟨Z2002,(R Z6056 u70 70),Z2002,Z2002⟩,⟨(R u127 Z2847 127),Z6748,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3661,(R Z7307 u88 88),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R Z7319 u88 88),(R u1 Z8 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z4978 u12 12) u76 76) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2015,(R Z6063 u70 70),Z2015,Z2015⟩,⟨Z2859,Z6753,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z201 1),Z4018,(R Z7544 u88 88),(R u1 Z201 1)⟩,⟨Z1295,Z5266,Z1295,Z1295⟩,⟨Z2153,Z6208,Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R Z6905 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4622,Z7691,(R u15 Z531 15)⟩,⟨Z1465,(R Z5572 u90 90),Z1465,Z1465⟩,⟨Z2380,Z6434,Z2380,Z2380⟩,⟨(R u63 Z3241 63),(R Z7033 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4825 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1763 u102 102),Z5860,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2577 113),Z6614,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3465,Z7157,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z7368,(R u65 Z34 65)⟩,⟨Z1129,(R (R Z5007 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u38 Z2044 38),(R Z6096 u70 70),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2912,(R Z6796 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4076 u12 12) u76 76),Z7578,(R u79 Z334 79)⟩,⟨Z1341,Z5311,Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z6256,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3124,(R (R Z6949 u70 70) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4700,Z7746,(R u79 Z659 79)⟩,⟨Z1504,Z5730,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6478,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),Z7067,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z934,Z4881,Z934,Z934⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5958,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2684 116),Z6651,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3536,(R Z7207 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,Z7451,(R u65 Z70 65)⟩,⟨Z1190,(R (R Z5041 u12 12) u76 76),Z1190,Z1190⟩,⟨Z2104,Z6131,Z2104,Z2104⟩,⟨Z2978,Z6832,Z2978,Z2978⟩⟩,⟨⟨(R Z401 u70 70),(R Z4200 u90 90),Z7614,(R Z401 u70 70)⟩,⟨Z1388,Z5461,Z1388,Z1388⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6319,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨Z3195,(R Z6972 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4746 u12 12) u76 76),Z7796,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5819,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6532,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),Z7100,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z966,(R (R Z4922 u12 12) u76 76),Z966,Z966⟩,⟨(R Z1919 u102 102),Z5998,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2733 113),(R Z6714 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,Z7236,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3878,(R Z7512 u88 88),Z141⟩,⟨Z1260,Z5209,Z1260,Z1260⟩,⟨Z2135,Z6170,Z2135,Z2135⟩,⟨Z3008,Z6868,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z447 65),Z4458,Z7653,(R u65 Z447 65)⟩,⟨(R Z1418 u12 12),(R Z5528 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2345,(R Z6386 u88 88),Z2345,Z2345⟩,⟨Z3219,(R Z7000 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z754 79),(R Z4799 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1654 u88 88),Z5835,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2540 113),Z6563,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3353,Z7124,Z3353,Z3353⟩⟩,⟨⟨(R u116 Z1000 116),(R (R Z4959 u12 12) u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z1937 38),(R Z6039 u70 70),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2800 u102 102),Z6735,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3633,Z7272,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,Z7331,(R u65 Z19 65)⟩,⟨Z1064,(R (R Z4987 u12 12) u76 76),Z1064,Z1064⟩,⟨Z2024,(R Z6071 u70 70),Z2024,Z2024⟩,⟨(R Z2882 u52 52),Z6760,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u65 Z237 65),Z4034,(R Z7550 u88 88),(R u65 Z237 65)⟩,⟨Z1299,Z5289,Z1299,Z1299⟩,⟨Z2168,Z6228,Z2168,Z2168⟩,⟨Z3071,(R Z6913 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),Z4638,Z7708,(R u79 Z556 79)⟩,⟨Z1478,(R Z5581 u90 90),Z1478,Z1478⟩,⟨(R u78 Z2387 78),Z6452,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u127 Z3249 127),Z7040,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4851,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1787 u36 36),Z5864,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6623,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3493,Z7172,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7381,(R u1 Z38 1)⟩,⟨Z1167,(R (R Z5011 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u100 Z2061 100),Z6102,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u113 Z2940 113),(R Z6804 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4096 u12 12) u76 76),Z7588,(R u79 Z343 79)⟩,⟨Z1356,(R Z5424 u90 90),Z1356,Z1356⟩,⟨(R u44 Z2197 44),Z6288,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3151 127),(R (R Z6953 u70 70) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u78 Z709 78),Z4718,Z7752,(R u78 Z709 78)⟩,⟨(R u86 Z1528 86),Z5737,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2494,Z6491,Z2494,Z2494⟩,⟨(R u63 Z3266 63),(R Z7083 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z940,Z4888,Z940,Z940⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5964,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6670,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3546,(R Z7213 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R Z7494 u88 88),(R u1 Z91 1)⟩,⟨Z1200,(R (R Z5045 u12 12) u76 76),Z1200,Z1200⟩,⟨Z2110,Z6140,Z2110,Z2110⟩,⟨Z2986,Z6842,Z2986,Z2986⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4250,Z7632,(R (R Z405 u70 70) u88 88)⟩,⟨Z1393,Z5491,Z1393,Z1393⟩,⟨Z2300,(R Z6354 u88 88),Z2300,Z2300⟩,⟨Z3199,(R Z6976 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4750 u12 12) u76 76),Z7806,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5823,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6538,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),Z7107,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z971,(R (R Z4926 u12 12) u76 76),Z971,Z971⟩,⟨(R u38 Z1925 38),Z6022,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2744 113),(R Z6721 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,Z7244,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3883,(R Z7520 u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨Z1280,Z5219,Z1280,Z1280⟩,⟨(R u44 Z2139 44),Z6182,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3015 u90 90),(R Z6884 u70 70),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z455,Z4470,Z7663,Z455⟩,⟨Z1427,(R Z5539 u90 90),Z1427,Z1427⟩,⟨(R u38 Z2350 38),(R Z6400 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3223,(R Z7008 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z766 15),Z4807,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5840,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6568,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,Z7130,Z3372,Z3372⟩⟩,⟨⟨Z1010,(R (R Z4964 u12 12) u76 76),Z1010,Z1010⟩,⟨(R u38 Z1941 38),(R (R Z6046 u70 70) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2824 63),Z6739,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3641,Z7281,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,Z7336,(R u65 Z23 65)⟩,⟨(R u86 Z1111 86),(R (R Z4991 u12 12) u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2029,(R Z6076 u70 70),Z2029,Z2029⟩,⟨(R u116 Z2886 116),Z6767,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4054 u12 12) u76 76),(R Z7562 u88 88),(R u38 Z251 38)⟩,⟨Z1303,Z5295,Z1303,Z1303⟩,⟨Z2172,(R Z6238 u88 88),Z2172,Z2172⟩,⟨(R u116 Z3099 116),(R Z6920 u70 70),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4658,Z7722,(R u15 Z634 15)⟩,⟨Z1490,Z5643,Z1490,Z1490⟩,⟨Z2401,Z6458,Z2401,Z2401⟩,⟨(R u127 Z3253 127),Z7046,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4855,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u100 Z1796 100),Z5872,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),Z6628,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,Z7181,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R Z7404 u88 88),(R u1 Z42 1)⟩,⟨(R Z1176 u88 88),(R (R Z5032 u12 12) u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2065,Z6112,Z2065,Z2065⟩,⟨(R u113 Z2952 113),Z6816,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,(R (R Z4106 u12 12) u76 76),Z7593,Z353⟩,⟨Z1364,Z5432,Z1364,Z1364⟩,⟨(R Z2238 u108 108),(R Z6296 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3162 127),(R Z6959 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (R Z4736 u12 12) u76 76),Z7758,(R u78 (R Z718 u70 70) 78)⟩,⟨(R u86 Z1535 86),Z5745,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2503 u108 108),Z6496,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3270 63),(R Z7087 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z950,Z4893,Z950,Z950⟩,⟨(R (R u100 Z1866 100) u108 108),Z5980,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6695,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3557,Z7217,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R Z7502 u88 88),(R u65 Z116 65)⟩,⟨(R Z1205 u22 22),(R (R Z5050 u12 12) u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2116,Z6148,Z2116,Z2116⟩,⟨Z2990,Z6854,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z421 1),(R Z4394 u90 90),Z7642,(R u1 Z421 1)⟩,⟨Z1398,Z5504,Z1398,Z1398⟩,⟨Z2326,(R Z6363 u88 88),Z2326,Z2326⟩,⟨Z3209,(R Z6985 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z746 79),Z4773,Z7828,(R u79 Z746 79)⟩,⟨Z1617,Z5827,Z1617,Z1617⟩,⟨(R u113 Z2531 113),Z6543,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z7112,Z3318,Z3318⟩⟩,⟨⟨Z976,(R (R Z4932 u12 12) u76 76),Z976,Z976⟩,⟨(R u38 Z1929 38),Z6027,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2767 38),(R Z6725 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3614,Z7251,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z3974 u12 12) u76 76),(R Z7527 u88 88),(R u100 Z174 100)⟩,⟨(R Z1286 u90 90),(R Z5228 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2145,Z6190,Z2145,Z2145⟩,⟨(R u63 Z3023 63),(R Z6890 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4508,Z7669,(R (R Z482 u12 12) u14 14)⟩,⟨(R Z1442 u90 90),(R Z5562 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u38 Z2356 38),Z6410,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3227,(R Z7014 u70 70),Z3227,Z3227⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4812,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5849,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6586,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3380,Z7136,Z3380,Z3380⟩⟩,⟨⟨(R Z1017 u88 88),(R (R (R Z4968 u12 12) u76 76) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1977,(R Z6051 u70 70),Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6744,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3647,Z7292,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,Z7355,(R u65 Z28 65)⟩,⟨(R (R u86 (R Z1125 u70 70) 86) u88 88),(R (R Z5001 u12 12) u76 76),(R (R u86 (R Z1125 u70 70) 86) u88 88),(R (R u86 (R Z1125 u70 70) 86) u88 88)⟩,⟨(R u38 Z2034 38),(R Z6087 u70 70),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u116 Z2897 116),Z6778,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4066 u12 12) u76 76) u90 90),Z7568,(R u15 Z309 15)⟩,⟨Z1307,Z5306,Z1307,Z1307⟩,⟨Z2182,Z6248,Z2182,Z2182⟩,⟨Z3110,(R Z6939 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4684,Z7739,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1497,Z5700,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6466,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7054 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u86 Z903 86),Z4876,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u100 Z1800 100),(R Z5954 u70 70),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6639,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3519,(R Z7203 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,Z7422,(R u65 Z63 65)⟩,⟨Z1181,(R (R Z5036 u12 12) u76 76),Z1181,Z1181⟩,⟨Z2076,Z6122,Z2076,Z2076⟩,⟨(R u113 Z2958 113),Z6821,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z372,(R (R Z4114 u12 12) u76 76),Z7604,Z372⟩,⟨Z1371,Z5456,Z1371,Z1371⟩,⟨(R u44 Z2245 44),Z6304,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3166 127),(R Z6967 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4740 u12 12) u76 76),Z7774,(R u78 (R Z722 u70 70) 78)⟩,⟨(R u78 Z1542 78),Z5751,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u49 Z2510 49),Z6507,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R Z7094 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z961,Z4900,Z961,Z961⟩,⟨Z1897,Z5990,Z1897,Z1897⟩,⟨(R u49 Z2719 49),Z6710,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,Z7226,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R Z7506 u88 88),(R u65 Z127 65)⟩,⟨Z1238,(R (R Z5054 u12 12) u76 76),Z1238,Z1238⟩,⟨Z2130,Z6164,Z2130,Z2130⟩,⟨Z2997,Z6862,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z437 65),Z4424,Z7646,(R u65 Z437 65)⟩,⟨Z1405,(R Z5510 u90 90),Z1405,Z1405⟩,⟨Z2339,(R Z6371 u88 88),Z2339,Z2339⟩,⟨Z3214,(R Z6994 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z750 79),Z4780,Z7842,(R u79 Z750 79)⟩,⟨Z1630,Z5831,Z1630,Z1630⟩,⟨(R u113 Z2535 113),Z6548,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z7118,Z3325,Z3325⟩⟩,⟨⟨Z984,(R (R Z4936 u12 12) u76 76),Z984,Z984⟩,⟨(R u38 Z1933 38),(R Z6032 u70 70),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u86 Z2788 86),Z6731,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3618,Z7258,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z3994 u90 90),(R Z7537 u88 88),(R u100 Z186 100)⟩,⟨Z1291,Z5236,Z1291,Z1291⟩,⟨(R u44 Z2149 44),Z6196,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3049 127),(R Z6899 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u78 Z492 78),Z4538,Z7677,(R u78 Z492 78)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5567 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u38 Z2365 38),Z6419,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3235 63),(R Z7020 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4818 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6600,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3417,Z7151,Z3417,Z3417⟩⟩,⟨⟨(R Z1046 u22 22),(R (R (R Z4974 u12 12) u76 76) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2004,(R Z6058 u70 70),Z2004,Z2004⟩,⟨(R u127 Z2849 127),Z6749,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3663,(R Z7308 u88 88),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3686,Z7320,(R u1 Z9 1)⟩,⟨(R u86 Z1057 86),(R (R Z4980 u12 12) u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2016,(R Z6064 u70 70),Z2016,Z2016⟩,⟨Z2875,Z6754,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z213 1),Z4022,(R Z7545 u88 88),(R u1 Z213 1)⟩,⟨Z1296,Z5267,Z1296,Z1296⟩,⟨Z2155,Z6210,Z2155,Z2155⟩,⟨(R u127 Z3061 127),(R Z6907 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4624,Z7693,(R u79 Z550 79)⟩,⟨Z1469,(R Z5573 u90 90),Z1469,Z1469⟩,⟨(R u78 Z2381 78),Z6442,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u63 Z3244 63),(R Z7036 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4827,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,Z5861,Z1765,Z1765⟩,⟨Z2594,Z6615,Z2594,Z2594⟩,⟨Z3488,Z7162,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z7370,Z35⟩,⟨Z1130,(R (R Z5008 u12 12) u76 76),Z1130,Z1130⟩,⟨(R u38 Z2045 38),(R Z6098 u70 70),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2920 49),(R Z6798 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4078 u12 12) u76 76),Z7581,(R u79 Z335 79)⟩,⟨Z1343,(R Z5418 u90 90),Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z6270,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z6950 u70 70) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4710,Z7747,(R u79 Z660 79)⟩,⟨Z1507,Z5732,Z1507,Z1507⟩,⟨Z2454,Z6486,Z2454,Z2454⟩,⟨(R u127 Z3263 127),Z7080,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z935,Z4883,Z935,Z935⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5959,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6652,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3540,(R Z7208 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R Z7489 u88 88),(R u65 Z71 65)⟩,⟨Z1191,(R (R Z5042 u12 12) u76 76),Z1191,Z1191⟩,⟨Z2105,Z6132,Z2105,Z2105⟩,⟨Z2981,Z6837,Z2981,Z2981⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4210,Z7617,(R (R Z402 u70 70) u88 88)⟩,⟨Z1389,Z5462,Z1389,Z1389⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z6342,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨Z3196,(R Z6973 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4747 u12 12) u76 76),Z7799,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5820,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6534,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),Z7101,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z967,(R (R (R Z4923 u12 12) u76 76) u90 90),Z967,Z967⟩,⟨(R Z1920 u102 102),Z6007,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),(R (R Z6717 u70 70) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,Z7237,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3880,(R Z7514 u88 88),(R Z162 u12 12)⟩,⟨Z1273,Z5211,Z1273,Z1273⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨Z3012,Z6873,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z449 65),Z4460,Z7658,(R u65 Z449 65)⟩,⟨(R Z1419 u12 12),(R Z5529 u90 90),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2347,(R Z6387 u88 88),Z2347,Z2347⟩,⟨Z3220,(R Z7001 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z755 79),Z4800,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1655,Z5836,Z1655,Z1655⟩,⟨(R u49 Z2546 49),Z6564,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3355,Z7126,Z3355,Z3355⟩⟩,⟨⟨Z1004,(R (R Z4960 u12 12) u76 76),Z1004,Z1004⟩,⟨(R u38 Z1938 38),(R Z6040 u70 70),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2806,Z6736,Z2806,Z2806⟩,⟨Z3635,Z7274,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3704,Z7332,(R u65 Z20 65)⟩,⟨Z1075,(R (R Z4988 u12 12) u76 76),Z1075,Z1075⟩,⟨Z2025,(R Z6072 u70 70),Z2025,Z2025⟩,⟨Z2883,Z6762,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z238 65),Z4038,(R Z7551 u88 88),(R u65 Z238 65)⟩,⟨Z1300,Z5291,Z1300,Z1300⟩,⟨Z2169,Z6230,Z2169,Z2169⟩,⟨(R u44 Z3083 44),(R Z6915 u70 70),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4640,Z7714,(R u79 Z557 79)⟩,⟨Z1479,(R Z5583 u90 90),Z1479,Z1479⟩,⟨(R u78 Z2390 78),Z6454,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u127 Z3250 127),Z7041,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z864,Z4852,Z864,Z864⟩,⟨(R Z1788 u36 36),Z5865,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6624,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3495,(R Z7174 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,Z7382,(R u1 Z39 1)⟩,⟨Z1168,(R (R Z5029 u12 12) u76 76),Z1168,Z1168⟩,⟨(R u100 Z2062 100),Z6104,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2943 113),(R Z6805 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4098 u12 12) u76 76),Z7589,(R u79 Z344 79)⟩,⟨Z1357,(R Z5427 u90 90),Z1357,Z1357⟩,⟨Z2229,Z6290,Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R (R Z6955 u70 70) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u78 Z710 78),Z4724,Z7753,(R u78 Z710 78)⟩,⟨(R u78 Z1529 78),Z5739,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2495,Z6492,Z2495,Z2495⟩,⟨(R u63 Z3267 63),(R Z7084 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z941,Z4890,Z941,Z941⟩,⟨(R u100 Z1857 100),(R Z5974 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6671,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3547,(R Z7214 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R Z7499 u88 88),(R u1 Z92 1)⟩,⟨Z1201,(R (R Z5046 u12 12) u76 76),Z1201,Z1201⟩,⟨Z2112,Z6143,Z2112,Z2112⟩,⟨Z2987,Z6844,Z2987,Z2987⟩⟩,⟨⟨Z406,(R Z4376 u90 90),Z7633,Z406⟩,⟨Z1394,Z5496,Z1394,Z1394⟩,⟨Z2312,(R Z6356 u88 88),Z2312,Z2312⟩,⟨Z3200,(R Z6978 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z743 79),Z4769,Z7813,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5824,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6539,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3300 127),Z7108,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z972,(R (R Z4929 u12 12) u76 76),Z972,Z972⟩,⟨(R u38 Z1926 38),Z6023,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2745 113),(R Z6722 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,Z7247,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3884,(R Z7521 u88 88),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1282 u90 90),Z5221,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2140 44),Z6184,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3016 u90 90),(R (R Z6887 u70 70) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z459,Z4482,Z7665,Z459⟩,⟨Z1429,(R Z5541 u90 90),Z1429,Z1429⟩,⟨Z2351,Z6402,Z2351,Z2351⟩,⟨Z3224,(R Z7009 u70 70),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z767 15),Z4809,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5841,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),Z6576,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,Z7131,Z3375,Z3375⟩⟩,⟨⟨(R u116 Z1011 116),(R (R Z4965 u12 12) u76 76),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u38 Z1942 38),(R (R Z6047 u70 70) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2826 63),Z6740,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,Z7282,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,Z7341,(R u65 Z24 65)⟩,⟨(R u86 Z1120 86),(R (R Z4995 u12 12) u76 76),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2030,(R Z6078 u70 70),Z2030,Z2030⟩,⟨Z2888,Z6769,Z2888,Z2888⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4056 u12 12) u76 76),(R Z7563 u88 88),(R (R Z268 u14 14) u22 22)⟩,⟨Z1304,Z5297,Z1304,Z1304⟩,⟨Z2179,(R Z6240 u88 88),Z2179,Z2179⟩,⟨Z3101,(R Z6922 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4664,Z7729,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1494,Z5659,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6460,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),Z7047,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z888,Z4856,Z888,Z888⟩,⟨(R u100 Z1797 100),Z5886,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2635 113),Z6631,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3501,Z7186,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7409 u88 88),(R u1 Z43 1)⟩,⟨(R Z1177 u88 88),(R (R Z5033 u12 12) u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u100 Z2073 100),(R Z6116 u88 88),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2953 113),Z6817,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z365,(R (R Z4108 u12 12) u76 76),Z7595,Z365⟩,⟨Z1366,Z5439,Z1366,Z1366⟩,⟨(R Z2240 u108 108),Z6298,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3163 127),(R Z6961 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R (R Z4737 u12 12) u76 76) u90 90),Z7764,(R u78 (R Z719 u70 70) 78)⟩,⟨(R u78 Z1536 78),Z5747,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2504,Z6500,Z2504,Z2504⟩,⟨(R u63 Z3272 63),(R Z7088 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z951,Z4894,Z951,Z951⟩,⟨Z1871,Z5982,Z1871,Z1871⟩,⟨(R u116 Z2695 116),Z6696,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3560,Z7220,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R Z7503 u88 88),(R u65 Z117 65)⟩,⟨(R Z1208 u22 22),(R (R Z5051 u12 12) u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2119,Z6155,Z2119,Z2119⟩,⟨Z2991,Z6855,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z424 1),(R Z4408 u90 90),Z7643,(R u1 Z424 1)⟩,⟨Z1399,Z5505,Z1399,Z1399⟩,⟨Z2329,(R Z6364 u88 88),Z2329,Z2329⟩,⟨Z3211,(R Z6990 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z747 79),Z4776,Z7829,(R u79 Z747 79)⟩,⟨Z1627,Z5828,Z1627,Z1627⟩,⟨(R u113 Z2532 113),Z6544,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z7114,Z3320,Z3320⟩⟩,⟨⟨Z978,(R (R Z4933 u12 12) u76 76),Z978,Z978⟩,⟨(R u38 Z1930 38),Z6028,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2775 u22 22),(R Z6727 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3615,Z7253,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z179,(R (R Z3976 u12 12) u76 76),(R Z7529 u88 88),Z179⟩,⟨Z1287,(R Z5229 u90 90),Z1287,Z1287⟩,⟨Z2146,Z6192,Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R Z6891 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4522,Z7671,(R Z483 u12 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5563 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u38 Z2359 38),Z6411,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3228,(R Z7015 u70 70),Z3228,Z3228⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4813 u90 90),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5850,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6595,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3397,Z7143,Z3397,Z3397⟩⟩,⟨⟨Z1023,(R (R (R Z4971 u12 12) u76 76) u90 90),Z1023,Z1023⟩,⟨Z1978,(R Z6052 u70 70),Z1978,Z1978⟩,⟨(R u127 Z2841 127),Z6746,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3649,(R Z7293 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,Z7360,(R u65 Z29 65)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R Z5004 u12 12) u76 76),(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,⟨Z2038,(R Z6088 u70 70),Z2038,Z2038⟩,⟨Z2899,Z6791,Z2899,Z2899⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4068 u12 12) u76 76) u90 90),Z7571,(R u15 Z320 15)⟩,⟨Z1308,Z5307,Z1308,Z1308⟩,⟨(R Z2183 u108 108),Z6252,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u116 Z3112 116),(R (R Z6946 u70 70) u88 88),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z656 79),Z4694,Z7741,(R u79 Z656 79)⟩,⟨Z1499,Z5704,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6468,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),Z7057,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z914 u90 90),Z4877,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1808,(R Z5955 u70 70),Z1808,Z1808⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6640,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3521,(R Z7204 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,Z7427,(R u65 Z64 65)⟩,⟨Z1187,(R (R Z5038 u12 12) u76 76),Z1187,Z1187⟩,⟨(R Z2080 u102 102),Z6124,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2961,Z6822,Z2961,Z2961⟩⟩,⟨⟨Z377,(R (R Z4116 u12 12) u76 76),Z7605,Z377⟩,⟨Z1375,Z5457,Z1375,Z1375⟩,⟨(R u44 Z2248 44),Z6308,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3177,(R Z6969 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R (R Z4743 u12 12) u76 76),Z7776,(R u78 (R Z723 u70 70) 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5752,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u49 Z2511 49),Z6508,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),Z7095,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z963,Z4901,Z963,Z963⟩,⟨Z1911,Z5991,Z1911,Z1911⟩,⟨(R u113 Z2727 113),Z6711,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,Z7227,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R Z7508 u88 88),(R u65 Z128 65)⟩,⟨Z1247,(R (R Z5055 u12 12) u76 76),Z1247,Z1247⟩,⟨Z2131,Z6166,Z2131,Z2131⟩,⟨Z3002,Z6863,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),Z4426,Z7648,(R u65 Z440 65)⟩,⟨Z1407,(R Z5514 u90 90),Z1407,Z1407⟩,⟨Z2342,(R Z6374 u88 88),Z2342,Z2342⟩,⟨Z3215,(R Z6995 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z751 79),Z4781,Z7851,(R u79 Z751 79)⟩,⟨Z1631,Z5832,Z1631,Z1631⟩,⟨(R u113 Z2536 113),Z6555,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,Z7119,Z3328,Z3328⟩⟩,⟨⟨Z987,(R (R (R Z4952 u12 12) u76 76) u90 90),Z987,Z987⟩,⟨(R u38 Z1934 38),(R Z6034 u70 70),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u86 Z2792 86),Z6732,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3619,Z7263,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3998,(R Z7538 u88 88),(R Z188 u76 76)⟩,⟨Z1292,Z5261,Z1292,Z1292⟩,⟨(R u44 Z2150 44),Z6198,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3050 127),(R Z6900 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u78 Z503 78),Z4542,Z7683,(R u78 Z503 78)⟩,⟨Z1452,(R Z5568 u90 90),Z1452,Z1452⟩,⟨Z2375,Z6420,Z2375,Z2375⟩,⟨(R u63 Z3237 63),(R Z7021 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4819 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1736 u36 36),Z5856,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2574 113),Z6602,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3418,Z7152,Z3418,Z3418⟩⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z4975 u12 12) u76 76) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2006,(R Z6059 u70 70),Z2006,Z2006⟩,⟨(R u127 Z2850 127),(R Z6750 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3665,(R Z7310 u88 88),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34518 ok34518)
