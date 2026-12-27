import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s27856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 10805813401) (lf 8265069172313467502620) (lf 10805813401) (lf 10805813401)) (node (lf 6107553867) (lf 1004403883113906214) (lf 6107553867) (lf 6107553867)) (node (lf 16175194345) (lf 7453313359374526644262) (lf 16175194345) (lf 16175194345))) (node (node (lf 110511187435657) (lf 1638595) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452267) (lf 13423247412) (lf 16040452267) (lf 16040452267)) (node (lf 133605361377491) (lf 909830485197799484) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 101160975990840) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 98965710602256) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 7896134304032744914996) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 7248535632) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657838145) (lf 120953527566416) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550643867) (lf 9297969744653746339864) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 9298167932724164952142) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 846751503984590856) (lf 7047274567) (lf 7047274567)) (lf 3506497))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 160535408967684) (lf 14362001448) (lf 160535408967684) (lf 160535408967684)) (node (lf 7315480645) (lf 91266713640998) (lf 7315480645) (lf 7315480645)) (node (lf 16309182643) (lf 1044926379995037734) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 107214866939962) (lf 13624254603) (lf 13624254603)) (node (lf 11289668611578937106450) (lf 123157785346106) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 103367511432038939215052822) (lf 122608700489796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658419804) (lf 8560172059089269456956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537345157) (lf 927851484065415184) (lf 10537345157) (lf 10537345157)) (node (lf 31339772715033) (lf 1008916280176803898) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555800657) (lf 12818677848) (lf 53332555800657) (lf 53332555800657)) (lf 3293453)) (node (node (lf 14832345243) (lf 1135017067461705752) (lf 14832345243) (lf 14832345243)) (node (lf 516143) (lf 107764958093380) (lf 516143) (lf 516143)) (node (lf 66527500754985) (lf 7231871351402665394188) (lf 66527500754985) (lf 66527500754985)) (lf 3457359))) (node (node (node (lf 1155205) (lf 107212584779800) (lf 1155205) (lf 1155205)) (node (lf 1035927981061849222) (lf 123151745286184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929465358) (lf 882810542271004722) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549861) (lf 828760193877082162) (lf 16980549861) (lf 16980549861))) (node (node (lf 85771370446980) (lf 1080981569252753494) (lf 85771370446980) (lf 85771370446980)) (node (lf 3825639475) (lf 16107765872) (lf 3825639475) (lf 3825639475)) (node (lf 1549304248956297240) (lf 1004413780866187334) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1056863) (lf 990895279363031100) (lf 1056863) (lf 1056863))) (node (node (lf 10268893319) (lf 85772107743256) (lf 10268893319) (lf 10268893319)) (node (lf 12416630964) (lf 119854821228608) (lf 12416630964) (lf 12416630964)) (node (lf 13060808272824844976194) (lf 6124949611188743929864) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3260709)) (node (node (lf 778273) (lf 109961632088092) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 122604673957896) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 846753701665669132) (lf 7315742763) (lf 7315742763)) (lf 3391835))) (node (node (node (lf 13356032135) (lf 1335336) (lf 13356032135) (lf 13356032135)) (node (lf 1342130966965346314) (lf 123153356161064) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 7584096337) (lf 882806688410271800) (lf 7584096337) (lf 7584096337)) (node (lf 66528440393785) (lf 846777890921480248) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 44531361882121) (lf 8855121781696298680336) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859493557) (lf 16107110512) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810525) (lf 122609103208522) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 990899677409542212) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252200188107210760) (lf 100065759117336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109979) (lf 1080987069293920352) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 7231889363602151653384) (lf 1876069) (lf 1876069)) (lf 3391797)) (node (node (lf 1237135) (lf 123155772080156) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 1004411577950584844) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960495) (lf 945832893065330700) (lf 7449960495) (lf 7449960495)) (lf 3178857)))) (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 15100813465) (lf 8265123215508996046876) (lf 15100813465) (lf 15100813465)) (node (lf 129206509461643) (lf 1004410480183771174) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679251) (lf 828753598149492774) (lf 7852679251) (lf 7852679251))) (node (node (lf 900803497552822404) (lf 14631067738) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959233624260750) (lf 131953475846196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810643) (lf 105015977639996) (lf 1810643) (lf 1810643)) (node (lf 16846315739) (lf 1098979471933440056) (lf 16846315739) (lf 16846315739))) (node (node (lf 1728659) (lf 123154966773776) (lf 1728659) (lf 1728659)) (node (lf 9076653869361651925158) (lf 8265123228703135580212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 115455096979538) (lf 16980353181) (lf 16980353181)) (node (lf 141304157569248) (lf 134148204101712) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 12550627467) (lf 837753097870065688) (lf 12550627467) (lf 12550627467)) (node (lf 103916399665309) (lf 8855419057754612645974) (lf 103916399665309) (lf 103916399665309)) (node (lf 6912794663) (lf 882780301003620360) (lf 6912794663) (lf 6912794663)) (lf 3195205))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 30239724199943) (lf 983080) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315480589) (lf 882810541734133802) (lf 7315480589) (lf 7315480589)) (node (lf 66528306159669) (lf 8560280133385698639910) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13624369291) (lf 113263120769102) (lf 13624369291) (lf 13624369291)) (node (lf 102816619602099) (lf 1638464) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553951430) (lf 107758515585092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067245757) (lf 945859281344397372) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1253509) (lf 7896134284241535614992) (lf 1253509) (lf 1253509)) (node (lf 35737953542169) (lf 9298167921729048674362) (lf 35737953542169) (lf 35737953542169)) (node (lf 140752589668572) (lf 134155384815704) (lf 140752589668572) (lf 140752589668572)) (lf 3490073)) (node (node (lf 12684894365) (lf 8855364980474223640600) (lf 12684894365) (lf 12684894365)) (node (lf 11806208975238779568160) (lf 1004400582565707784) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282160193960349040680) (lf 801717704855011340) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162451))) (node (node (node (lf 2617319431) (lf 1008895936929988632) (lf 2617319431) (lf 2617319431)) (node (lf 7046766631) (lf 117661166649384) (lf 7046766631) (lf 7046766631)) (node (lf 131405532717199) (lf 97862910869554) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135041812513980596) (lf 846774592386596914) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301739535) (lf 1008926176385433690) (lf 5301739535) (lf 5301739535)) (node (lf 7852171315) (lf 131955220676686) (lf 7852171315) (lf 7852171315)) (node (lf 104576584825608357357961242) (lf 108858027212870) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974943) (lf 909834882237677636) (lf 974943) (lf 974943))) (node (node (lf 14429642899) (lf 8264843990133075312664) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 981897981886939214) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 630578719991365640) (lf 1876163) (lf 1876163)) (lf 3211559)) (node (node (lf 188431) (lf 1080949679992406044) (lf 188431) (lf 188431)) (node (lf 13490495621) (lf 1004423672310235144) (lf 13490495621) (lf 13490495621)) (node (lf 16846250187) (lf 882782498147827724) (lf 16846250187) (lf 16846250187)) (lf 3318163))) (node (node (node (lf 22541666164741) (lf 123156241842216) (lf 22541666164741) (lf 22541666164741)) (node (lf 129204361715851) (lf 138546787581992) (lf 129204361715851) (lf 129204361715851)) (node (lf 12396716473473078771728) (lf 101161445752888) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 66528306077753) (lf 9002857885863061717048) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389081661512728584) (lf 6641530507245635469328) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1499191) (lf 819754092523339828) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 1044957722653294666) (lf 8389369947) (lf 8389369947)) (node (lf 1958079) (lf 990902974870585418) (lf 1958079) (lf 1958079))) (node (node (lf 101715094462601) (lf 113259898847256) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150620029082) (lf 138551887888504) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 860261) (lf 6936804508817045258248) (lf 860261) (lf 860261)) (lf 3473719)) (node (node (lf 1826959) (lf 8043591149838238384156) (lf 1826959) (lf 1826959)) (node (lf 8486430125394151096454) (lf 1004418175020449804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194319) (lf 76973062357004) (lf 16175194319) (lf 16175194319)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 9298167905236374257692) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 105014501179430) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 8117414160427787976742) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885787659) (lf 1335416) (lf 2885787659) (lf 2885787659)) (node (lf 16107552912) (lf 12214337590) (lf 16107552912) (lf 16107552912)) (node (lf 16443482309) (lf 103361341546556) (lf 16443482309) (lf 16443482309)) (node (lf 16846119099) (lf 101162318233656) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 810727102059282448) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 100063611715638) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 1044957723190165586) (lf 778331) (lf 778331)) (lf 3285391)) (node (node (lf 1286173) (lf 1008889885857677336) (lf 1286173) (lf 1286173)) (node (lf 103916332548252) (lf 1008923972329013334) (lf 103916332548252) (lf 103916332548252)) (node (lf 15638257831) (lf 1044909887320621064) (lf 15638257831) (lf 15638257831)) (lf 3162439))) (node (node (node (lf 73733) (lf 1008895936393117712) (lf 73733) (lf 73733)) (node (lf 10847144907794660253702) (lf 100059853537320) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7315628113) (lf 1004418177033715754) (lf 7315628113) (lf 7315628113)) (node (lf 112434676557187077582389300) (lf 8560118005998136262698) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1946296333) (lf 123158725681248) (lf 1946296333) (lf 1946296333)) (node (lf 102816619585683) (lf 15033172032) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 1044942872669577284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 103361341423676) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1482909) (lf 8043744265628499492880) (lf 1482909) (lf 1482909)) (node (lf 66524279119897) (lf 13422755904) (lf 66524279119897) (lf 66524279119897)) (node (lf 140752589668512) (lf 122610311331932) (lf 140752589668512) (lf 140752589668512)) (lf 3490077)) (node (node (lf 12684861581) (lf 8855401009271242670104) (lf 12684861581) (lf 12684861581)) (node (lf 11806492703664705568800) (lf 1004406080123928584) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080992019110461640) (lf 828739302619283468) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342675))) (node (node (node (lf 9597689991) (lf 10940022812) (lf 9597689991) (lf 9597689991)) (node (lf 3825541129) (lf 13422755880) (lf 3825541129) (lf 3825541129)) (node (lf 1071978770998018190) (lf 122607492595762) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986667575) (lf 990889780731052082) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 1135030264486920288) (lf 11745239183) (lf 11745239183)) (node (lf 11363716799950966136882) (lf 131955757547606) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510733373595) (lf 108858899685446) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 945863679390908484) (lf 2105591) (lf 2105591))) (node (node (lf 7896026202252887867526) (lf 83567179005976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 67623924949035) (lf 1008923977697722454) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 6936723444023752441864) (lf 1892547) (lf 1892547)) (lf 3244331)) (node (node (lf 1319063) (lf 98966515908636) (lf 1319063) (lf 1319063)) (node (lf 12027664488512300269574) (lf 860278797688422412) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930667) (lf 882782500026875916) (lf 68727060930667) (lf 68727060930667)) (lf 3473761))) (node (node (node (lf 9740061023700435124228) (lf 12080930868) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944578863022218) (lf 11677466670) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470404365078690807826) (lf 1044940129259290680) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445950812216) (lf 8560172056890246201400) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88520417976457) (lf 9297861653864642740240) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 1008905279020466228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321693) (lf 115455096930384) (lf 6510321693) (lf 6510321693)) (node (lf 8658067569) (lf 8560280153176907939914) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715631349897) (lf 131951596797976) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026805) (lf 963883578008715342) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564549) (lf 828737104132898824) (lf 7852564549) (lf 7852564549)) (lf 3506491)) (node (node (lf 4362346525) (lf 109961632284700) (lf 4362346525) (lf 4362346525)) (node (lf 110514274869385) (lf 990868890211549196) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 8560280119092047478796) (lf 16040911055) (lf 16040911055)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 160532187643908) (lf 12482723880) (lf 160532187643908) (lf 160532187643908)) (node (lf 6241787979) (lf 990896932522786854) (lf 6241787979) (lf 6241787979)) (node (lf 16577880275) (lf 882796792335859750) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033517067) (lf 107214598045750) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 12214796342) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184259268) (lf 909834883244310596) (lf 134155184259268) (lf 134155184259268)) (node (lf 68727329366109) (lf 1044936275868319800) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1253523) (lf 837748699823554576) (lf 1253523) (lf 1253523)) (node (lf 66524279136309) (lf 927841586850152502) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 120959097602136) (lf 1827035) (lf 1827035)) (lf 3211529)) (node (node (lf 10478164998020038606860) (lf 963880281621315608) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 138551150149788) (lf 9298167939321234718810) (lf 138551150149788) (lf 138551150149788)) (node (lf 16577781927) (lf 74774039166984) (lf 16577781927) (lf 16577781927)) (lf 3342663))) (node (node (node (lf 565253) (lf 13087473688) (lf 565253) (lf 565253)) (node (lf 127005875298439) (lf 109963645501480) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241689613) (lf 122606955888682) (lf 6241689613) (lf 6241689613)) (node (lf 13724936103172250566708) (lf 990885382684540970) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 702640716170477700) (lf 1008919579315667022) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929043885775664726162) (lf 13826064462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769369) (lf 122608700719172) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153060609606779068) (lf 1044938474623008828) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3691192343) (lf 9298122862643030704144) (lf 3691192343) (lf 3691192343)) (node (lf 66524279021593) (lf 1008919572671742016) (lf 66524279021593) (lf 66524279021593)) (node (lf 876647) (lf 127558314983528) (lf 876647) (lf 876647)) (lf 3522847)) (node (node (lf 8117414157133615939724) (lf 10469310492) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 1004411577682149384) (lf 680003) (lf 680003)) (node (lf 131957033582792) (lf 828739304498331660) (lf 131957033582792) (lf 131957033582792)) (lf 3178841))) (node (node (node (lf 11208351879) (lf 981891931620196380) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 1135024762163740712) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465169) (lf 1099000916571226162) (lf 5436465169) (lf 5436465169)) (node (lf 16577781943) (lf 1098976173398622258) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 684626312492679184) (lf 11745222791) (lf 11745222791)) (node (lf 12685058227) (lf 131956025983066) (lf 12685058227) (lf 12685058227)) (node (lf 8191345281055680184474) (lf 122609103142986) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 107759387934788) (lf 2056439) (lf 2056439))) (node (node (lf 48932092846089) (lf 83570937102360) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001394393267) (lf 1008926176720978010) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 8560036922513145774088) (lf 1925283) (lf 1925283)) (lf 3506479)) (node (node (lf 1269911) (lf 13423050780) (lf 1269911) (lf 1269911)) (node (lf 127007486189767) (lf 1004406080392364044) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211051) (lf 909804096448970764) (lf 7584211051) (lf 7584211051)) (lf 3162467))) (node (node (node (lf 110511187370119) (lf 1335360) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567594852366) (lf 138550143057966) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 1099000916973879352) (lf 16309215443) (lf 16309215443)) (node (lf 2056315) (lf 909828285167910968) (lf 2056315) (lf 2056315))) (node (node (lf 720655664502898824) (lf 963849490866176016) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107859607) (lf 963880283500363828) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 120952655151184) (lf 15101305051) (lf 15101305051)) (node (lf 8658034785) (lf 127550328864848) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107144219) (lf 810731500105793560) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860085) (lf 981897976518230094) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241477) (lf 846751502105542664) (lf 15638241477) (lf 15638241477)) (lf 3375425)) (node (node (lf 6509830169) (lf 1008916278163537948) (lf 6509830169) (lf 6509830169)) (node (lf 110514207752328) (lf 76973062479884) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129722695761) (lf 6936741474914936373286) (lf 62129722695761) (lf 62129722695761)) (lf 3506545))))) (node (node (node (node (node (lf 90117) (lf 3309941) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 927827293198991388) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 1004406082137194534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952553) (lf 828753596270444582) (lf 17248952553) (lf 17248952553))) (node (node (lf 684626317392527492) (lf 13825761358) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745419407) (lf 113261777895476) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 1004413780195098684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 990893079265935416) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237139) (lf 9664200720) (lf 1237139) (lf 1237139)) (node (lf 135801968418967) (lf 8265069185507607035956) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980386013) (lf 14966161488) (lf 16980386013) (lf 16980386013)) (node (lf 17249050865) (lf 1098999263142838352) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 819738699360550936) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 1080977168320561230) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274535) (lf 7453367386077380771848) (lf 7047274535) (lf 7047274535)) (lf 3522881))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 14630469672) (lf 1368103) (lf 1368103)) (node (lf 5033730061) (lf 122606687453222) (lf 5033730061) (lf 5033730061)) (node (lf 9224480056519836713138) (lf 91266713518118) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 1135009371618508858) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357227335731) (lf 131953878499386) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 135804116164807) (lf 945863686705791044) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419772) (lf 882808888305942588) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12147990681) (lf 981894679593959440) (lf 12147990681) (lf 12147990681)) (node (lf 66524279136297) (lf 1080973874214862906) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471084095537184) (lf 7248535640) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3457297)) (node (node (lf 103914386186381) (lf 7896134288639582126104) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 12818677855) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 747674509326467084) (lf 66528037642341) (lf 66528037642341)) (lf 3490127))) (node (node (node (lf 13221601413) (lf 109964250251288) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 8053588008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929432590) (lf 1004410480989077554) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664461493) (lf 8560118010396182773810) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85771571798148) (lf 117660831383638) (lf 85771571798148) (lf 85771571798148)) (node (lf 64325255864371) (lf 1638520) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 108858027147334) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 1044938474891575356) (lf 1007727) (lf 1007727))) (node (node (lf 12282175639) (lf 6862891440528599253016) (lf 12282175639) (lf 12282175639)) (node (lf 101717040857240) (lf 1080987063388209216) (lf 101717040857240) (lf 101717040857240)) (node (lf 1892581) (lf 6789032397843495747592) (lf 1892581) (lf 1892581)) (lf 3309861)) (node (node (lf 221207) (lf 963856087935942684) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 1004418174752014344) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 8117414146134136815628) (lf 7181262891) (lf 7181262891)) (lf 3473755))) (node (node (node (lf 7305658333200028598407) (lf 13086752808) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380318601226) (lf 1135030259721961512) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 6510223377) (lf 1004410481391730744) (lf 6510223377) (lf 6510223377)) (node (lf 70926621122649) (lf 8117414170323392626744) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 82209907356971112272592904) (lf 684626316250775568) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443187381) (lf 138554572243056) (lf 16443187381) (lf 16443187381)) (node (lf 6510321755) (lf 990902975072010314) (lf 6510321755) (lf 6510321755)) (node (lf 2023647) (lf 1044942872938086468) (lf 2023647) (lf 2023647))) (node (node (lf 10330573028833030774792) (lf 102264782405656) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 138001260044443) (lf 123158725066848) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 765686708812726280) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 1564823) (lf 131951865233436) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 76972189941772) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 76971720179724) (lf 7449731119) (lf 7449731119)) (lf 3211625)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 981870488727535644) (lf 15100813457) (lf 15100813457)) (node (lf 129207314768011) (lf 1004411579695415334) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679219) (lf 7231970444888118886438) (lf 7852679219) (lf 7852679219))) (node (node (lf 900803498022609030) (lf 15033720928) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16174669969) (lf 12080578612) (lf 16174669969) (lf 16174669969)) (node (lf 16443400389) (lf 122608163684412) (lf 16443400389) (lf 16443400389)) (node (lf 16846315707) (lf 945857082723811384) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 131951059927056) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9298167918430513791028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 990907373118521426) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162371) (lf 120953527566424) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 9297996766251510611992) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021045) (lf 981902374564741206) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040927463) (lf 909801898767892488) (lf 16040927463) (lf 16040927463)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 1335363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 16912449576) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241787973) (lf 1004410480452206634) (lf 6241787973) (lf 6241787973)) (node (lf 68727597867109) (lf 1044926380263669798) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624500363) (lf 113263121031246) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 13825065024) (lf 100617462112403) (lf 100617462112403)) (node (lf 999917328870719638) (lf 122608700555332) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067049149) (lf 103359999246396) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1482905) (lf 8043708236831480463376) (lf 1482905) (lf 1482905)) (node (lf 66524816023605) (lf 113263120072768) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709958095008) (lf 1044956066809110620) (lf 123709958095008) (lf 123709958095008)) (lf 3375389)) (node (node (lf 14832378013) (lf 927825094175735832) (lf 14832378013) (lf 14832378013)) (node (lf 11806492703664705601592) (lf 860288693024784392) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196222757368004648) (lf 6936804511016068513804) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195219))) (node (node (node (lf 4764803079) (lf 1008913529116033048) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174537) (lf 119860189937704) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998051014) (lf 122607492530226) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 9002857882564526833714) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 1135026965952036954) (lf 5301985295) (lf 5301985295)) (node (lf 4094107701) (lf 13825409102) (lf 4094107701) (lf 4094107701)) (node (lf 104576584825608357357895706) (lf 122608834773062) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 909834882774548548) (lf 909407) (lf 909407))) (node (node (lf 12282159239) (lf 9297861658262689251352) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 1008919579651211342) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 8559919828922833928200) (lf 1876131) (lf 1876131)) (lf 3309863)) (node (node (lf 778263) (lf 85769960357916) (lf 778263) (lf 778263)) (node (lf 1026930679425286276) (lf 74774039224328) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250155) (lf 882782498684698636) (lf 16846250155) (lf 16846250155)) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 123158389325864) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199679471754) (lf 98967723868206) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 1004418177973239864) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 882806687403638840) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035389081661512712200) (lf 6862891436130552741904) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772796967) (lf 819754096281436212) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 111057922941002) (lf 6241869853) (lf 6241869853)) (node (lf 9445859000902036996286) (lf 1044946171204337738) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805780617) (lf 117657945423896) (lf 10805780617) (lf 10805780617)) (node (lf 9224227824150619963546) (lf 8043744299713359953998) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 7231952413996934955016) (lf 7852630117) (lf 7852630117)) (lf 3277113)) (node (node (lf 8191210140627507527822) (lf 8264952078723155656732) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466154191170060422) (lf 105012756414476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194287) (lf 1098955282677628940) (lf 16175194287) (lf 16175194287)) (lf 3195245)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 11677319208) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 122606687223846) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 8560136018197622521894) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033271307) (lf 1597560) (lf 5033271307) (lf 5033271307)) (node (lf 16107552912) (lf 13423263798) (lf 16107552912) (lf 16107552912)) (node (lf 1810629) (lf 1099000917242314812) (lf 1810629) (lf 1810629)) (node (lf 9298289549712696230074) (lf 1098979471933505592) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161436819) (lf 9297969740255699828752) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 109963377573942) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 115455969452114) (lf 778327) (lf 778327)) (lf 3293443)) (node (node (lf 10478020867438799962124) (lf 83570937298968) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 138551150198964) (lf 9298167937122211463254) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040911047) (lf 74774039101448) (lf 16040911047) (lf 16040911047)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 1008913528579162128) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192706764806) (lf 109963377033256) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6241787917) (lf 105014769680426) (lf 6241787917) (lf 6241787917)) (node (lf 13724936103172250681396) (lf 8560136020396645777450) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9887580933094851559428) (lf 13423370360) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 16107044928) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769431) (lf 1044957722250641476) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606975708) (lf 1098981670956695612) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1482885) (lf 8265105194513416765456) (lf 1482885) (lf 1482885)) (node (lf 35737953443865) (lf 138551887888448) (lf 35737953443865) (lf 35737953443865)) (node (lf 843877) (lf 1098999263142862940) (lf 843877) (lf 843877)) (lf 3522845)) (node (node (lf 14832345229) (lf 8855446045267516456984) (lf 14832345229) (lf 14832345229)) (node (lf 565315) (lf 882810539452432392) (lf 565315) (lf 565315)) (node (lf 131957033582820) (lf 828739303156154380) (lf 131957033582820) (lf 131957033582820)) (lf 3359063))) (node (node (node (lf 10134560903) (lf 837759151358033948) (lf 10134560903) (lf 10134560903)) (node (lf 7046897705) (lf 1008919572671741992) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092016033906830) (lf 1004423675128807474) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 1044932977064804402) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 83572547584016) (lf 13892722831) (lf 13892722831)) (node (lf 103916265447603) (lf 14362280022) (lf 103916265447603) (lf 103916265447603)) (node (lf 138003407855819) (lf 122608834936902) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 107758045757508) (lf 2105583) (lf 2105583))) (node (node (lf 1253401) (lf 109961363652632) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 1080981571735781462) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 747672310303211528) (lf 1892515) (lf 1892515)) (lf 3326251)) (node (node (lf 1319055) (lf 100066027552796) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 1004393985764278284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389533805) (lf 9002893890470824935436) (lf 8389533805) (lf 8389533805)) (lf 3490145))) (node (node (node (lf 9740061028098481635332) (lf 12080144436) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8633913991695749628042) (lf 13423198254) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512451469747699730) (lf 101162318291000) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643491687329514818043960) (lf 882806689282687032) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731940489) (lf 9664004112) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 98964100087860) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 12818514000) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 990902975944425546) (lf 8658067553) (lf 8658067553))) (node (node (lf 828750302635278472) (lf 10201530392) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222026781) (lf 9298122896727891165262) (lf 35738222026781) (lf 35738222026781)) (node (lf 958565) (lf 8560117987306438590472) (lf 958565) (lf 958565)) (lf 3178813)) (node (node (lf 6509830173) (lf 1008892084880932892) (lf 6509830173) (lf 6509830173)) (node (lf 128106595147913) (lf 1004423672578670604) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 990868891083964428) (lf 16040911023) (lf 16040911023)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 160535408967720) (lf 524328) (lf 160535408967720) (lf 160535408967720)) (node (lf 7315529803) (lf 1004423674323501094) (lf 7315529803) (lf 7315529803)) (node (lf 16577880243) (lf 882796793678037030) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722763) (lf 1008906383028650038) (lf 9597722763) (lf 9597722763)) (node (lf 32439150206995) (lf 138550679928886) (lf 32439150206995) (lf 32439150206995)) (node (lf 1761367) (lf 1004413780731969604) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 1098979471933669432) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12147990675) (lf 9297996761853464100880) (lf 12147990675) (lf 12147990675)) (node (lf 35737953558569) (lf 8855401025763917086774) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 120952655151192) (lf 1827031) (lf 1827031)) (lf 3293449)) (node (node (lf 10478164998020239958028) (lf 981894680130830360) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 532543) (lf 1135026961187274842) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 8560280116893024223240) (lf 15503777959) (lf 15503777959)) (lf 3162443))) (node (node (node (lf 9463472261) (lf 878300893584719896) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 1008908577555300392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315431437) (lf 860288695843356722) (lf 7315431437) (lf 7315431437)) (node (lf 16980549875) (lf 1044928579018293290) (lf 16980549875) (lf 16980549875))) (node (node (lf 702640716170477700) (lf 1080977171206242382) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061900174174208146) (lf 14362935382) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248956297302) (lf 1098986074036666436) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1139548161054572732) (lf 103361341489212) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5838675991) (lf 1008885489422041104) (lf 5838675991) (lf 5838675991)) (node (lf 94300641405253634983526424) (lf 1080977167783411776) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 942183) (lf 1099005867393450088) (lf 942183) (lf 942183)) (lf 3178789)) (node (node (lf 270363) (lf 810733698323644444) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 909801897895477256) (lf 1614019) (lf 1614019)) (node (lf 131957033566408) (lf 9002839847275296391180) (lf 131957033566408) (lf 131957033566408)) (lf 3211609))) (node (node (node (lf 13355835527) (lf 1008913529384468508) (lf 13355835527) (lf 13355835527)) (node (lf 1342104577880973322) (lf 1008926169741606952) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 62128917192783) (lf 860290895269298232) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577650871) (lf 7231970454783723536440) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 7600743184681767469072) (lf 13892706439) (lf 13892706439)) (node (lf 134702859460787) (lf 131956428636256) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956933029675162) (lf 1004418179181199434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 1098986069003206724) (lf 2056431) (lf 2056431))) (node (node (lf 10330428900450345598984) (lf 1134990677302902808) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399583387) (lf 1080983770759037018) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 747672312182259720) (lf 1990851) (lf 1990851)) (lf 3522863)) (node (node (lf 1269903) (lf 113260167282716) (lf 1269903) (lf 1269903)) (node (lf 113812943986823) (lf 882810539720867852) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211047) (lf 8117477196528920117260) (lf 7584211047) (lf 7584211047)) (lf 3195235))) (node (node (node (lf 84122371432581) (lf 548928) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142328850567594819598) (lf 100067638165556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134419) (lf 882810542942093372) (lf 14430134419) (lf 14430134419)) (node (lf 8389615707) (lf 909828285704781880) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 1008885487810969616) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1008916279774150708) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218715) (lf 122610311200848) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034753) (lf 7248478288) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 7896017195049270280216) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 9298140911126400680014) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 846751502642413576) (lf 16443547845) (lf 16443547845)) (lf 3408193)) (node (node (lf 4362346513) (lf 109961632743452) (lf 4362346513) (lf 4362346513)) (node (lf 127556839325832) (lf 122604942622732) (lf 127556839325832) (lf 127556839325832)) (node (lf 13577380161132323242088) (lf 6936777503711955402790) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539313))))) (node (node (node (node (node (lf 155653) (lf 3342709) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 8043744272225569259548) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 882810541465698342) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541480) (lf 828753596807315494) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7379382255801213173892) (lf 14362632278) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (node (lf 14832787653) (lf 103360469008444) (lf 14832787653) (lf 14832787653)) (node (lf 16980599003) (lf 1044936275599687736) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269907) (lf 13422952464) (lf 1269907) (lf 1269907)) (node (lf 135801968320663) (lf 8265105214304626065460) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 134148203995216) (lf 15101304989) (lf 15101304989)) (node (lf 17249050849) (lf 127550597431376) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627475) (lf 7600878297068635340824) (lf 12550627475) (lf 12550627475)) (node (lf 11658900736126696767540) (lf 1135020364117508174) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7449927751) (lf 882780299124572168) (lf 7449927751) (lf 7449927751)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 15033172008) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315628107) (lf 1099000915765919782) (lf 7315628107) (lf 7315628107)) (node (lf 2007157) (lf 1098969576328790054) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 13087211584) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158069854226) (lf 12483231802) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 118211661586583) (lf 945863680263340100) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 891816085681651772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286297) (lf 1008916277358231568) (lf 1286297) (lf 1286297)) (node (lf 66524279136281) (lf 8265069188806141919290) (lf 66524279136281) (lf 66524279136281)) (node (lf 106390194929471084095471648) (lf 14966161496) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3490065)) (node (node (lf 121506572230797) (lf 8043708241229526974488) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 1004379691844468744) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 8560036924712169029644) (lf 66528037642281) (lf 66528037642281)) (lf 3539279))) (node (node (node (lf 1613957) (lf 963859940656201752) (lf 1613957) (lf 1613957)) (node (lf 3825541159) (lf 138546787123240) (lf 3825541159) (lf 3825541159)) (node (lf 131405532717255) (lf 1004411580500721714) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549813) (lf 9002839868166017318962) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171471) (lf 1135024766928781398) (lf 1171471) (lf 1171471)) (node (lf 4094074931) (lf 16913072252) (lf 4094074931) (lf 4094074931)) (node (lf 51133398278219) (lf 122608834707526) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 9003056046445689634876) (lf 1007711) (lf 1007711))) (node (node (lf 14429659287) (lf 702645109048705048) (lf 14429659287) (lf 14429659287)) (node (lf 12416630936) (lf 123153356161088) (lf 12416630936) (lf 12416630936)) (node (lf 1925349) (lf 7231754255613330292744) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 221199) (lf 981870486713860124) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 74773166751752) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 846753703007846412) (lf 16040943819) (lf 16040943819)) (lf 3490139))) (node (node (node (lf 1122313) (lf 13423108136) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 131949449314344) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965201) (lf 1004411580903374904) (lf 7583965201) (lf 7583965201)) (node (lf 70926621122617) (lf 8560136028093227171896) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10035389073414974177288) (lf 702640709391581200) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16443220149) (lf 16912449656) (lf 16443220149) (lf 16443220149)) (node (lf 68725987057755) (lf 1004423676739420234) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 1098986069003436100) (lf 2023615) (lf 2023615))) (node (node (lf 10268893321) (lf 10201071640) (lf 10268893321) (lf 10268893321)) (node (lf 7010609527555859234970) (lf 1135030264822464608) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 7231925392399170682888) (lf 7852597349) (lf 7852597349)) (lf 3408183)) (node (node (lf 1826967) (lf 10469965852) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 122604942393356) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194347) (lf 990868890010124300) (lf 16175194347) (lf 16175194347)) (lf 3260777)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 1008894837687255184) (lf 9298140883638609985564) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1053962173398212802) (lf 909832139229970470) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332403) (lf 846767994779959334) (lf 8255332403) (lf 8255332403))) (node (node (lf 900803498022609028) (lf 15033983072) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1425552) (lf 138550545711156) (lf 1425552) (lf 1425552)) (node (lf 1728709) (lf 990895278490615868) (lf 1728709) (lf 1728709)) (node (lf 16846250203) (lf 990893079266000952) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161207443) (lf 9664659472) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 109963377115190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1004423677276291154) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 1044956067077619804) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 109961363849240) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 9298140915524447191126) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577798375) (lf 74772696924168) (lf 16577798375) (lf 16577798375)) (lf 3293509))) (node (node (node (lf 1089541) (lf 10939924496) (lf 1089541) (lf 1089541)) (node (lf 10846928735012546469894) (lf 109963242799144) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 7315529797) (lf 1004411579963850794) (lf 7315529797) (lf 7315529797)) (node (lf 68727597867061) (lf 828755795293700138) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7453250302387237781643) (lf 117661167542358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 14362001472) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108007568553951382) (lf 990899676537126980) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719037) (lf 990895278289190972) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12147990661) (lf 8265069165716397735952) (lf 12147990661) (lf 12147990661)) (node (lf 31339638497305) (lf 119860189937728) (lf 31339638497305) (lf 31339638497305)) (node (lf 1153045214564941984) (lf 1044957723861254236) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391773)) (node (node (lf 103914654638221) (lf 8043744270026546003992) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 1004403881100640264) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404873) (lf 7231952416195958210572) (lf 132506789404873) (lf 132506789404873)) (lf 3227987))) (node (node (node (lf 2617368583) (lf 107212585238552) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 123158724870184) (lf 57728185999399) (lf 57728185999399)) (node (lf 999912930287337614) (lf 1004418177570586674) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 882803388868755506) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 1080987066810892384) (lf 9731956875) (lf 9731956875)) (node (lf 7852204085) (lf 138552290541646) (lf 7852204085) (lf 7852204085)) (node (lf 121510733439179) (lf 1004423676470984774) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 8560199085085080240196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642887) (lf 10200875032) (lf 14429642887) (lf 14429642887)) (node (lf 33539064422427) (lf 1080977173689270350) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925351) (lf 630578721870413832) (lf 1925351) (lf 1925351)) (lf 3162411)) (node (node (lf 86441664369572614215221262) (lf 1134992876326158364) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 122604674187272) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 8117450174931155845132) (lf 15772246187) (lf 15772246187)) (lf 3408225))) (node (node (node (lf 79790579942186610048679940) (lf 13087211560) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944579064422562) (lf 100067235512366) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618214931) (lf 105015709204536) (lf 50033618214931) (lf 50033618214931)) (node (lf 66527500640313) (lf 882806687940509752) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956877) (lf 702640711002193936) (lf 9731956877) (lf 9731956877)) (node (lf 65424767508531) (lf 9297996781644673400884) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605853) (lf 122609103372362) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 111057922818122) (lf 2105473) (lf 2105473))) (node (node (lf 12416458905) (lf 119856968712216) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 8265105228598277226574) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 7453313342881852227592) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 2214830105) (lf 9297969746852769595420) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 76972190007308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 990868890010189836) (lf 16040943823) (lf 16040943823)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 3557105669) (lf 12080021544) (lf 3557105669) (lf 3557105669)) (node (lf 8634058124478159274122) (lf 1004418176765280294) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 846767996659007526) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885804043) (lf 16912769148) (lf 2885804043) (lf 2885804043)) (node (lf 1966224) (lf 123157516910646) (lf 1966224) (lf 1966224)) (node (lf 2007261) (lf 1004411581708681284) (lf 2007261) (lf 2007261)) (node (lf 2072701) (lf 8560280143281303289912) (lf 2072701) (lf 2072701))) (node (node (lf 10537345171) (lf 819734301314039824) (lf 10537345171) (lf 10537345171)) (node (lf 31339772813353) (lf 8043708257722201391158) (lf 31339772813353) (lf 31339772813353)) (node (lf 778319) (lf 122609640243282) (lf 778319) (lf 778319)) (lf 3318163)) (node (node (lf 10478164998020239958042) (lf 1134990677303099416) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1135011022429913244) (lf 1080981566367072342) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040911015) (lf 1098953083654373384) (lf 16040911015) (lf 16040911015)) (lf 3260743))) (node (node (node (lf 106501) (lf 107212584583192) (lf 106501) (lf 106501)) (node (lf 100617059360903) (lf 100063611633704) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315529741) (lf 122606955724842) (lf 7315529741) (lf 7315529741)) (node (lf 13724918087124272316468) (lf 882798990822244394) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 86321394720907) (lf 138551888207996) (lf 86321394720907) (lf 86321394720907)) (node (lf 6863008549520194945170) (lf 983104) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348761) (lf 107764958199876) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153060609606975676) (lf 945859281747066940) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 810733705035399300) (lf 8855401004873196158992) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 66524816023593) (lf 963883575726948416) (lf 66524816023593) (lf 66524816023593)) (node (lf 876645) (lf 1099000919389798492) (lf 876645) (lf 876645)) (lf 3359007)) (node (node (lf 14832607389) (lf 1008889887468552216) (lf 14832607389) (lf 14832607389)) (node (lf 581699) (lf 882780300131205128) (lf 581699) (lf 581699)) (node (lf 1080992019110461640) (lf 8117396131735627300876) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 89620667170844) (lf 11208302727) (lf 11208302727)) (node (lf 7046766601) (lf 1008923970718318632) (lf 7046766601) (lf 7046766601)) (node (lf 6510223439) (lf 97863783407666) (lf 6510223439) (lf 6510223439)) (node (lf 16577880247) (lf 97863783284786) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 6641512492847125954576) (lf 11745222795) (lf 11745222795)) (node (lf 12416622771) (lf 138552827412566) (lf 12416622771) (lf 12416622771)) (node (lf 120410684874907) (lf 1099000917913403462) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 990899676335702084) (lf 2105567) (lf 2105567))) (node (node (lf 31337759301641) (lf 963853888912687128) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916399648939) (lf 117661166927958) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 747672310840082440) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 1564833) (lf 102265050841116) (lf 1564833) (lf 1564833)) (node (lf 12027736550504384708614) (lf 860288693293219852) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 891789697402585100) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 123156980039726) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 122607895412792) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445145505848) (lf 891813886658396216) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805715085) (lf 109960826781712) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 1135006070465888308) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369885) (lf 6376063056) (lf 8389369885) (lf 8389369885)) (node (lf 8658067521) (lf 115454627168336) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 8265123242996786741326) (lf 68723839311931) (lf 68723839311931)) (node (lf 827461) (lf 828737105475076104) (lf 827461) (lf 827461)) (lf 3277117)) (node (node (lf 2214797329) (lf 85769960554524) (lf 2214797329) (lf 2214797329)) (node (lf 128106595131529) (lf 1044912086343999500) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040714415) (lf 1044912086612508684) (lf 16040714415) (lf 16040714415)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 160535408869380) (lf 1638440) (lf 160535408869380) (lf 160535408869380)) (node (lf 5436432397) (lf 1044926379995160614) (lf 5436432397) (lf 5436432397)) (node (lf 16846315731) (lf 891803991053746214) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403029131) (lf 107214598504502) (lf 10403029131) (lf 10403029131)) (node (lf 63225878454323) (lf 12482773050) (lf 63225878454323) (lf 63225878454323)) (node (lf 48934106587207) (lf 107757508788287) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329235005) (lf 882808886426894396) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286291) (lf 79172890787856) (lf 1286291) (lf 1286291)) (node (lf 35737953558553) (lf 8265123229802647207990) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 122610311200856) (lf 1827023) (lf 1827023)) (lf 3326217)) (node (node (lf 10537361549) (lf 1008916277895102488) (lf 10537361549) (lf 10537361549)) (node (lf 516155) (lf 1080987063925211232) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 1044909887589253128) (lf 1908841) (lf 1908841)) (lf 3359055))) (node (node (node (lf 1122437) (lf 878301993096364056) (lf 1122437) (lf 1122437)) (node (lf 1035927981531652258) (lf 1135009369000722472) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315628045) (lf 1004403883919212594) (lf 7315628045) (lf 7315628045)) (node (lf 139104664576181) (lf 93465736773674) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79174300680324) (lf 1008923975214694486) (lf 79174300680324) (lf 79174300680324)) (node (lf 8929061901273685835922) (lf 14631370842) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549291054346977304) (lf 1098986069003329604) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1153060609204125884) (lf 1098981670956761148) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 5838921751) (lf 1080943083460100112) (lf 5838921751) (lf 5838921751)) (node (lf 101717107974297) (lf 113257751363648) (lf 101717107974297) (lf 101717107974297)) (node (lf 843843) (lf 134148204101727) (lf 843843) (lf 843843)) (lf 3195173)) (node (node (lf 270359) (lf 837755296490520604) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 1004413776705437704) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 7231970430594467725324) (lf 1925227) (lf 1925227)) (lf 3277145))) (node (node (node (lf 11208417415) (lf 1134996726765027356) (lf 11208417415) (lf 11208417415)) (node (lf 1342130966965370923) (lf 1135026961187029032) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 53331750412305) (lf 1004406083345154104) (lf 53331750412305) (lf 53331750412305)) (node (lf 1112522164304265398) (lf 7453331383668640809016) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13892968591) (lf 7895891089861657165840) (lf 13892968591) (lf 13892968591)) (node (lf 16443154611) (lf 15033368672) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029609626) (lf 111063492919370) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 990899676335767620) (lf 2056415) (lf 2056415))) (node (node (lf 10330573028833030774806) (lf 95667712540696) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 138001394393243) (lf 119860190183514) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990819) (lf 6789167505832317108232) (lf 1990819) (lf 1990819)) (lf 3162419)) (node (node (lf 1564827) (lf 117658213859356) (lf 1564827) (lf 1564827)) (node (lf 127008023060679) (lf 882782499154460684) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 8560199054298754662412) (lf 7584211023) (lf 7584211023)) (lf 3309923))) (node (node (node (lf 110510650499205) (lf 1597504) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452199) (lf 102266661453876) (lf 11745452199) (lf 11745452199)) (node (lf 16309248211) (lf 1004410481660166204) (lf 16309248211) (lf 16309248211)) (node (lf 8389615675) (lf 909828287046959160) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570224147) (lf 79172890591248) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669463) (lf 1080973873812209716) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353243) (lf 127550328922192) (lf 16980353243) (lf 16980353243)) (node (lf 8657969249) (lf 134148203937872) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361555) (lf 8264952076524132401176) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 8855446074954330406990) (lf 35738221977629) (lf 35738221977629)) (node (lf 134155989721284) (lf 8117414143935113560072) (lf 134155989721284) (lf 134155989721284)) (lf 3440961)) (node (node (lf 6509830161) (lf 7896134290838605381660) (lf 6509830161) (lf 6509830161)) (node (lf 127556839309448) (lf 1099000914021089292) (lf 127556839309448) (lf 127556839309448)) (node (lf 13577380161132323242064) (lf 6936804525309719674918) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3178869))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 10805780625) (lf 8265105201110486532124) (lf 10805780625) (lf 10805780625)) (node (lf 120410416439435) (lf 882796792805621798) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 8560118003799113007142) (lf 1990771) (lf 1990771))) (node (node (lf 900799099506311300) (lf 14362894422) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384971407) (lf 123157382692916) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443482323) (lf 1004418178241675324) (lf 16443482323) (lf 16443482323)) (node (lf 16980598971) (lf 101162318168120) (lf 16980598971) (lf 16980598971))) (node (node (lf 1466515) (lf 113259361976336) (lf 1466515) (lf 1466515)) (node (lf 7010591510958326464662) (lf 9298122882434240004148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 115461539430482) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248952545) (lf 1099005860212703312) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111123) (lf 819738703118647320) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734477227950108) (lf 8265123247394833252438) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7986798663) (lf 882780299661443080) (lf 7986798663) (lf 7986798663)) (lf 3178821))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 56628003282983) (lf 16107044904) (lf 56628003282983) (lf 56628003282983)) (node (lf 6241738765) (lf 1004403883382341674) (lf 6241738765) (lf 6241738765)) (node (lf 68727597867123) (lf 1044926379995103270) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476885643) (lf 138549404860480) (lf 11476885643) (lf 11476885643)) (node (lf 11289920815357093109778) (lf 138550948364346) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 135804116066455) (lf 1004418178778546244) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672121417788) (lf 909830484728037436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12147957893) (lf 1080973871396290576) (lf 12147957893) (lf 12147957893)) (node (lf 35737953542185) (lf 8265105217603160948794) (lf 35737953542185) (lf 35737953542185)) (node (lf 106390194929471083827036192) (lf 134153237332056) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3424537)) (node (node (lf 10805813389) (lf 8265069170114444247064) (lf 10805813389) (lf 10805813389)) (node (lf 1564847) (lf 1004393985495842824) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 747674511205515276) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293521))) (node (node (node (lf 1105927) (lf 963877532842246168) (lf 1105927) (lf 1105927)) (node (lf 2751782921) (lf 113263120072744) (lf 2751782921) (lf 2751782921)) (node (lf 113813078204559) (lf 1004413779524010034) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547829) (lf 846774591849726002) (lf 16443547829) (lf 16443547829))) (node (node (lf 3154255887) (lf 1008926174237950042) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299827) (lf 123159127523406) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626072694859) (lf 1004418178912763974) (lf 67626072694859) (lf 67626072694859)) (node (lf 974959) (lf 891820483728162884) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 900805697581842456) (lf 12282159251) (lf 12282159251)) (node (lf 12416614552) (lf 1135030259721961536) (lf 12416614552) (lf 12416614552)) (node (lf 1990885) (lf 7453115184498247565320) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 778267) (lf 1008892084880736284) (lf 778267) (lf 778267)) (node (lf 15369576645) (lf 122604674023432) (lf 15369576645) (lf 15369576645)) (node (lf 16040943787) (lf 7453367388276404027404) (lf 16040943787) (lf 16040943787)) (lf 3244381))) (node (node (node (lf 22541666164743) (lf 13423370280) (lf 22541666164743) (lf 22541666164743)) (node (lf 129205167055019) (lf 1135039055815114792) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192721) (lf 1004413779926663224) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528306077785) (lf 846777892263657528) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035389081661512728588) (lf 85771570872336) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1098981675520925874) (lf 8265123225404600696878) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332555816989) (lf 1044946171204460618) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 111056580640842) (lf 1958111) (lf 1958111))) (node (node (lf 12416393367) (lf 13423018008) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 131954818089072) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 801715505831755784) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 1564815) (lf 138548935098396) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 945832893937762316) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194343) (lf 1044912086343876620) (lf 16175194343) (lf 16175194343)) (lf 3309929)))) (node (node (node (node (lf 9518817189505810874372) (lf 3449251) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1368227) (lf 1008892086491807772) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 1004413778718703654) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 846767995316830246) (lf 7718199347) (lf 7718199347))) (node (node (lf 1138699) (lf 16107462768) (lf 1138699) (lf 1138699)) (node (lf 1966254) (lf 102266795671606) (lf 1966254) (lf 1966254)) (node (lf 2007251) (lf 1044940129527726140) (lf 2007251) (lf 2007251)) (node (lf 16846250171) (lf 1044936275599753272) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 927841584031465526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1044950569250971730) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 1099005860212736104) (lf 3219847) (lf 3219847))) (node (node (lf 8043618171440365453450) (lf 927825091357048856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971869) (lf 8855446079352376918102) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638257863) (lf 990866690986868744) (lf 15638257863) (lf 15638257863)) (lf 3342661))) (node (node (node (lf 872488965) (lf 927831143100301328) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109426215) (lf 1008905279020367912) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5436383245) (lf 909820589593149482) (lf 5436383245) (lf 5436383245)) (node (lf 13724936103172250681444) (lf 828755795830571050) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1155085) (lf 123158725419104) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 14630469696) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553853078) (lf 1004423676336767044) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224522429) (lf 1044938474622943292) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1286277) (lf 927820696129224720) (lf 1286277) (lf 1286277)) (node (lf 66524279119913) (lf 131954818023488) (lf 66524279119913) (lf 66524279119913)) (node (lf 1153045214564941984) (lf 120953527591004) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3473693)) (node (node (lf 121506840682637) (lf 8265105198911463276568) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705601568) (lf 860290892048072712) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 132506789388489) (lf 7453313345080875483148) (lf 132506789388489) (lf 132506789388489)) (lf 3277139))) (node (node (node (lf 4765048839) (lf 89620666974236) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 131954818023464) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 105015306551346) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 97862441107506) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 123158389522528) (lf 9731956871) (lf 9731956871)) (node (lf 7852236853) (lf 123159664394326) (lf 7852236853) (lf 7852236853)) (node (lf 138003542139083) (lf 1044943972181205062) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 909834884116725828) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 819738698689347608) (lf 14429905047) (lf 14429905047)) (node (lf 67624059232299) (lf 981902379933450326) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990887) (lf 6789149491433807593480) (lf 1990887) (lf 1990887)) (lf 3195179)) (node (node (lf 1319067) (lf 95667980976156) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511682) (lf 1099000913752653832) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1126030764498567338) (lf 8560172032700990390284) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3440993))) (node (node (node (lf 9739988966106397196292) (lf 11678277678) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053937981793255562) (lf 102266258800686) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470512453668972421186) (lf 122607895248952) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445950943288) (lf 8117450199120411656248) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956873) (lf 7895909104260166680592) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 109963242897460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 1099000918181838922) (lf 8389402717) (lf 8389402717)) (node (lf 8658067577) (lf 111057922883658) (lf 8658067577) (lf 8658067577))) (node (node (lf 12416393353) (lf 123155503644696) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 8855401038958056620110) (lf 1548349) (lf 1548349)) (node (lf 893029) (lf 828737103596027912) (lf 893029) (lf 893029)) (lf 3391803)) (node (node (lf 2214830097) (lf 8264979100320919928860) (lf 2214830097) (lf 2214830097)) (node (lf 128106595147973) (lf 122604942458892) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 76973062422540) (lf 16040943791) (lf 16040943791)) (lf 3260781)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 6778429481) (lf 12214255656) (lf 6778429481) (lf 6778429481)) (node (lf 5436432453) (lf 122606687289382) (lf 5436432453) (lf 5436432453)) (node (lf 16443662515) (lf 882796791798988838) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885902347) (lf 1008913530995081268) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 131953610063926) (lf 1466419) (lf 1466419)) (node (lf 2007237) (lf 909834889686761540) (lf 2007237) (lf 2007237)) (node (lf 68727732084797) (lf 990893080339775544) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12147957907) (lf 819734305072136208) (lf 12147957907) (lf 12147957907)) (node (lf 31339772813337) (lf 8265069186607118663734) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843423) (lf 1099000918718709842) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 85837127663781805736280076) (lf 927851484602286104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551150198940) (lf 1008926171352268890) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 1044909887320686600) (lf 16577781959) (lf 16577781959)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 10939990040) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 102258876825640) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628101) (lf 1004423674591936554) (lf 7315628101) (lf 7315628101)) (node (lf 13724936101522781798452) (lf 93464394596394) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86321394720901) (lf 1008919577168183374) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273753084066) (lf 16912449600) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426882073) (lf 107759388057668) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445872513900345000124) (lf 990895278289256508) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237015) (lf 963849493148254224) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 981897974504865856) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 127550597431391) (lf 942181) (lf 942181)) (lf 3490079)) (node (node (lf 121508719730829) (lf 1080947481506611224) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 1004410478170505224) (lf 614467) (lf 614467)) (node (lf 128108541542600) (lf 8560117989505461846028) (lf 128108541542600) (lf 128108541542600)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 963877533110681628) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 117655797940264) (lf 1400875) (lf 1400875)) (node (lf 7583965263) (lf 122607492759602) (lf 7583965263) (lf 7583965263)) (node (lf 16577781975) (lf 1098976173398556722) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 6715299469142098378768) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025331) (lf 123159932829786) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675210) (lf 111057050402890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 1044942872669454404) (lf 2105535) (lf 2105535))) (node (node (lf 31338296188937) (lf 1008889885857480728) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399648923) (lf 1135024767264325718) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 8117315064743311228936) (lf 1925315) (lf 1925315)) (lf 3457327)) (node (node (lf 1826977) (lf 10469507100) (lf 1826977) (lf 1826977)) (node (lf 118211393167559) (lf 1004403881369075724) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 909804095912099852) (lf 1957999) (lf 1957999)) (lf 3539297))) (node (node (node (lf 110510650499207) (lf 12483584058) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049810471) (lf 11677925422) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698602707) (lf 1098983324787834936) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955257345633878072) (lf 891813887195267128) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10805715081) (lf 927820693310341136) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669491) (lf 927851486481334324) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441861148) (lf 14965997648) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658034801) (lf 120952453791824) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 6715425574329711493144) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 8855419053356566134862) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 7231970428395444469768) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 4362346521) (lf 981894680399265820) (lf 4362346521) (lf 4362346521)) (node (lf 127556839325892) (lf 1044957718492545036) (lf 127556839325892) (lf 127556839325892)) (node (lf 1974385) (lf 1098955282677858316) (lf 1974385) (lf 1974385)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 1315106070263562244) (lf 13825065000) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 6241738821) (lf 105014501408806) (lf 6241738821) (lf 6241738821)) (node (lf 16846315699) (lf 91265371340838) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476770955) (lf 102265520652346) (lf 11476770955) (lf 11476770955)) (node (lf 32439284424723) (lf 13423296570) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215151126) (lf 107758515519556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68726792364093) (lf 882808886963765308) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1482899) (lf 1134986279256588304) (lf 1482899) (lf 1482899)) (node (lf 66524816023607) (lf 1008908577555349562) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 127558314950744) (lf 1843297) (lf 1843297)) (lf 3178765)) (node (node (lf 12684861595) (lf 109961364307992) (lf 12684861595) (lf 12684861595)) (node (lf 516151) (lf 122607492390962) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 6789149493632830849036) (lf 66528037642343) (lf 66528037642343)) (lf 3408207))) (node (node (node (lf 13221568645) (lf 878304192119652376) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 13422297128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1004406082942500914) (lf 1695823) (lf 1695823)) (node (lf 16443662517) (lf 6936804531906789441586) (lf 16443662517) (lf 16443662517))) (node (node (lf 85771571798154) (lf 1008923977362178134) (lf 85771571798154) (lf 85771571798154)) (node (lf 1482805) (lf 15034024032) (lf 1482805) (lf 1482805)) (node (lf 1549304248486510616) (lf 1099000917779185732) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1056887) (lf 8560280145480326545468) (lf 1056887) (lf 1056887))) (node (node (lf 10268893331) (lf 702645107438092312) (lf 10268893331) (lf 10268893331)) (node (lf 101717040857240) (lf 981902372551442496) (lf 101717040857240) (lf 101717040857240)) (node (lf 942187) (lf 134155384815724) (lf 942187) (lf 942187)) (lf 3227941)) (node (node (lf 270351) (lf 85766202261532) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 74773166686216) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 846753701128798220) (lf 7315742795) (lf 7315742795)) (lf 3342681))) (node (node (node (lf 13355901063) (lf 1135014318951071772) (lf 13355901063) (lf 13355901063)) (node (lf 1342130966160039946) (lf 1080987063388209192) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 62127843434513) (lf 882810542673657912) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528440393817) (lf 846777890384609336) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1187857) (lf 8264825971336519286800) (lf 1187857) (lf 1187857)) (node (lf 12685090997) (lf 138553498501216) (lf 12685090997) (lf 12685090997)) (node (lf 9224371956382669815962) (lf 111057050468426) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 107759388000324) (lf 2056383) (lf 2056383))) (node (node (lf 10330573028832560988168) (lf 98966247473176) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 102816351084699) (lf 1135026966287581274) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 6936741458422261956616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227955)) (node (node (lf 1826971) (lf 119857237147676) (lf 1826971) (lf 1826971)) (node (lf 118210990497927) (lf 1004410478438940684) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584210991) (lf 909804097791148044) (lf 7584210991) (lf 7584210991)) (lf 3342691))) (node (node (node (lf 110511187370117) (lf 1638563) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452175) (lf 12080119860) (lf 11745452175) (lf 11745452175)) (node (lf 14698569875) (lf 1004411581171810364) (lf 14698569875) (lf 14698569875)) (node (lf 8255135803) (lf 945857082321141816) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570256915) (lf 1134986279256391696) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 1135017069340753972) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 127558314950736) (lf 14832853149) (lf 14832853149)) (node (lf 8657969217) (lf 1044956066809086032) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 810731503863889944) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 1008919574282502222) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 8560136001704948105224) (lf 1892455) (lf 1892455)) (lf 3473729)) (node (node (lf 6510092321) (lf 8043708243428550230044) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 1004400584578973734) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323209296) (lf 7231952430489609371686) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3195253))))))
set_option maxRecDepth 524288 in
private def p27856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18043754f258b363c92227c51701a6113a7e4c6f507593f1e2b580311ed93f162b785c101223dcc12f8fc39e6a1cea7e0c3bd0a3a146c1f64fbf8512029406e84109f7b026412f475d902a1d727ddc0d301f13ee612882471bfd15b62b68ed90ae23c222b6c56b0ada3b6a7dbc11309050bbe1cf82ee8e1b1c343c44f8987363e227dac2f31e493ece76984371ded3ec6769843b1bc53ebe050840e9f5b146c795802b02fa07aa7d5c7790eab208c3aa4fa983aa079c07c472d90361cb2340c14502e5030e34186810abd02fe05f8013018508fe107823e9f4f02842084f25841e3c927d2ceed1db23e6c7644eed9dda108c2108de89ddb3bb421d8dd69f471724208840d004a1a242af4fa18aee16ca0e2c1c501cd3e7e34285010d713e760bc84ca9f3710a42108dc89f33177c2ff46bd8a3a037435e4f978142104a7cac68908fa136a7c9cd851b2610ec6a44f919f223b6421c8de89f2310dc21e8dc89f1f3794780843b1da93e3628781ff1f1214947c5c7810fa71f543e94f8983fe0ec27c3c041020a00aa7c2c67f02f60d4a7c1c3a30d1e3e062f286ea9eff145c282852c9efb01141e54f778c42044c15c4f6f8ad2087a7b4c589009e0f527b3c2471ecb08747afc0710e331cf4386c8170e31128e2518e8f0af23de2251c4a31ae200c43868e8b9ed239ea3f1c46b09311d3606f82908e2f1a1c3754715836e0302386c7150a92151438683b91d163a4420984cd1d1a10c4740470f8e061aca386c4a31ae215847b18e6d1d2209543868db3008608743a287170f623a042fc85490a8a1c5420984c30ac2152c39e870f0fc616a429d85810b0639dc7028061005603ec2188e8d099a1d323c9c0df01791d3623a8e8a8e8f095410e471581421c466d98e910e1b10d474044a39eca3a4c2a585490a8e150c63687110036008c04787150a7614fc304860b1d1639047b38e6d1d223da473d80ab014238bc6d980351ebe1cec38687470e9a09843c983491c0a0af412482e90466013c73b83f107d61294251830c9ed33da47484f679ece1c4238ace910e2a3da620d8e808e2b16747b2857d0e223a4c2b08e7b014236cc01a87151c0a1e4c3a6870d0e763d7c7b982c91c811e4e3888e7b015638bc2e0808f0036152c2a1825f04ea08fa38ac711014236cc01a80ab1c5e17042ce8f650afa15842c18249043a1cec38687d90a820ee42468e8a8e233d9474987931ede152c2a487151cda00fc01581071c82182c2b08e911ed21c4410d4f698f26152c2a18c6d18de09247b48e049ee700d411047118e821c4440086370d32124c7464f6f8a9615241648e41007a041c01547159ee61d0c38a878d00720ecc7b74f73807215841104f7180763dc27b6c2cf04411e4e7b980351b663a443c98f771cc11e4e7b68e2f1ee6015c73b858100aa3814023801d0b82000c7b28e930ac2152c2a38249059e086c39d870d0e8e1d343ae823304c21e4c1748349057a39027b6c0551c0a3d94749856104920b3c7b6821a9ef702e40ce81a703d53dd61ad81ea9ee73dcc02a8f751c093de67368f639ec63a423f6c8070fd93dde0298051002231b46378f7681e306b407880b89eef03cc05c81ad034607aa7bac561049208727b9c01d008e015c73b8e910e761c343ec874d0e8e01547028581076a00447b28e930ac2152c2a3824904660ba47b68e2f0b8215043058e41057a0d2413080911b663dc607980bc9edf15841e24f6d8a8a152c02b8e770b020154702873b0e1a1d1c0238249046209d41374f6b859e1a6c31b4f659eca3a427b4c23f05063da27adcf5b0e993da62a58549007a00ac082816b01ee020a7b3ce91084210ec73d80a11b653d962bd8e6d1ec710b47404f618e22200431b4f5f8af23a3c2b0854b0a92151c2a18c6d18de0874110825504920afc1678045020e35c470282bb0572398402a82ff047e0d5c01580d503d606a40b581349ebb196c0a7830a9eb720543c34f5982d605940f54f578c3e1a4415d4f558cb6053c2564f5380860f2a7a8c7290faa20427a7c39f0272193c17886750ec6208c4044f4d8d0a136a046c09f0171022e046801101153d2e28b85309e870efc7a14f498b220be402e82409e8f3d140b681349e8b04140f5816702693d0e2e680ab08213d0604f827d04dd3cfe09a8023020a03d405c4105820a040c0f546bd8bea113a35dc6bb0d9e1af279ec05f00553c7e10982dd1e3d3cee28e844e8f2f1f243cb4f398d9a17fc41088230fe51e6e40a879a8f231c343c84793800a0b1c3c94f378f2220543f04f35902a1d32799c14503d51ebe38887ae9e6316041e94f2f8e1e1f8a3c9c34b0c160a9a3a7c70f0f251d263a488170e9d1d7e40a87468ea31d7c40387509e5b1f44391c7f70e453cae0a4814d00553ca60a58147005504fe0a0813f00553c9e342818309b53c960308240875f0e6c1d74f2385aa041c15c4f219e420cac189832714693c867908b11062a290a790c319065e28c218bcf21062e0cc418c8982862f3c84588831713253c8619583130652261a78fc1070c2e0ae278ec1d103b206e278dc201028605ca78bc17f0306104a725c1d303b606e2722ce451e2e0b341608e4a9c8b0b2c7224f198dae1b3c0c083689e2f3c5c722c2cf058a391278bce3f059239a278acb6108c6249a789c46108ae2d2a788c1ff0759) (q (ReplayFast.packedGroup 6 0x40fe7c58524a07b1c8c074503b8fea17fa81cc0a101811fee3c187faa06f082c2975035841614b2819c7f90a4d40c6102852ea05f1ca43c0502d8bba17fa3fcc7d30ff140ae2f1827aa05316447f150138f5e1e2a264c67b09913fee0f081729fe708247a547538ea61ce27f5c05100a607aa7f3c12f023a00aa7ecc00f0e6d3f560e687dc9f9f17a42284fc9807602e47dfc01b01053ef62b890169f470d1c7cec12507313e6e2f486049f230f5c2574f8f819203a27c6c6f31f0313cc2914f7b8226188415d4f6d841e3fca7b5c2131fcd3cfe0208f3e9ecf01047bd4f4f874a3f627a0c20f1fd53cc61df8fbe9e2300c47b34977841e404a436c3251e9d218e2b98f6a906b0e6c7c648299f223e3a296c5170a59209e2148fce904b00cc4bb46838d063e02411c83510d920861078ffa90370e847ea481990c6261a40bc39b1f9120562e18fbc901f14447ce4807876a3cc23fbc5731ed91f5620d8f9a81e300ec07847c9877e3e8a3e2c2111e810ec61cd83b084f30e8413c4403876e100a292c50f0a490f3e1da83ce87ab0ed41ea42f1873e0bc213dc3a104f51e161cd8f10875b0e6c1d643ab87360eaa1d4c39b075111ce1dc847287a30ed41e843d3876a0f4a237c3b908dd11c61dc84708997144426544418a2a110239ac7850e691e0e3c287828eb71e143ad41cd8faa0732398c7d50e611e8e3ea87a28eef1f543e247258faa1c92394c7d50e511d163bb87448e3b1ddc38e400f8f92003a3d3c7c90f4d1c863e487208feb1fdc3fa47a18fee1e823abc7f70ead1ed640787b49003206c40c47c190361f023b7c81b0edd1d8640d87608fb7208c3ed471390461c4a3d9c8230f651e76411879c8edb208c3b6476390461d8a3f8c7f110011ef63f887bc8eeb1fc43ba476b8fe21daa3e3c8070f8d1eee40b87ba8fb320543ec470b902a1c2a3d4c8150f511b3641486cc8fbf209436647dd904e1b323edc8210d9915063ed85408fb31f642a047398fbe150239bc7dd0a81073639b81cc8e6b1ce40e647138e6a0732007c713001d1c2e385800ea04f15ac7b64353873a0d4a264c5110991127e289849e8943144c25044438a2a110a23ac3b908e9148e2878522a02b084480a500d83fe4032802c3a320093d3628c8f4c8a63145c2984a438a2e290a7f2c6db1fc93f8e1078fe29fa3146c7e84fef84223fba7efc3a31fbd3ed62cd8fb49f131c047c440998b8602627d7c3bf1f5d3ede3108fb69f2f0efc7cb50258ade3dca811c2051efd3d5e1098f569f0b0e747c24fa7877e3e9a7b4c3b51ed13df61dd8f7c9ea70eec7a94f958a323e52793c5011e4d0a261d3828888a71474229426b842209aa137c21104dd09b6108826c87970eec1e544d78a32135a20ac3bf0829103e1df840e881b0efc2064f2384263c8a226c51d0899112e28e844a88a314742284309874a0c22186c3a506190c3e1d2830e86db0e8c1b6436787460d9a1b2c3a306c909061078240847b083c11e4243841e090a138c21104e10ad610982b48573084c15c44838782120a11dc20f04750fae1de83ea8963146c25844af8a3612ba256c51b09590c1e1d2830686170e9418542bd84260af215bc213056d0aee10982ba84e7084413943ed877a0fb21f4c3bd07d10f961de83e487cf0ef41f34411877e1042209c3bf082512a628d84a88957146c25544df8a32137a26dc51909b5136628c84d889bb146426e4f17877e3c5a295c5170a5514a628b85288a5f145c2975011877a4042575c21115d53d5628d8f549eef084c7bb4f5d874a3d727a4c20f1e91408601e8fe90269407e0ae901d8f9e1c9e4078726a03715dc2d990198a9e19223dbc7d50f6d1d9e4078766a02f18d4401c3c50f1a200a80ac27f014609ba809c059201e08fa808c0610b360fb2807c0d901aa00aa1e2c3b3078900862a88021047d403628787010a4514b6281852ca01705147fa500983e20dcc0bb8194a00f07cc3eb81950e671e143994ff183fe3fc2802c68706cd149e2878526a00716442db4a318bce17942af4983874a050c183495182fa00aa4a7c7cf101b203c406486390c6260c4a8831f129d260e19b83251461218e19c8323066a260a41ad003106a0cdc431500386720cd442050018b2216ca7ffc0551ffb00f40414ffb84fa09b27fcc55f0b66030c7c04ff7850a18041474a358da21b643594987946a261a552caa513c93fd628d865707ba12ba7f9c7031f023f842af486d90da2294199884c9fe3143c38085231f160eba7f7c3bf0b9a157a552cab506e62a92588c04101190da61d183689487082429647538eee1d4a51aca4306660c7451a4a4394860c845884987930e256418d89929fdb006401080829fd73f847f14fe9803a020a7f3c2bd005609940c4836a9fcb1b4c35c4fe380aa09027f0c5990b2a1baa7efc68706d13e063818f809fbb1f9c38dc7c90e353f6e10381729fb30c340a1814b01113f5e107859104793f56063827a86d70e8c1b54fd387461a1c1b54af3830206e2575c5cd015609c212dc09104b52ba62f985ef0abd12fe24e84be92ff024413045318e0e14c24bcc4b7096a2d8a4bbc56707890c5e18b897712f22ba419b8aea92f30c741928af292ef0c5c4bf8977063e25e27e8c14509593f3e21384231dc1026604c82608f1b1f243c64fcd839e07640b94fcb8c06) (ReplayFast.packedGroup 6 0xe9c116831d14e130ee34d85c10ba92f561d283a321ca0b5415f8bd1074e00e461d88050e8a087c122918722822f5261dc3a50746439416c82d5057e0a5c8c48c3b2316316c3358c88a31700e484087f6987700e45e8918b187509ce1d183a704e546261d280390746439415f8bd12312462e122916aa3130e941d190e505aa0afc8bb8607052e18d461d518797a209145d5c247175546163348634a2570e9c8a04bd18dd21b5c5e8912a9fbb17e42d4407180e23f742d4475186961d4263bc5810b5130ee1d28c771e3e30ea8c1c1b10181459e04880931852459c64b5181859a087a8bfc033078a1c3403847378f2e1cda8bec7910f0e0f123a9c5c30ea602628bdc325066e2a428bcc1010e1545de1d183a5020e0af28bac13b22163d440ae5173809601ca8b8c5550c9145be0a98342a2db00e48b5d081043d09ce04f8272a2d3420410e516787460e9c8b2c5cd015609ca7b7c03105923dba608d09d0b512f466088bd0a2c700441e5516187aa11cc8afc7af0f2943de25a8b96983f12dc25c8932927724dc47184b512751c6638c821c839b145406581cc91af235c18f88d8801f003c3a14c19a1ee2d2c22c892498230e941d38fd697a32f4460c8c110862307a606c085180b006c05d4bd189263014608842f082e2f44606915d808206cc81c515ba16606528acc581079d13362668f96a2af015c1f55149832245228aac37b153944ae1d3912aa2a71d043f88630a2a30e8c1d2914f8226188415e514d87ea452e01f83caa2931a541cb514782620e5a7b0cf610e8145163f685d48ea3000c00282610ea20a9a8a1c7f30bfd4506079828ca27f0e8c1d39134a27b06c41c8513b869644e62e0897ea26f199c5455135813e09aa899c58100960f52898c039221d44be31a912d8fe21d02895c605051d2d861d283a70fb7015411d449f896e127a1cec39d0cfa1f6a493c7630ef1248649389211696117c492492188ce116c4904927924e2d3422e8b60a13f187c84f4197816207bc0cb50378e0e40da894c63b0c822ba2893c6d1095d4496291894f0ced448e0ec84dea147032c8515121806209442b982cd1e7b01cc38c821e821b07ac0868f3ca23f063434884daa23b0334067802a82fb05fc0be911b80f601d40155119a08e0ec288bc1770cfa0d4a88ac659061d444e271840108aa3ba2858c1fd08ba42c2888c651027a0bc224fc13b0c9a127a3b7c76f0fbd443e2ba83c485573ca401582ab06153e1e04f82111f0d443632783250cdd3c3e19281390c9e0bc274dce9b1d3219ac7874e9b8cce19b474d4979933a25e45a8502d8b4a40b2841c14f09612d560fc9082933f07e40b04999933e2d5425c8998933f12cc25a899ea0c307e4830510b8c9a19c2086c111021a07aa884ceef1bde108c76f4a0d89de13c42718a0ca20f11dc2545105823e00aa881c2d920e14406880893b08aa24ba880c46308b22dfa87fc3a3030207aa85ec0db0bd242f287ec18106d543ee87d8b9d127a11745c150fba1f6119c22f8b7ea1f724ec22d892ea1f317d406e84509fa70e347e9504383fe410a87bc45508c624822ddc1811fbd16e62dc85430b7507160f787250e62071287acf2d01cd43ce08c8129005543c601d80b8a1df11dc25650ed8e4e056a875c04904651a9e33d86a68ee31dc40ca50e9807a0212873c7a10fa13e1614c8f84a1cb041c15a50e3829e12ba870c145095d437e23b86d909b507260e480e8a1bb007409a47358e6a1e9286dc7310329137636786d309ba43660ed8f3a8e671ccc0cb47718e621dc286bc1451f2143560ed84dca1a711dc7aa50cf9e5e1e22725ce4b0372433c07c50d180ee00aa4a8c51d08a207ac1ed8950a19f00f403b90aca0f341e41d850a187464282866c03d1fd600aa865cfeb01054326393877d0761431e1058530a18b1c1c2944e15848e3852861cf2507f543061059094a17f082c29550bd87b6114285dc7030d7142e66c882491aa542de39881929eff1f043e64205840a1c1c7bf50b5875e065c859c7310f0142c606480e6a10342041e250af8c3619727d6c0b71f5942b60be817f005542ae0f582ff05111e7e3e0879e9fa706047e950a98da21b6435c50a78ca61baa852c4012147178c22050a18d160da484fc61b0dd509e62f18278a13b3cbc39e509b8f021f4c29350998d1e0daa27dc68509f61ae284bc73b04414256382852ca12705dc1b98196a0bf0e0482f507386f641ca848c6e10511423e2798f998de6149240dc7d10fea1c8c3e58755018e177c7cc881b049e03a2799c51b1e65423637a908b875e4226353908790021dea842c121022a00aa818c705206140fe0ff903ea107149c80e8160a1031d143c7507f9e5a149a83ec67f0802132a83dc3ad20f340bc0b050779e520c3283ac69109bd41ce0bb84f3200d41c60a1830a903f010405d47338e66207a837c63b0d6541b60a1830ca0d71644833506987b2157a833c055047d07160e28196a06b1c1c81a50658bd61812831c591047d418609d8160a0bf1bd41d7505d8306137282dc59b07d54166102852aa0af076c07c505582f213b433d84caa0a713842955051840a1414295504f879a0fe2826c3d708a21b84257504b8dfe0eba824c20b1e95411e3928780a08b146c23b8f26a063141c81850438e020eba81fc701207e0eba820c0410181))) (q (q (ReplayFast.packedGroup 6 0x3f0601f87e2995f095410f4b9ba25a087a262cc0b00aa46aa23ac5830b0243dc663859d0daa1c2c23686671f8211d436e8519005e2f4c16f8131202e2f242498c2b23d21adc65784c5141613d45cd50178cce14cc29d9016a1ef16042c1870b08da199c299853b091a460a385c497179216042c1859d005e2f4c87b870a88eb160c2c0919b198e3cf42ce8253005e2f4c299853b22da2f246158caf092e11b48b087fd100a1ea43a2821f000a11d4262849323d1466e2c185811e7a209c33685330a76123c246846d23072f2480bc039202d2ffe622901117fd331e28d851d182a404466351618a6614ec8c251378a3614745dc9011174d43de28c851d08423ebc6574fc18b02160c89b88269ec300bc5e982bf059a3cf47b08c0b1edf0bcc1a04f618082146c28e90111f82300c00d91829e7b146c28e8c6520223002788c2551edd2f4e28d851d17a5200e31b80391005345604f826e99df06c468e4cdb81e6020a665c0491e7925ee4bd91c912f925ee25984b912f5320e0b78c5781e63ffa61cc5190a3a028420a4c2b8a3214747d74bcd8b7e1f625dec2eb045d25fe04f80c08e3f0ca40ae902f075917462e885a6805f00bc5fb8bbd18561c2c38f91e11a291c2e28d851d0b061604385471f8a3214742b4871f12fe16f4206471f812200d42b485190a3a1c7c39d821d1ee61d1c1298249057e2f3463a8c23007a05bc7ff80df016606442078023026925fe1dc8f350fb225fc30786090692315c8f38d3e986f01247884c2b887a10d421d8cfb092632825dec02f23be30e421e843b186e124c6154037820e04d2017c02f21ee10a401b90f7092a2fdc2448cef19b6320c8b08bbd0e8e1d0c3c684931995336e2448cdb0c12158c34d9027059e3d828b0c48919b62fdc2b1916105be05bc1a3516199de18245fb8c6704a619a4166912f0439326e2c18049049e08c201bc03722c2124c64d5161885243da3a3c5690e8d43de249919aa0ff0b345454d3582de020a68ec2df0731332e66d8c9b177a0ee4412442783fe1c041d88f8b201900be01784271995343668686690cce31ba686cd290cda31e2665c43319b132be28d851d0b061604607901119811cd639a844098a7159c12a85aa9837117406481fd20fe03a25e4c51b0a3a160c2c08b719812404464a48278a36147460b901119951f9e01e816f0fc70154044470b98464044669446d8a361474612901119a9024e08382ba805f209c5fb851b0a32339469a80930aca00bc2368caf0e1634341e08fb718a6347430586670592405a385cce5104e024c5fb8d35005e1f8c236cbf71a6a15942468d0d1a3a199c8f483b70a2e146c28c851d16e21274666901123ca306c5e48049049e16ac3f087e70e161c6c23690f700e52dc628d85190a3a2e2c2008b70805f47a40008005006e00bc6578bc9091a47946868d1d199a182424e9160a3d3146c28e85830b02306c8088ccc9ee715a47b951e78c2e041c16e82ba904f125c8cd843b104e326a8cdcced084632e27f4c2f31e3d34ee2ba919a9a7300547f44d2d89722dc268fc6f919ff148c674c94f0ce932ce09d81f9096a1bcc80f852297ef2fdc6748d3919fe10846594d1180ae3f0267fc48d1a22125c69d8d3917ee33a467f86dd0daa145c28c8d1f092634b435984c50d322e6c2598b98a3cb146c28e805707e20f9a8f1c0df0519478628d85190a3a103c20680230aaa120a5fbc5190a3a47847d78bf6a3c334e421e843b1a5a124c65951df8a32147405585cd0829477623089a8a3b7421c35151d98a3614645f051d786aa0e428eac1e503ae02040b94279819609e28e9c6450d65473e25e87bb0f1133fe8e78cfea07706cc05f4cffa076145c28d851d23a62db422b8cfea3a740ec2308cfea077145c28d851d171e2dbc22a8cfe9f0b40ec1d847f98ff217fa3b7c67f0ede3e128e8c6ff0755473e37386d50c0940ee81d877ea39b421c35251cb85e60cfa8e4c4b716092f861e08fb697a72f848088bd2a38f015c1f3508b8d2206341b5498987020dec4c4467b8dea19ec845505b897213bc338894f0a45415e030905a9fbf0e2c7ef47178e061c5a60fc1cf20ad24ee60f893aa38b013c11851c38b2246aa8e0c27d047d46fe2c783e8a37b155413851bb8dc218128dcc667097546de34284d6a36b18bc2e985a6a36709bc2a6823ea363173420951afa13a08728d6c58100960f4a8d5c2f3048143ae2c190eaa35316042d551a785e60ae28d2c6d90da2468e32186b4a34302a4055836aa107196c841519f87ca0fb402b83fca33700e411042a782020b14153919b044146761d28340a10315d401c9080a3371d7439d50b583e242d28ccc1010c1e11d28cbc00b054d46561ba8a7e90271e0c40951938df60ec28c8c381154d463e0c88390a31b0644060518b8ebe08c28c4c3f307d509ce13985750ade32d28a0c015004602f2895c01b0179303601d8c0c98b7005461dc02301752f561e2901308e52ece289847284e745445e883a3074a3c7c8bb90e50c0e155415f82d505b22f545ed8ca31976317c63d827307720914614821b0e761d0c3a0873f0e361fc43f6912b176600c462d8c7b19760e9c14985f7187632d262dcbd100921d7c1d183a501be01b462d9141063a0cdc54783750c6145065e883a3074a2a4454e822b845609643ec4c5b97a2) (ReplayFast.packedGroup 6 0x49be1c189d6a4db0b7c35a526b82562a2a934c3c1077a12a2310c213078218842af4839906e20e42af48939122224c2af488d911622342af5267834a0302932c2ad0615498e18f91faa4c33cac25746bf852e188a33bc4791fa119ce33b86bf0ce5497e23c84a8a4bb0824298525b828a43ba92cc0a304dd1e7e83e879f211d495e09d907a932f11544cb5203866e480a92ad255066e0cac4af525592ca0cc453f52538702278282ecabf08aa2ae2280c50120b90e7e3278511073d494637c8526a49f02c44ec524d85523d72925c14f061d1dbe0b783fc873f0e7c3b75007a00e149252bc4b514ad492602b844ca48f073c26d524589e60e043c252438a121ada920c2a91fbd48fe1548fdf247b0764187523b8272439a91ccb8308aa2e7291bc64d094148d637e852685e31d9c17852338c9e0c9433a4647878e191c2be5231821e07aa917c4b90df205847a88670a45b053c186518ba3161cea907c01d010945161c686b89e5b451439f40e39e5a038a8e2c5892389468e0e88f4a902f483c5694733821e487a353c1f10702205a0dec7c10ef506ee22d8a24833705e439986a6833306640dd819a82c71b6c36991a282bf058c0de815e832b070c0ca522ba44a01842fa919a936f2e744db84b5172948a637d907aa44f0174120507b83ee41ea61dc09d18753dee7bd830e96772d0c22a8b3aa44b018411f520d80ba4832493c6fb03ee249a911c1f724430eb44098674a3fb1b6c36991fca43f0d5c15d521d83f212e409c86f9203d486e393815ca4331bbc3168670a42f12e456d52158026006c044521380aa014c18752118df207e425c8526980b0044602496b92de12cc4b5520f897212dc5674ad392e62b7425a8ad29877068c05c4749808230ea118c74904611e5e3a587971ed1483617c8240a41710a422051ff83fe47fa904c09d03460302903cac3066e2aa2493cf0f124e0eb2902c35b04e1480e0fb9202a03f407c2935203897247fa900c1b7017d403608281348f0b40347c58784a3ff1c0484d8784a3fb140c3594c3b836230ec09a4ce999d2149a8fdc64f0ce946fe1f98057237d47e622e8ac8954f253c293437986f20dfc1b88aa686f32a741bc8ab6a3ef027c05e519d945626e41c08a1a8ea7006c13742a78c1e0a9a1dbc3b70ea545d625b9174a30b15948c245678ace45b27eec5631fb9445e19e91029e832d847a04f31874e3cc287bc10f21ed211e0f98846995f15a465750eb806a087238bc3a30e2d4296171919c839b0e840e6508f8196429283ec17b20f91d1e0188746a0bf093c8754f2786f6445a453c1f120bd228e0f9908e8f0b1c043c2485d81a63f3a42ac5191e4d214e42a885311460dcc42e485386ea0e044294855913e229c1bd8854a3eb084c10891f3872647c61cc818106d947be0219038a3db15c41e24e4b8406392a8f5c0d70899438e32d90e2a3d3162c2c686eaa38316448e0514d8af245328f2c5791ea5478627f91e0a1cf193c17744438a4a439c22151e188ee477e0c184daa3931b8436d862314610f9e02f83e6a337164c1f4518380b607aa8b0c203019e07aa896cd631a923f146c94c7197a209241228c70a1ef077c0ee9093a13e0aea80bc51d01a607aa7dbc1f702b9211e2738522908b2114423855e987312cc61c4f618a1e144c5c84f3d85320b42688c5ed0abd20d6380883499a7032422f85dd0885333605484d10825331e04f8270998b1b4c36d86b2998307cc0ca4c8383e2424a61cc6f92215308e3eb87831f11303e698843519f52f567d78ce096e300e45ea48258c2e19223d9c1b11621170e3d98808800300041e2453d84fa0daa262c4c5226e09542b4851b0a3214f466383c11f6e123c2468bff08da1f14164916c8a7b16740178bd3098a44dc018856908ea0ee4412846d0c122dc460585c30fb21cec6578f11059e14f45ff854f1ec1170e2de8c390b8633025b8c51b0a3a4044412846d0c120ee42ce802f17a615a423a8c23181e1f643f08b70981f16f42df8c39181d20961dc8825092e1f12412c4c5226e09542b484750a36147441287891e5e2dc48088cd31fba33125b8c4c5226e09542b4847518463f7460947c58a3614745b844c58f8a3314262901717a513163e284c50a9a30e4660841b19a51f1628e851b2022304c8f28c09085a308a385c1b1103d170e2e187c5185914f616482cd17fe3cf41798f22898b14f45ff84c51e7a344438582cd08da125c24a8c95199a10dc669470b8a7a2ffc2628f3d04a615a48ec8cc70772344423a8c83185a1c2c64a901717a630ac66085c3092e11b430487d90e76086a80bc59d005d1c2e688870b17a610ec669470b9a22146428e8faf0e15320e29e8bff1a22302c02a820f0b3a00bc5e9803d020e027c01583bb192a477c385ccc1082e331229ecd11181601540f286e3052e14f418582408a7b3444605859d005e320c5e944758b3a15fc2c1858108ea14f489b8d1118161c2c5ff90f705923cf423687e7092e0fda385c57f0b06160429e9137098a3cf480b870a898b3444262453d84aa160c2c0853d17fe11d4164870b8e1611b287bc2c108e92f2617982b9003a46aa29ec5810b0614cc01890f708da14f43a1821c8a7b14f43c68825092e2f2287bc59d0b06160423a857f059e3d825ffc51b0a3a2ffa80bc2cd08eb16042c18475104d)) (q (ReplayFast.packedGroup 6 0x381e6cd904a9b4b286c8ff8a249b371fec9674aa395462aca6abcd570492366a6acc2471b49352e0278fd89a8335041248d4a8c87420469d439b8736190c70386451ab1381e36d86e10dd21b9c7e583fc9ae70cd41918a908c8719143218d598da61b6c24986b28c87190c79383fd07351f7e70387df04a609146ac47df8fbe35ca703c25104aa091c7034f6d8b2a08fa61bc595050a08fa3efc2491a9d190e1cd83c70a8a190c14785f51f4e03d47af81630fbe15841cd80df0dc20fe494e92b905be48b43408819186e35b46b784171ad530de15f8b4d1c0638242168dfe969b091c5a64b3b8c1618da51cc6090c6d22ae4558d7f04923542455c24704aa384a454c2471675219e2b48c3690cb293c22b8a468c7b35c41238e0487371ba436d86e70dc20e6c7e5828b252a18f41c789f924e22194321919a90cb4a541cd85e90db61b8437486e71f960a2c2f3863d071e4a7411f80af06de0e2c36986b309c228e482e90b88c7b17a436d86d30d6a058c31e886510ce42e445592431152115445748678dd21b6c37386e100423db2432c86510ce490a94ad035073528e65288a3f13824ac451c52438db61b4c35a8163233718f451849978db6265a4c3cd8d048e387a1cdc28f050a17d43e680af0db61b4c2eb86e10c8a490c35a86b3252a4a741b784e109fa466c4c3911721c24b5c1cd4a4994a229342598a48a5af16e450e8f132171261e27092430dc2261c55452d39aa64b4a96aca251fe2286a6a9c2511aa54b4e70182471add0e6e1cd8b2ea56b17b47cb92b4a173387485c4d53848a354a4a9ca51149a12e44a94f5f850a0a3a70ec255048e38824c2c31f13092d360248b22967701242b78b2380623d7c10f4b1b827e05ca3e0c04b009238721cdc39b16ce2c6c5a68b5b0f822c8a2bec6430af92a7e54f8aa89293252459d47f98dfa1fe2961c75504f12a7e4ec8373153d4ac637d817721694a5636d86d307164a52587c325161d39f66dc841d1cf9481e0fb833725792cee9588b3a8ce71bec33983b099071b4c8244b218c9a4882551caa313c527e600b80250181265e3699294930f25244c387810fa61cc44fc87011fe240fc96184b9132d27e64fc8c831641261e4a489870df60eba4a3d20712cd22960fb81f1128d210642088a4a5a305e42738cc0a57b1bfc1d84841a57a0cdc42052cf8dfe17f2921c38f0db61b4c92152cd8612054284dd09b1f114b2e0ff87010a4e3e2c82152c7a58e27822fdc6ff0bf54b2637f85fb0ff6412a551c37315454b1e1b98aa09fbf07440f080f8930f25249638311130e3f7c552904320962e72963c3b10dfe2b82962cabf0972259a594c3bd07760fe24a4d2b103ee07c44a449ef96520dd41c089ee96532ca41b98a10a56f061c95b52c38a4a118491c48a5914a2132960c2090da63d2a553c6f909662a9c61c491f91d6247a918c4fd0d6519ce40986729223247c1c189109f03013c11949198dde12e47c048eb91d623b41bd891882bb0cc425c815c8ed31bec91847578eae1da2475c375070223aa885c8132215449674286671d1133a67408efd0cd23be248bc1ff0a4d245631284e12249038e071852491b31be432684b319d1235646a8915123a0cc446c491586520cac47148d59516244419b88d4922742cc72b40858076021246bc91311ae0cdc192891492272474471831d122d23a6489837f070223a2489c8f106fa244a95fc731033149d60f892748e331c64039527586fa4882837c6e124ea344249dc153127526761ed806291631b6c369906e915722c422a88aa932f265c4ce52bd90820c7c41e52bb85321dc2918c6ef168d2296452831d1139487e37486e70dc20c3c0f5921f0dd21b9c08592309caf1bec1d64b1f93e62c7c1bd8b469c8f0b1472b49b79c8e0b2475949b1936e4aec4d889b2a57712e425b8b8e936312cc4d852b98b260fb295bc47f09bd4ad6069844c96871be437d8b42a4431bec91052b3819e018a7b2c0311ec9488e37d9222963719343278b1aa56307fc0f981f912892666067814b00c525e64cc8978a4c349a49304b3b932207b44f948ad916622c425988ac96732cec230845716714abe3208cc4a55b171420847c18df61f02955c09d013607aa47bc46308aa23da954c04301713dd637486e7243649647ba52a7821e0d5c15a52a5822e00aa951c4b324894a860ce80c09fbf0aa47ef81d906154a7e1e083bb09314a76008801b01814a6e0a78621061d4a6637784b909de148a94bc505206d141e2839036a437171c13647b78f6e1e0244cc13924352106420832511314a5632286b4a52717bc2f986e107821884574820f061d4a461569278a51f220443f855ea51b3f4c50c528b844a4442944c3711431423e84787a30f014a1e2c585b4a50b07f422e85268f83145483e867f0f814a0e1948a8aa50313f47ca52438c8a490a541c455150549fe22a908ea4fb49f44e8837314f949f61be837113a949e61858309029608fa0aec6f309e60572159c6db0dc20acc93c830e88f311e4256527b83b23d3280ed01d0a4549e60ec836ca4ef010409a47cd8c8a47f20cac20f04260c220aec1ed0a461f3c3e687270e5a06540ae47df8db61b4c1c786b48f831f043ef4f278b1616ca3b8cf2706f605dc3b8527587ae497a688c5f11a2149ce4f1838115c549c600c80270181) (ReplayFast.packedGroup 6 0x144c8ac5303821200aa69ec791226534ce3838f9a997b34cc9818493197934ce69984311a794c0e2168d3c854b183c152530180ea3f6a97fc69b0ad6175258fc0cb163d4bf690d91651e7546c605591b0a5db018497652fb841214aa97cc38f0d754bde00b802501794bb62cd83e89f873f0c11052cd8cae12ba956c54d0a8a16da30ec4f509d2281230cc61d0c321baa949c59104814a4630986110dd5442e0fd86fb22160ec2942c68706d9497e34785cd06d540ae08e812f201d26be45f88bd00d643cc4d74c6f819640aa636cc6f18da07aa79bc13b066e1c040ff83b10efa1c9c7db48078efa1e043da87d3245a4a1463b8f37100d40be199902e8bfb177422f85fc81d307ec074523b8c9a12dc33a45038a0614a291bc3d71f2248d60f08450a23307ec03580e9a23203a2817c06b133e40bc7c4522d827612dc91b4f1787ae0fea4a8c6fd12a138661eb90f88bff1b1c2ff495183fa119c29344a5866e3e22086c5e90e061814069885d094a015c08683bd0bd23cec28e87030b1e254401e80891eb205f42ac8f1692a31b7c4a886b3036a1ad24a8c5770b6d129608680d30bd23cec42e851d040603e4252851d0bd248d4381922c894b1b942cb89511e2e3e5c0f584a510a92546381854505fb16dc302410d81a621741de85e91e761474381850704060f5c1ec86050b5e0fcc1f7828b0b7603e405a80b7245a48d408685550ab219747948950821b3c5c7cb81eb10aa186408688610cba0bf40a18d5b25a64b9431e842d1c3148d638186830dd61a147cb522d8dbe06cc0d886b89d2739041648e92894b129402f83eaa44b2aa419a8ac2a3db165c375519f824204541d3900f03d605fc8425195841e0a22855caeb05114246848830ea14707ec1d74b1f8bc6428c58f827aa0b744640734ff9810e014402b845080b70fac02d8f3a94fb29f48ca8a8c9f4b015c0434f7b8b921032767c4af12753a2e28486ba9c531b6c36786049bbf16b42d780c29b5f053c8718f550b763dea657c6450d752d0e0a18346963f1e8c3ac400f801e08624dec375137928de4df8a4506f628da4f7c9ef163d1da637c876888f3194c23c4b138dee2d0a586c32524752b4e329925e8a5b0824296496b806647b24acc031195d208e2b790ea8a031a1428046778ca619da3e6c65b245916ee2cd9224871b0e342dd410d877a043239ac5150e690e6e377905a82c70e9c8554021825638a40b180210dc24854971839b007e022402a80571e9e498440c914b0f9a128a1cdc02102c648541cd87f9255a1f523fcc5f50bd20a3a373c7f924690c8e4ac82ad855a0c8c19a8b0c8b173a3c1248e04855b2c4c18d8b3082c700840b183f5077638a403b80810dc2162c40c8195186e0c2415686e70c8e28c2373c28f0c8e4bb22c5c163004238a4369904901020fc436d86d30dc21b9c2f4858a902f10d420d8dae8dcf0fc436d86d30dc20a3c2fa858b8c8a1acc24284fd09523b3c745857d95a6205c4b541638dc238a401080811bbe20640ca882300ee1ba4373857d0b163fe40108e290102377c40c8077104615f41f990e3073601f437081950556033437486e702c61f5405480f71fee4b340f54e19848a38622bec6e10afa3e949168f5d1eaa053c7b682ad25253fe67938ff90bd64a427d2c6e1032a0fdc2be8593233e17d49488d109bbf38a41cd92f08fab3e946ef842d0fa94bd674282491c054bc697892f3a5e610b421a8daca5e736c421d8e6aa5e33a1c739842f1b714bbe37c8522a5db1b8440c8823032a0c241568ae8a59b1ba437386e105b2041496652eb887210ac6d852e9802a007404447cd8f9a25e2973c55f25cb20e444684b51109371e2308457116d1f563ea84351b8d3b3e2e2840c9bbf377c20e842f1d9d377e6e884171bbd293e527846114994a6e94d8f54a5c7005c00f8088a5c3387c1248ef8a5bf05a40f552dd94c2295425b8956a5b73ae41248e0ea5b338341248eaea5af058481783a8a4cb01547b6522b8db61b8425891d383b2136a4cbc0a909aa063a0ddc1bb144d251e70582491d41179670b82491dad0e6e07980218736265c7ef8e291fb6431c37086010bd6179c2f282bf01be474c010830d10321f7c4a98e051d2222a46b840218dc2083c91585950042438c93289790abe251c25151d3a3a6265c300849307f94b3e512894d24db12e45144e298db61b4c171926c9aaf082c7dd4a579aae09541238e288b2b165411e4a339c1e091c6bd4959947e294418f8a3292ab295c4ac84b312a9295e25c8a569b37366c95e51d38db61b4c8e94f139e262b02963caa9106a2afa958ca3f106a2932825c4351a853d7e50d8a29063e285a6aeca1b129a0cdc5144997a562265c1cd80df0dc23f7c7af828f258e0c3413a85f501a203e4105820720960afc96792d325ae350c7e28d5ca5af22a421a8d9ea59f289c5128a17145225340dd921ca58f0a0414752b1932e3d7c14785f501a24ac46add2c704a209146ad52c79aea091c70452b1873603e410592b1144e06ec74352b18dc20e6c82552959b2e09246aa52719c46091c6c95243943620d451241bb8376287a8cdc435083637624cbc39b1ebe1b848cd89969b3b490c71582471b39490e12a82491ab5466e7ef82d3051e0c3c0688fd9068942069638ab0a0973f7c147830d01a220647ecc20701f1)))) (q (q (q (ReplayFast.packedGroup 6 0x65c25d84690ca600f42b883f3196210b469b46538a2a143c45c88b70a262db41f8803f0ae311dc569910709561b6432b81d91e56157c20584de805b14542878b4b032e00b423b87ea894f34442258451080a0784966855e805b144c2878b51032e120c01686e10db6111489184ac805b120c1f083bd032e11a432981e11e7600b4267868d002e0f2c24c402d832e194c0f08f3b080e052424183e3077a12ec2348cbd094e343c98587af0f163df425d8cbd0a1e32c44578571078a00b401544a78906194c253850d03c61bac0cb81e11e76101c0a483e307c20ef42348cbd0a1e1cb401585b10e062d8c5b2862d02662bea396c50f115d194e24183e1077a065c234850f095a1b6432985a71e76187620288af0abd169e0ed844709bd120e25584a903c21b8422841978a1e14440cb88c70a2a2dd42898b871192120c23485a7099a41bc91a84aa8b4f065c288850f16b1065e281819705fb144c2888b8d0b4e2cfc828861d0e59065e28184830d8a145428881c10d82065c2568fd103a214ac7a584e10e0e141417e8b3713fe26945bc8b7b16ee0cdc1c085d3122742241d642fd832e120c25681d11e961c1c25484bb08d214441eb83e1180e16c469b82fd1ea6452c6ab42fd897610b4658419789061b447a581d10956082429484e12046412432b86e10a0611a4288819707ae0bf460341978a2a14440e381c10d822cdc4ff892b134a2de45bd83370702065c85983ac890714442898ae70906244c2818b8c92272b9c289851109062cfc25d8cbd0d9607042d3870717124144502838112261a6496449138a26120c2888ae70b4e2cfc396c5130a22414450283810e0e2e2436281c10ba642322d3c5130a222cfc2949049204613844988a050702169c396877b114d169e0e3819689072d242348ae70906244c1eb85150a22169c5bd85038e0a140a58ad2c90f021a6486d45a78a2a2d242348ae70906244c1eb851120a227fc59b83810b4e082c49581c70d8202c427a90b48b4f14541eb851120a227fc59b86c5038214ac298909509c22ddc5bd85d30b4d244e489852b0a6212142d983f69227414428a8511038e07040e881d30416082425786d10dc214a4281845109c22dec59b8b79134a27fc4958381066e244c0cb4483969e3d2c36985310a2a144484a84831fea0f7480581e1029e114458a8b3716f626945bb831d068a174c63944838a9e153428a85110a262dac24183d90046104c2254b4f8a2a144428981d103a63fd45b583d90be211425a4cae7184212ec23485150a22144c65286d30e0e1c145a78b4916b62d7c22885d307c216c469b4ca595ce14a482490230a061384640c511038e1b045968b5f13ee248c1c080b12169301e6038b5a9843074c7a58707163b14542888b1d1692034c603c46512452c762888b5a95cf14442878b590a1e1444463851516ea144c5c383c108d2133487190f9163a2b9c23d906f089611440f080a501b64b3401582430792296c1128c07085a308262ac1e1096130be225844d0db643525fcc4d709b21b6c86c4bf5831a41d25f8c4df03b611325f6cce7082e32c2346c6890d1a157a5f3c5e91e752f2e2b9869d059e28e25c2d30f19592d9e4998465171d280e06984508fdf012c985915f07a11fae289850f16a11efe370844509611e9e2178bf88f271634329855e8ac309f42dd44bb997a158421687bf0976124c21887a68977144c2878ca9194a199c3c984ba8f7f15842168431091a122465647b981b600aa3d3cd1b1a164c5c3c9d3072615169e1c0908c8ac3348c65e85130a1e199c25d85610f721ea4985848d1a25158665b8cbd0aca158401c90128ac310ac68984891a5d133628a85110a26143c5c383d716e911a62668cbd17ea15845f387bf092617e420d8431008614542878ce30142169c3a187a70f2611a22d3cfc7191a06c48f74561899a15e465e8bf517da15843338be70f7e02bc28a81c70d82169c38390c70c0a14a481186db0bd2138490086b5170a280c59e869b2169169e65e84cd17ea2fb4333850f1ec22d8c65e84cd17ea2fb42b086670f7e2f9c2bc85450a2a143c2d383f116fe17a47e7860503c2449a2d3c3fb07ae3e9c20d8bba8ac32fd465e8667099a1efc2fc85790ac22d9c28a851317063c5c5ca4561997a15842668bf517ce1efc33385f90862106c5e58ce301e64804640869b059e3dc404f8c2f0b8217543f787eb0fe23cbc318853b0b4d2fb65f387bf00862f1407984310836346c66f80a1036602ea5e5c0a11ee11f9602b83f101111efe5f385470ac2348c0218667262e1ee43df87bd0f221d143f2915919a22f2c01882551e2246042d58c5518e6160c79182f318412f2e5e580f31a552f9e8ae8bf917da1ea49858be7090a10c45f84bed8a26143c3dc91b917d9457621a8433092634ba695c3f11f492fd626685791a6e34ac21a8bf49a5713342bc8d3722ba10c40d98d2aa2bb133402185791a6e0304050841b19cd13362669315196e10d420d8bdd22ba326298cc3d710b946061299180a62f144c28791b8a62b13346569313886232da988c0a101794c3e2168d2ea61b06cc40f44cd997a10b42b08039202610ac21784170999404e1e29013261513362a28d2f17f233ac2668d12a6171824288851308dd4c26050802aa60f1ea43dc53058136028479d51598a2a) (ReplayFast.packedGroup 6 0x22f445f82fd08920abc36986cf005a124424384b1080a157c5a88483055e1b4c289850f07b211441fb80d30b5a2d9a25dc02d0af6125431144a78a1e120c4f78513140e1b2c5c943e1866e0e041f091db1cad120e17e82af0d9e00b427c852b039e1a2426d42fd855e144424184a709761c1417e86d109aa11fc4cd8337165912ee2878511055e2d64288850f0a2611fc5c344a7855e1444289850f094e2e1c23f8b58894f129c157870505f9129e15787070a22129c23f8b5a894f0abc3828483005a1894362851103821b0423f8b2d16be129c2bd857707c232dc69b85a50ace0dfc25d85a687c300b431286c903821b042fc83e0894f00b422482af0e0a120c32482bf0a2211fc5af8707163a301c2e984a7041616c42958d37092216942b38cb689ab4bec2448fd08907120c28885131715120e157851108fe2d72224c2af08921c1426a848305f9169e35290871cad120e157844909aa00b430a86d30da212b47aa8fd103a207842958f3b0aaa00b431f849106860c5c7cb92f318e5112626a802d0c2a0abc36986d10a22144c2878b870892120a26ac02d0c2a0abc36784d3223e136c8ef81cf03b214ac016863b0c7e144c28784791726281c58284f507060e5464644d3892a00b2258c44b0b4e3cea241cc5508a10abe016849509a612c4288850f055e1124269802d0d12120a224c3d716b10abe26982af08ee2fe2157c4d3096213540ed844921be0aba26ac40509a600b425387b90db21b6c309845107ae1efc00b854b079613523dfc3bf005a157c2bd84d48f73134c3dc83d708a211dc91547b98a1a00b426987b9094e10141df87bf0abe15ec31147bf802e152c1e586228f73185426d81d903ba1efc94847718a1e144c2f8846516a224cc1ec8a028d97452427a8c8c8d7f447c344c48b0c45134e258850f0a262b3a258c529096213e428182fc896312c406f852909c23d2c81181d103a6413427c8503190112c6294802d0a22121c27c848320920f5c4914447831a1a441b443e18762204c33742af83ce078428686eb09620ef41f0844707ae143c45782af0d1912c625884d30895188e25d8b8489ab143425d84d50dd6133c5c244d5974210b45d144bb88564c4a253c5f107c211421d6c42d0bf232c2157c02d0af6065e2538ceb082e32da016c197005a0eb4157448187ae3f3a1d6c3ad005a065c3688480894f106c2168c98890313e487781d10a5511fe36986d1246d11a62a7855307c2129a1d6c02d032e144c1d684690e0e2e54232893708fb082c27c852a88d300b41578196875b00b40cb84bb197a1b2c28a81c703821b042898469166a13e428192fb0a5241645b989a30e0e27f419b8b6f07022c541d6446988fa00b40cb846909f2140c94f852920b214ac26e8707039e074c10584051f2a1144289847f08ca2d4c460906888ff144c49c893511de174c27a8d2e88fb00b40cb86d3055f13e4294402d8f720abc016819708d232f4289850f08fa11fc1de83d707b60f6445e868d0932169c27084fd09fe2e4c5038481080e2e443168b0502664412240c5130a1e22f40e08bf51e762c9c3708d110d7e1dc223fc47d055e065c23f840723d511fe0cb8469005a0abc3dc83f90a1e144c24188bf117a1204344803d08fe11447e786e1171e188c232810721a224ca23fc03d0a26143c45e88bf08fd120601e8d1108961144203847f81a6036c879808288fb1ee4157802d032e11a428685130a1e0f0424083f908ee22f423f847d1a22112c228840709aa074c0f390cc89030f043dc82af005a065c25d84690a26143c1eb83db07b222f423e8d110abe101479d80d301ae12045f683f314aa26bc5dd841717691ee6157802d032e11a4289850f07761fac3dc83d707b622f423f847d079200ac688840701ae3cea3dcc3bb0a26143c23b88bd08fe11f41e484851a2230bc22884070f711fae157802d032e12ec2348cbd0a2a144c3f588c707de24ac5e28d090fde3322495ccbd12561eac98584931a1610c4689492b8a26143c157802d08d212ec0cb8cbd0fd6231c1f784830f7612f449585f10b1a16b42288b8f03c2034c2328ece9257144c28788bd07de0eec3468bf10792144c28788bd07761014203855f125642f42d9492b8a26143c45e83bb0056061c2498f94918f0eec289850f07f60f5c1ed83d9117a1a34249804517f2136c20386528fd7145428983f107ea43e46678d0f26161eac3a783cf1ed215fc8338c1c8903144c287883112660f5c24084a6855f00b40cb84690a2a144c2878b6d116e22e415787eb08ee0f242b883dd0d1a124c26b47eb855e145428788b9116e144c5b6802d032e11a423b83c90ae20f7c1ee868d0926136c0548653830e00aa157c6530a26143c28a8b6d005a065c2348cbd07fa0fe42c783df055d1cb62328b7c855f143c28a88b711721a342898b6d0382434c23b849923c22c5c27084fd14022e041578bf509be4adc592818b00561dc4268c13305322c0a157c5150a1e13f45c088b711721a342898b6d23c2280427090d3162e07047a184d1055e10442aa872d002a04cc58182b906da4aec592472d8a2a143c45c88b70056047c581862d16fd0abe2878515116e22e4346851316da478450084770382004c011840b0abe1e4c33b8623026a0a5c15787711649194e28a850f117222dc2898b6d005a)) (q (ReplayFast.packedGroup 6 0x3c64480b317d606c432940b3874e1a946198091006a348435081e70e861c8405980df074611a40078c890b7e15bc39f87ed052617dc33f85d483cf34842348bd103c6079c0ea81dd074a208c122834118d91a9669083a3074e45942148cdc8d43003c64484690746463a2dfc3a3074e17042df8c3322ca3372329c4690746003c1c88c88801f194c0078493074611a41d290e5189e1a8469382c706de1b7c36b81d503ba346435b869d15da2bd41a58373186627b489f81b88d43194c24b800e88d32f440f181e703aa077415f8469189e454468386a51a321a8464482d505ba31b46938245179615cc35fc8050e8a086a352c6530926003a234c3a3074e11a46199165227e348466e842917d511a63508c8917a20e8c1d283a7069629bc2348a8e8d43078c0f381d503ba0b7c63683a502562062329c6531a411a2689d82c51e6a1cec812467f8d2a0e4a329c42d19e5132e2a785470b6d110614c8e3e837f146c853417b880219fc0bd907d09961f0c0df87a1088118fe141823e8c470284641844e81d700f498140e581ca06fc07545ff8dee1df43bf880d0fea17fc33a461d8c3a26cc22b89a68c3b11548ee461583b20da22f9c6f502f213b485a44cb8a4a3dfc265424b8496093c33a45a7847a08ec2a687528acf0cd47c444d189a237dc6e9842d1bd5137e16a834682bf057c26ec1f72191135621984311ba10a9608082a489a715a410d44d189a210bc21d8f0889a33b9421a8eda897712ec217843b1e0912ee77184351dad12c6370926506190f7621683dc894f3ec421a842d1b95120e241919b1dce10a46f144839df637bc20e8eee88f315342a285b2889315442a485b287cb154c2a585b2853f08448ca42739eaa3c92136d0e30b761f32115c3a70e0e17ac37542298af2163c1f785b6801f09b401a9167045611245e883a3074a43946208273001e29ec16482c11976429462f400f853e0a64112822910e6003a139c3a5074e29ac14c8a6c84db08ac22483a317b609cc89f8c4118520d2c89e8c7a845709b41d283e5045631042248bd1069631ec16f8c5f048a285a1f2c22b18822f441758c5f07ca0b7c63d43e588920d2c136cc2907ca32d2115c2bf08922f441d183a5074e453c1398ca3006a0ee416a82d922ee0b7462f8c7b0c0e155465d824504da15cc10c8c290e761d043f88479090608ac538448386ea0c7c3184479857e0e94548837306ea274c318812322f62582224c44917a20e8c1d38a6f08d3089450c4449874a0e8c54743e587462bac89f8c9708522f6a1f0c3a3074a0b5415a43dd878620a4217842b1be5070625c877d101a1ed4393833703fe070437c922d027648ec61c902f133e1594025880686c3050c1d2865b0f9a1bac187833d06c243da1ecc461158d0eb61d68cfb1856339420d8d30875b303c5f94321893a44ca17ec573173628e2118c09105fa14d4299823104bd0bf610e81c70e7614e479a825e855f15a412a8747213a46a20e3d18b043907064a88f8b2579065e1d385f30dd5061e2c783e4805b061c01681970382134c29581cf0916071a0e0c02d032e12440e0419785fa0abc0cb8faf0641070628a82af0a22061c59b802d0c4a1b140e086c125f6416429489a513fe1c1c3828b7916ee0f845bd42fd830e13e431141c789b61b3c2944187855e00b428a85130a1e2db425d8449140211a417e83df07ba061c2ce85150a22143c5ba88b9116e1a342898b6d0c4a071c0e086c108ee3d5458b83ad134e0f6431f863b08f22c0c5c08b7f03b20e0c8868f951022138486d43ad88ee22e445b83ad031643ca1ecc50f0a2a22dc45c851316da14445ba84771eaa2c5c2ce86250d8a1b045bf910d1012202c3b18801161a0a5c1ec818d0396134459243d9917222dc34684df09b63fbc27084fd06da2e04592837b0d490eb624a84da86430f643d38cb6830f12ec15785150a22143c5ba88b9116e144c5b6846905fa0f7434683df005a11dc19083fd030e269c7e880810da21b8449686050e590c8624883c909b6072e0c58652830f144c2878515055e2db417e851116ea11a41ef88b9116e0ff40e5818b030e00f401541cb8a26143c28a82af16da0bf42888b75039643bc37086d108f211dc7aa8b17064212ec45c88b708d20f743468449140200b426d84df09fa3fbc5c086490c0a120c1708b7d21160eb425341cb8a1e1454157851316da0bf42888b7508ee3d5458b8321097622e445b846907ba1a341ef802d0c4a1b140e081cb0d8207640a484db09be138424884fd07fa2e04032848707b21a84876881c894f2c941bd8c90890f00ec984448398c210b463944698a2a143c1578b4b0a1e0abc28a84bb117222dc2898b6d0a222dd423483c90ae111a628782af0a2a12ec45c88b70a262db42888b7507f211a403f857088d30abc28a850f07ee0fe4032851316da438c58b859d005a18940e081cb0d82269c1908b7f221a2044394815a86430c8452943d9886a0f62224c2af0a2a14442878b7509fe00b424b862287b310b45ee42fd855e14542878b4a855f12ec15786d107b249a417e846908fe120c22486d30d9e143c23b861d09610f66289850f090612ec45e88bf05fa112415783d909ba10142af8771171e1c0c15783d905fa1b3c01684870d12477a243c02d07b20bf435f84a687b312ec28984830a1e) (ReplayFast.packedGroup 6 0x267c34e901c909b083c10882471bf120c618d8983113520be2ae82130a96156410785530baa20bc19e92e4905f084c10785d50aba152c2ac855313064b92292c64525f105ee4308859111620c4417820f042221bc0bd85eb051203140fe88790e02213441a85251aa61f44032903c909b21342788850909b083c10885eb0512031438088570aba152c2ac8553024a20e2418c86f02f60a2c416482f90de05ec1458859114220c4145884d08aa20ba450c85908c6222a43ed2850721217e3818604853f04ac1a0417b90b221bc42f817b11160dbc2ac884d004a10441078553052a034414f85d7114203cc4fc90b9115a06dc7d08cc510f922864478879207e07fc7038425087a375a42fc85910de213442f88bb08aa233242fc85910de21346e3417b803221bc42f8559109a009420888590aba152c1078553002e0a54068829f0dc2175c45090b901e61f541e583f11106223c43c888b10ee020497086ff25ce05ec883888891431564437884d004a104414a80d1053e1b6c36985531f421ad4450887d115b083c93848a181e645343ea40e9819203a23fdce0904923a622fdc5fb0ff6474244ed2e725b5225e428837310ed22360fd92bc910f084c107821103b2076c848485f842608441b2836703b61b6c14f485990de083c108885910bd22064658d4090d7367c1238d4290bf217c42692f720a2140c447886b110237a441680b110a1220622b8465105d21f6447886b8ba6225242fc0d119060a7a42cc5eb0512074c298485786664462426c0dd0bea0a7a423c46109e240fa2adc18d0ab5210e10590528bdf17bc14448418df603a2090c019040e0484842911d016a03e241fc1f309e64bba41ec6f923f520ee47e88f9096623ea151c2330a760a8a419c36906ca172c68a45c3a476170c9164317896a0c5a3cfc27d051d1d960d980a1103d16ae2c18569049216aa395c6f5239a0eaa30ac70101d1156e10982110d220db22abc47f1f35154637f8f848a93119422b88da877b1c041de44998f4649fa0c9c7130e56064a224c6f30a45107e327831f0ce10f060fb92bc877f11543cf43bd9846245a1ddc6f9108d0e360fc901e862f04ec7db42ef865a0ce4545429983f24a62014c3352489009e2d2923a8033006401383bb077e22047b88614803300a41dd8019077a0efc1e0892b083e420c93484ab12461b4436c81d10a5e135c24c8299026a0afc32282e310b221043218e6e853324ac09888c9083e248c1de83c1210624ac2ad802907760ae424c838d0c4a0c5c1de83c1083e12ac93481370c96420c224889d1516228414c854905dd112622483bd0782107c2558923026e420c25c883d107620fc14c90e70a931d943b08f3d06e221f2224c3bd0782107c25581d1125649a4368852f0ab615242ab85511119107e20f812b109a107c2248843112d112642b884d083e210c456886b065e112420f884d115a221c1dd83bd134a20cc1fc885f02de22e422c89ae90af213420f8843119d2136443855b0a92155c2a8884b8966224a422c3152515210e1e0892b077604ac24c855b0a92082484a8648883f24ac4268843117e26cc495884d108621f42ab85510a92156c4228029077600641df83c110ae126409a88c30c8a0b8c1728337118a0e0472d8e5d083e398a421c84b108612dc4aa88b29087210c4aac955089126ce81888c8909b21342ad85490aae154442284b91185212e42584b7119d213625984b5109926be1de83c11cea127473f4955a4ba25524d3c3810be524ae4d381b3125525561dd83bd218e25524d3c3bb077e1f524d2c0811651266e8ad90a292ab3fb41fc4615a212185476584291b9518562108614846300d4118461588763762184c2a906120c1c36c86149273091c71348819652220249bc2cd0d9124ce0fb867292630b247de492d8b123e023cfc4e30f3d228e0fe90f50a49217e1de83bf1181216642c88a310bd24ae01383bb00320efc06087d491a312d45aa48cb84aa3562464c55b0a920eec1e0892b0931228e46884e71195216e83988a290b3216427684f31191216642d84e510b124ae098864882f7138c0bd4923877a0f04477c1450955231e39280e48a5b1c14296444987760ef422483f6918317a4225478589de1e1245ec20121fd22de19c8335132922be74482cb1d6521ce1548346903b165c32d9156902707cc2739006901312e409c8325133d05761c1815c8f7f15d43df48078cb64a6a402c2e3068d09ce35e82728fdf242c8fc8ada8fd715148b847e1881e1f523e1c5d502263d52204c0d708111efe01c91688f73485c4b847a78402467a3d0c3a701aa02a40f54795938e272c25c893e8ee3255496e4763836249da396c4351b411c8621687208e530fb42a684148e43106c76646df88b2294a365c34b232e0982204c4091e751b262ba916c8d8b034c5f346c1a0220fe235bc2511af11a9625185b31d1d1a860fe92508cff050c9134653943a241403589668bab196c92545d187ae280a139c2732021173621d84350baa39322dfd24f1209150605585cd04dd133e2678f7a876b12742c083b50cce18242df800907aa1e543c8874f0fe21f842a085d10c5d175621a843d092639422dfc6090b0215ac24e866708e61eac3d48f2f0ffa46d2234d04701c9066e276819a83cf17a41f18450816709ac06b92fc801f))) (q (q (ReplayFast.packedGroup 6 0x1c1600c911a82fb00640be45c380324472155c0190555157e00c90848abb0064879455b80323f9a2acc0191f0d154e00c8ae8871300648664315803225da177c0191461096600c8f6a81870064061422780323ca209fc019027d085600c8f2a8057006401541778032157a09ec13b0e02234200bc17b04ea0a3400b813d063621e209ec21502ee096400b80c706de05ec13a828f10f204f41138851004207c41d4877d0ef21d9c3aa911118de221444185d110fd0966063836f07120e2c2ad8851112a222443c81f1042f229c276817922b505de00b8215018e0dbc0bd827510e20c54147828d10f204f442881f107521df43bc87670eaa21146378885110621741eb887e802f0854109801f041e005c43a825910e205dc4648983106e0cb44508217105a020c2a94259841e084c43a85d5110a096417788908aa701ac6a742ef896e193409d80c706de21e438282550a0108564508215119e05ec11280c706de084c107825904ee21d447c8879105e0c1c44881371fbe019428042598aba152c2ac855310ea236c41c4227818e04f41cb4215919e05ec1128213003e083c00b887510e2175444281771306232441b889105de12dc10a8217010618f210bc13d042d08560bd822510ea232443b820f042622444c188370baa221441582270422223c1f285a50dee38c47218db70b8609640488214842f0e440634177818e0dbc0bd827506220d1c147828d10f2050c448813d0df6085c1c888510756156c0f8878111121f4c81a888b02ee139c97748cf82f609d40128017051e233c14648f9841e084c0bd822510ea175444288db106e04ec063836f04ea0c44147828d10f2224441781f70a021934127922091b7084c107833d1305233e09e80c0905f431c41748c982f609d4109820f0aa6084446448cd8042217a465c1f725ad2326183927903b21b641b648c58102452a45dcd9f049236da10bc213041e0d0410b88ba918707ec1d848bf8d0a48c245dd1f5018d079e06d81e69173050498045ed81424aa2115c517045510262f6840887c3041c1f0402d805a327a459c02d177d22b60168cfc913f00b467c489d805a31a244cc02d17c5225e0168d00912700b466b486f805a33c2434c02d1a09214e0168cc2909b00b467a484b803209d40bd900e81c707f40714319863222621cdc1f90735212695a8a028e27171c7ba4705866e488a328c32b24e9140619b922889f707b448c44e581b62672224c31d124d0bc637d9262853b0cc490e429b85be0d0210bc6d9061d04f609e8205111504f6063836f027a085c8218878842f05ec109820f0baa21d4112855d0a9615642a987790eaa31bc44185e90ba24a3a09ec217018e0dbc0bd888510ea089409e865110f2410c18d82f10ef9085e10b80c706de0a6c43c81ff20861e043e9851f112a21dc0bb84490ab61394444429b8692085c06381310725085e063836f02f609dc283810d10f2222c44181ff20861c042f180cb0f020ffc3e9822510ea05dc22a852682ef084c10785d5110a222c2ae854b0ab2154c42540c782ee031c4508217021a09da10bc177018e156401284110a0213ec0bd888311120efc818888a842b085c10a829d0536352a27dc213042205dc8028876873b034c79d40c790a20e740bb80c7206a2282063c82d09f621e4424839d02f214440f78177018e084c107871310ea1754442813b0e091c4e09c87058a5a20da27dc39d02ee13ec44440c782f6031c1d087130ef2428c37d889089f71c1427d484990920dcc43c4849842608440bb9005112e227a418c02d1891203e2708cae87ff410c7d5827a873b0e74109821102ee401444b8878873b222c42881f3042608440bb900510ee0e741078277106237ec1a8885102ee05ec107887920861e043bc87770eaa31bc44188a10d8a0ffc407888909e213f4708480f89ce203a418c17b1062084c10785d5110a21e44308245049222442598b20906321bc43a439d842608440bb900502f609d4107887911162184146828f112e1c046fc8831109a08943bc8d5f10ea1d542ea8279073a2174441473184ea478a220c371062611022f9c02d190909de0bd8275051905de13b817702f609d4428828d02f609d494b828e84ef17cc0bd82750aba152c2ac820f0aa621e444a886110ee222c37a837520861de43aa88a1051a09dc637888310ba383439883d7251d1cc600f820f0aa60fac1ce88ab1aa20fbc3988848873b006400f855307d615742a58559041e0fcc040889c84ef1d540bd8213003e083c2a98211044a21d42ea8277109a09e41248d5f110638cc8c4885c84ef084c107817b044a21d42ea88851116143c2ae854b0ab2154c13b839d0c9a224a424c20f1c2920c6109820f075e0eac82181f7062221a4418884882ef17cc0c88853112a22b40bb4731885a382a0bbc87910ee222c453817709e61e043988cc0915b22542f9817b04ea21e443b88a70f021cc4450828d206e138480448a182f609d414745f3912a084c1088365030217cc428489b8a62142a2f9c5f3070221e2395c60f0ea20a9a2f9c17b0e5617cc437c22510c11cae43788748be7083c1098dfb042237e41b2818106ce19e42ad834910f221844448851063613b40f885f30e5619ec01a82c90ae63f0c89c486f8426083c108836706ca1b6491e485982761bcc19c864d245e) (ReplayFast.packedGroup 6 0x18bc536872f08da13145008c43045a2ffa236ccbf179e08b423644c5825210641d6849302a613145db8c950f8a091c039871d0fd21ca40eb8419075a124c5db8129005e07a4518801b19421c3438a80f88e1b10641d685170a364c345ef80e1107513162b9826300720f143c48f2f0e1a1cc411684c517ee28c48e18c0a8e6344dc5dc8a310e532fdc33385aa8e1b00e41e2878f0e3a1e1c79a870d0e522e942178bc08e53011c01c822d00de13145e98bf701c2304c0178263057e146c28e901105e643947eb834906aa09d412d8c2c8e1b006c01784190e2a0eb2317c53d0c5e054c5e38419075a124c655870d104e08b6018822d221d1c3620c83ad092632ac5e380310e5e31440178263057e146428e910f0f0e1e3c79a871d22e601cc12a8c1717ee0bcc8e190e51e463f5c00d83550aaa09d461a8415102a3382317c72f18a2041c0178419075a06d415f927709262fbc655843b1a4914f629e83b714da00bc131872f057e10641d681b5007a05bc09a8037092603ec62c8c4d188618242b98b708a7b0edc01782630e5e0afc20c83ad0a36146428e81b5007a05bc09a80371366124c0118c511886267c3948c47082e312a116c70d00e500be536822d005e34a43978c590c5e098c20c83ad0a3a124c65f803914de14f45e791bf19aa443c3c3879113f21cc4612453d845a00bc3978c5904c60afc36e81df048e14f4612402f8e5e316413182bf08320eb45fb802f17fa01040d98037092605bc65f8bcf104309543df422d859e322c16788210e5e30fc3178263057e10641d6851d045a00f48df816f006e31fc0d9849317b231f401a910f0f0e1e444fc8c030e6301548e1422d859e10641d6822d092631f2116c2cf176225ac3c3875f0ae61cbc61f826311b60ba41798c0313fe0124116873122fd236e1678821176225ac3c7871d11b6054c13182bf067d236e3978c3f04c60afc36e81df00e614f4601407380620124123807290431cbc61f810704c60afc20c83ad17ee00bc23a8bd9036649dc249816f191631f45d8866712d6433c629453d85e63f5c29e90e48c5f0edc68b82cf190d0ede20c84890759098e1968a6d18f2098c1678c5c84c70cb463a832d14da31e420c83ad057e1b8c3978c3d03ca098c18690e5069206d40eb849318c6146428d8be118d630044108c270ae618bc304851d08762f5c02088db207205cc63391bf076e16246324263865a18bc4108c2708320eb45368c790e5e30f4083857304260afc0f481e503ae077c46f834918da27b463a849302e61704631805504c600e47ad83c491bf10641d681b507212086196872f187a0afc0f286e306aa4394049830d0aaa2082317c62f0a3210641d68517036a142a317c32d14da31e45fb856508ea146428d872f187a2f8463586090772147434a8c75005e2f5c6868faf0c5e319c5e687fc91bb237c46e84b311c51cbe14b891d0e5d26ce00890dc9327106424983ac923b0b2420c83ad092a0afc14b891d17fa10641d684951a7e124c21d8cbe923b10641d681b50dba077c020839112fe0db2397ca6d13650cb65368aed06de2b9c574803d057e0c44547832d064e0cbc4c9803700ca145c28c851d13ea2cf45a08b4503e64b443978b310e46475448e845d1f1d2bb616682cb1925264e092899295d32a3c1668251179d2b9e16082cd18b12a3e53682cd14df10641d684930f7e32fa536c419092a0eb2535c97918d9298616c88da94a70bac15242638b2200f411f802b04ea023c1314a318a361474503c58f07d9281601e8134936726cc64982c518b128065e782c9175116d62c885b48e570d2c39549ff9806091c5d849fd978e2e9c5e189f9893a3da24f6c5170a3615f24d9c2c9059e30fa4d7c57305922cea490c92119ed269613383908e3f07dc38f43ff8196178c1ff499f989a1274622499d807644ac043499b8036021a4c4c4970d6525de09d838c92ab012402584c48c5b298c3168a60928b18243058ca723b2310a20cc945083210c42128cd8883333b420c8d02928b146428e8faf128a2fec2198d02928b10c421e8be492870c34187833d057524b627788348bf70cd42d285fa92572f441248c8e924f26244a183751289248e009801b014e020c0b892de923300ec8654807900e245e2dd90e291fb23f44d584b3134523f625a8d2c811b06b404646378c1615ac34d85c10c6e1ff479a875d0d9523e606b80db0ab9236e0838762900715d440146918aee20920c6c18d0d22422c1b485411eee2fd2468cb43061d05e60fd8179133522563a380310e761d0c3af871b20be0ba444a471f82761c7a467c4b724ad13b62e98d9a837b13b40de48c983a63d2a450c477095522568b78072912304e409d879690c3005c430488b80be460a444c7d70f061292442c0db005513f605a80b7027d132623b90ef09fa49ea0dec179099206f435347378b761af497646bf8ae60b3412986bf23090f4e39b83d286c3077c1b0488386ba0e523d3c09d2541048627c852f03a243ba08ac11502411e5e3cb892c8b27164c8f6401980321e9a075c01901d5121e00c84868d1b00643464571803215c23c9c0190f25072e00c81ca90ff0064815487980323eb243bc019215921d600c907690e300646ef484580322c6a41cc019254920de00c8d10905f00648e4482d8032392a415c0192251)) (q (ReplayFast.packedGroup 6 0x18a258ec58501812c6e0c281eb02160db258cc02f07d92c5e15885c2962b00bc1f54b0d80ba08ea57ac6ab15e92c1657483ac960702dc4fe4b0189e632ca57dc33d20e12be617d83ac8caf1a2c0bb41bf837e195c0bb4af78d1e05da57ac6af07592bb66d986671b6d2ba632c865502ed24ee13a817b074e09941ad813f03d5237649d88dc95cf010c05e45c98b920eb2547c26702ed29be1648da894db0eb41b684c70cb929ae1ad839094a7294c5358ec50cd63ae2535c6690cda3af2529ce691cca199c73048339e861f5205cc09f106609aa04ec09d017128c6063870310e21ad2500c09d24cd27fe32d814f0b0a0aaa4fec24110ee089c0f549f9a55a09c20d7c1af034a07aa0a8c15103d527d61008f3293db041c40a45a9827e16a24d6c17102d216124cfc17102d207aa038c0490b0601c24c9c87703d525ee083802a92ab03d407681ea928b014492449238ad215bc6fa492181861aca20ac68d082924767908a7b14fe0c7c54549198396136a471d0e10f89237e34684d691b72cf418e8b18917b1a7c34e8f0891170b3434c82fc91130854255483b8152029428e48279dfa0b247274813867a204a40ac4c70571204e836858d0b6d202e3009286882b172420a42e185c20d02014ca8d13a229fc54380291429200e28683988fff368c1228db08fd32bf457b845b15f51f165618abb09662afa3e1c1890f7b0614015455f808205940b585850abe02ec0ce84bc8f7702a420947a18a5614a40e891268f13146c94e47618b8603e239ac3a5028607aa1b3d1f106cd1cc644492108e5f081c06881ea8e5312cc25c89ac8abf09dc2c280410abe02ea38bc84b05111c5613e854085870b0c529405d80ba01640f5470d80a601dc028849c8dd703dc0f543d988ae0f62371c19d03d51b7650684268dab03747e746c189721be49198f5110111a0e05381ea8cdf2b042e98ac48cc7104420785c909b518d632d814f1b5e1f0c01585c3031207aa1f4c6e10b2e0e741f4462f8ade086a017c02f111518a601789188b2700bc2c94619805e248a304c02f0f4116a601788bc803300bc00c4197805e065a2c3c02f2125161601792aa8ab300bc30c453d805e4a4228ec02f1eb1146e01791608a3300bc8f44517805e3f2a286c02f0e2d131e017909e898b00bc87f44c1805e15621c4c02f0711058e0178162897f00bc85044bd805e3faa24ec02f1ecd11d6017868288e700bc7f0446d805e3d0220cc02f1f050f160178f46876f00bc7a24105805e04121dac02f1e7d0eb601786ea83d700bc0f542d1807a34d20f4c03b19b5077e017819d201901ce017888b07d100be039802f0c8503fe1128b1e80e7264c03940fd8aca0ed2039ccab13da054c07f8a6d197e2514017807309821eec3ff80fc80e729b465f80730cd605bc63140fd81fa18d207fc02f194203fc22a81df096649aa0efc02f0a3614740958b0081ff328422a851b0a3a23f2039c0ff00e629b4128802f08320eb40f481590d92077c2498cbe83bf01cc128802f0d9210641d685732242077c02584930f8907a60398251005e10641d686c9092632aa0ebc1f90c9a347a039c07303ae07a44c98caa83d333dc5e3802f078615d41fc83cd104e2d3407081e917dd079639e8f2f18ed075e5e381e517ee00bc0eb874305a232ac8f28bef204a3492168c02f1a7507a628c851d082e2f520ebccf7178e07945fb803103d2075c3c682d101f247948878caa85a3145c28e8c1883cb00bc28b851d08ea255412a89590ad22c8c39e80df1e5e16a42fb892080e701cc07fc02f1326190c5db407385a203fc03981e5005e10641d682e30926190c65f41e5805e10641d685170a362a2c4bd8153092a124c827846c80e710641d684930a36145c0f2802f05a22a2c4bd8125076e146c28b802f151625ec0928419075a12240a983c5005e15cc0ef8c09182a18240398802878b146c28e86c0876f145c3128419075a1b7436a85190d6a142a0f2c12b03c90cb61fc858f0b65079607f82d108320eb424982d50a360794371851d068a1b0418743218a8e16ca168c02f0a2e146c4bc812b04c72be457d822d89662a2a0efc031048e332a07fc1e503ae05cc20c83ad175a00bc28d851d092603fc63186c9048e1b0460040ff83d2079428b851b03ae077c53540fd8ad632e2039c695073101be800830e805f18bc4f6862f0a7a0edc26280fd08320eb42498153005e2edc6538263057e03fc3cc871d00e601ba07fc263057e27e4037cf6f181100be0a98a6d005e0dbc397832d007215d41e287870f161e443de806f1a2e0b445e7849d064212fc3b0804b097a1be440583d50b0e19ba037c57500720f143c3879104c60afc0378f6f13f901be2ba8039078a1e2c3de878f0e3a1e1c79a8129005e10641d681b502a6098c15f804b045a45cc037825517ee03fc25f8c1505e6470c8728fd70036475c1a482750e2a30c412d8be881ff098c15f86290cc603fc7b78c1481ff1e2c3de87870f521e440a9802f06de146c24e83d108e611bc25e845d01fe204c4ee40fd8a7a10641d68493098a0f340a9862f076e29b4397850d18b22e7c6268a011886267c3048031009625ac3c3878f0f161e443d4871d0f7a0f541e8847308de01bc25f84bd0b0a161c06480fd01fe07f422e86630e6a131c7ea44c58a7a10641d6849302a6) (ReplayFast.packedGroup 6 0x284c86385d1144a287c25c8c6f107a088c5d54891912228725e6ca2117571f3450b4891851641ac0328a2914361bec863808107e628944a68337097241ec70288911ced1b5e19182b317561b5c8a685790452400c42e92d3178b431c82e47859ae62ad418d8a988daf2eac19182b305161e1436b8bc5178f050c7ed4bc5855a3f5c5e146d78f0a0c8c159828b20d61b5c16c89828f0b0c8c159828b16ca2f1c5e583a5178a16443c24bc585662f1c5e24bcb9fae2f125e3cb65178303cc9784bab82560c8c5e090c7045221748a685ad0b5e0afc15988610516037c5b28bab178e09b45d2863d1d023a445c780f5086a36ca5e3cb65045245347eb92d31ab618f420d84350afa0f242b88bc71f5e21aa5e3cd6d115238025e0cbc7074a2f0419185ad05660a2c5e5820702862e3c16c830697972d945e383a517820c8c2d682b305162f143c2c785171d2f1e14583231fae2f042d686010566218402f8bc497572eac5e8405f840e1a041fc88b91fb6017c58c930510712f165b28bc3a5a6356c2168fb91ad52f0615980f301022dc65b292f086472dc41918a1c97772efc3bbce8f04aa35c2191cb71064623345dd8b6517622aa456186fb07561e043bb8aa912ce07dc81b84e1158a4a5c4ec84f9157a2eb433d842920a92eee466812316f62e525d8cb65177e2b1455f84ef17611ba603d86e896e30c8c159828b16e228a48638a25094212cc1368a2096e32dc41598bbb0fbd11ce145820b0e0e11cc5c74bbb851616ec1fd4b7185160acc191808101e6431c1368ba509422d943884b6b897228925b2cb65156a0ccc4b94b65866a0ce44b24b5194ee31bc56548098fbe31c411d8b0d00222e2a3c2c0f525e1128651292d509de13c4515838f137111263818f9a87cf21dc5b543238646431c159828b07ce11245a887df1439112606f83fb079a16ec3ef8a25143628a450b90430c9e1df439387b5101a11244a682070d023f6c510813709661282224c701097248cc224886710110f9e15f803f07ce0f2c09590c710322efc25143e785161f6c07985f701020fc45b283e71d1e36cc70285691ee6160c1248c1087cf431c2be8b7b091a12a2191c8cd218e0acc1f385e90dae0ff43c2820711721a0495c87c506451b5e0798bc087cf431c15988610dae0ff43c2820711723f6c7e6868103c63f7c41c87c506464c141f3478590322b145548ac3157e4b143c246d781de03cc15988610dae2f0c03d8b710a390c8e863885d20ba0c8c5dd4bc390324bc25e0cb6525e12efe9628ac2976f3f7c7ed4bb59e5a08825d4c251048a35523abc75718dd22c695788b097272f44239422d950e08b454248b191620bba159cb5f176a2efc16f834107221a1c1d190c70e060c4415985170a32196c5c985b70f8a15dc5db86b29727081c43080810fca1cd4389c0cd019e1572159cb5f10c22ed45df82df0682050c1c883a3040e431c3818311051618147cd8b7b0bce1c4c5c982b3171e1f945d4807311c50ace077926505652e4e103808107fa0fec5c98b8f008a18d495c4bbf976a2ee61c78bb9068d2eee55491ff157d2ee6430816f0362067c08a81671f52146a5dacbb51a392ede2708bb08347068c4aa4bb5824a2d7a07fca75144a2a5456380ff15ad2ec65548427157d2eb65628aa913b2269c55e4ba9a0ba42e46d24917922e17525d3cc1f090615041b64ba5a18e15f20ebc57d15622ab455a81d712c901c62b28070962f307c7d480f9162e2c3220ac23f003610525d1c20b01f12e866fe82491cc92e3627184f11389268e98283ec8d2713bc5c6418b831606243494729a1022a9425c84b30e52444c4d147bb83961eea20bc4171bb9232e09c88ca89fb068c27e8954973f0ae48f94b19983e3ea47dd8b1882a312f40a84b9b844a31ba5cac399072e2bee1548afa972700445c5802e97231a045244b8f847e00445c5805c971b13d44e34b8ba412307a3f2c7a7183d11ee01f87e48293052423d4b899bfe09247384b87a5d63a0c2178db487ff08941ff46e996e21cd21f3c0f501da255479983e68daf1b5c3748604970b4a74260405f80be05141f64b81948a29a419b895a96fb37142178ea296f71b448dd4b73868a0d041038b7301f12de61cb839905520db2439c30d10e60c3a5bbc42d1cb52dd6113813f068901c61278070904b0b6c4124b73822e01142e14b7180ea05f45b5c7c3072d2d9e2a18f7c96cb0c8c0408818908b01044224b63840e049458e47bd8086030210ac6030c020a2c108913f013e345489a85550cae08544aa92b30f79085610a8227169d29b64aa836d060629b25afc2df068d2d6e02b803d01112d66082802a900f196c40384191b5d03ae02b80ea96a7172c1d6481784a2364a200c8171cf903fe20080fe86c70e940a7865b03d60d8c1d64b51847a08ec2a1916285670acc90f4b4f8b1a19725a6c2350055252e493894a96971c0c35a4b4995d20c2a5a1c1d303c203640b9803d010d2d060539204856f0d5415b8555198d11ee23d84aa967f400c88a4a3b947619f45314af78dee19d2345c36d0d162bda59ecfaf0b9d20e6093883896770d547bb86630b9d1e9e02087a6966f163c966465787460eb420c86568f27173c3c94b35823e00aa594d30501812c8e36c8b22964f39ac3348eda964b02d443c4b238b9e2ba2590c03b1876))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25341888a290472286c0fb83a90ef21d54239813700be037c0e1cd7b1d72219c7074137819e070c067894d145204dc03280cf14360cdc11c86fb0962233c46587791442285c3aa84730f9904de06781370387020450e413780ca033c50d8311129a07dc1d487790eaa11cc3b6805f14520d141a382390df6140446781370386288432d85d510e60a5c16b8a1906a619e433e8b4b1455033e06787890dae0ffc5e3878487ff033c3c486d707fe017c1458d69048e37f445c90628daf1e24067805f05162d946b483ff1cce1f9411482471bfa1b5c7eb47e596ee397a1ffc3ff0f131e240409225019e1f948a68bc08fcb1e2404092250f1201ec04080f3019e017c1458e5f1b5610bc72d82b320ce150c1e5478981e6033c5b28789229a4bc23c4c0f300be033c5b28dab1cbe0a2c2178e5b08f60acc3ed86d7a1c62e9473044159d6236fc21d8e9c87ff017c067836186c2094c1288d7e86c3399412a8d6885672e8412982451c25033e188828b019e105406786d70c06180415983ff00be1e240a183a5040e431c51987c521c60d8459b901700e51e261a0812b05651b5e0678311051610541ff805f11550ace067831105160acc20ac2230b76217436b42b3819e0a7c1ff805f14650a7e8638bbe819f218414582b30c02180c2d785ad0f120a7c1118fd720c62f4417d801b003a033c28b86570d1a10541038735024a063a20ac861051621742d785ad04462f447eb82fb0a2e105402f90c710063aac75d841b1d4d12c637d83aa853f017c1ff84b10f12218486383f91466200c14f833d133204941e4855d02321f9406683c4853f431c14f88028f271b643c94803868a438c2be478985660a2c2dd85ad0b5e180c1ff805f096228cc3c4820710060cf40a18807163201045b14803853e1e26863828b0b760d141a3857d0e0b0b542ea42b387fe017c14582b2805300a454546e9808628021ffc3ff0e0a4534079805f218e05bc374471f868218d61d286348dd32efc3744705a29a03cc02f808107e60d148718ba50dd33aac6e0842f1d3d1b5e5618aa914e62ae437d8c6f1f560eaa27ec42d086a36f21ffc4fd10ba017c14590c70dae0ffc87187c50fce4b6a36bc4fd01e6017c04083f7068a0d1c17490e3057e2e9475c92db1b823dcc179873b1c921d74152848d1d6913f602b828b0b7603dc02f8861218e13f41a38341010201ec1d292db0c6a1f1227ec4fd218e0a2c2dd80ef01ee017c430892b25b62efc3e2833d1e660ffc36280a90e0a04442c5cb7b1fa113f61f882bf051616ec02f8643128d12c65e88247175d12860c2870487ff2aa45398a93157e0ffc55c42f19f5631ba159c3fb0b7622aa0d1c6810f89017e159805f0346286c50a82f114521bec19583ab0efa1de4406875508e60c64250859d23f619d450b864b20d9128615981a305e228a418c8a1b00be285419586fb07561de43aa84730942285c5bd906c8943286c19586fb07561df4406864f243228ac2968a2525aa0ef422a84f1143e04344dc4319840e431c51284b314422874040868085e3017c0d18a1514360acc4a681f706520ea43be87790eaa11cc514823906320bc45e6447385162f3c50942f18df61c7a11cc4b9042b431c51241a3842a0acc02f81a30472461c301860110c22edc27e839907224a7428686870b1a03b41038fcd0d02130453642158566017c0d18239230e1804145821505e2418c2c8801102962e3c5c5878904060e641c8850d0d0e196c1808ba5174d0bc65b287cd174a18f210acb650472017c0d18601056621841458fd717964b4c6ad8579045210d442e8bc50b5a431c31e857d02920f24569857102ee0bc4061886b042a2cf2178c86102ee170c1458fd707320e4c101868f01f208545cf42398346017c159828b01ee03cc077914d20d608e404084cb05e21cd4399898285e3247497842398346453407982b316e1068e02f82b303460bc43ef8c71040e21841458809171e050c2a1854d0a9e179c32c8239022a2d24401809285e3068c15982f101de081c430828b02861ba4258885e85e3068c040805f01e60acc145891d0fb622ec97a82f10e0610bc5c488c50af63e6c30291fd20b90bc614587db123a31c403d8075010203bc103886107ce3ccc86387c50b15068e178805f05660a2c63887df03461c0c30285e71eda2e3c10189b283470a2c159805f05e212843ef8c7107320e4c10181811c522e3c239854d0dae34540d182ff06d91b5e14587df16f6080c5b288611fbe0c2c58b92f107922eea250c7df047608f4404801b003a15342a781cf040609bc15c832390fa0e62178c0f316ca0acc14583230e06181493282f086470acc02f80ef01e603dc5b2828b07320e4c2628323029e2e94388432396ca1f6c178c8bb25ea10d43fd41758492382202fc2b30646167430086d71756253402f914d040e28a415990c70d02289425084b31441017e36b82b3064616743008bab129a081c5148a1b0df62184448805f17220bc418f8a17024626e4093811703e2170c1d780f90e6a1e040578175216d0bc637d83ab0efa203433a82f10c96440c50b4b91840e431c5c8405f85660c8c36b88910b3a18045d5894d10c216b402f4bab9452286c37d833707561df43bc880d0eaa2eac50e4bcf844616ec637885d143d2eae5148a1b066e1bec91d8a210516) (ReplayFast.packedGroup 6 0xff41fd85bb21721f7c290833d14ae2dcc02191ef0182226c362809f0d3a422c14fc373232104de092806681ff043402f836f051603fc0eb8327063629ea07fc36f150e0dc4550818d20ba03fa067cabf14e62a4c55c8f89044a0bc2065ca8d00e30e044e84069958a0dfc5404067a18e01a4301805f06de21840658ab100ce2adc554896503f216744388b65156a1ae45a584b90df22452033c0cb1552032c558850f051629c403486030c0221842d785ad00ce01c498c834515560e9432d86570a2e2a7434683bf155d032e03486030b3a017c1b780cb026e2d9418b8949053e0dd42708427019e4204312839b8d0e2d2a1bac36f0d721aec34386250ce62a9218bc137021a01a402f836f0196167414f896703ee057456e86730c4a3a2a09bcb6501962afc065829f084e13bc56240cb80d2180c2ce805f06de21845b280cb10e21ae45a584e10c4a033c3ab8645068d033e213896f12662b72065c31716ca033c09b80cb08e607dc1d887810fa60e6c908892d15c9032e03485ad0b5e180c300805f10c2032c56f834506ea196c32b8aa0873711cc0fb83b10f021f4c12584b909624bba125c455159504de5b2831704962e941de84b1084d033e18b806916ca16b42d786030c02017c430828b12de140409b86570afa196c067431780d22d94300805f10ba1744114824b174a3e247bc877d068e1c9c0988353062e19f2034c0691552431c034805f06de2d9414f839b00d22ec21cdcabf03af0e6c213415da0ba0ef209bc96f0eda109a034d0c7026e017c1b7828b16ca107c55a896514e22ac425c81f90742275c0ae8ab707364bbc0eb87cb263201a43aa8c6f1555075e5568965156207e455a84b9051629c497781d70f9e2aac3da885d079a48b20aec4b9051629c402f815d107e0dec5808a7f0f9e2a745568767249a01a47878a908743107c4b28ab103f22ad437c84b9051629c409b805f06de01c455b810d15560e840348c6f0eb21f4c1cd85228743107c09b8071156e0434555828b14e2017c1b781d70737138438241d792ca2ab409d8ab103f22ad425c8b6525de075c3e787cb0e4e1d540b0824f18dd01c64b28ab1156a0a2c5388b65113a019c98c8aab00d231bc3ac87d3053101a611182250f9a2a42033c965156207e455a86f9051629c41d084b910f62d9402f85f701be2ab442c864d00ce01a427782990736075c3e787cb0fa618ac313869700e216843da87550fba31bc91685e107a5107e5b2813700be0dbc3ab80cb084e1e24270841f0e0b1c0c42f86db0d711a7622a89da883f2d947c487790eaa1df44068727084e1c0402f828b06a60c5c33e931904da1c1420f8a79159a2e6c54d441f87021a7420f89d281972d941458add14ea25bc12586fb03ee4c641d88ac70ef2178c065875504f6088c11287cd15291e265b281370f111f9622a89688f13017c1b78861084e138441680f30eed1db627789748eaf2d94145857d04da4c640678add14ea25bc54a8ac7044a1d5c78740cf9f121de43aa87050972033c4ae470594ee2a641128b50875f2a1c1be89e0826f04dc1d7813712ca0d141a383110dba275c3b68aad0cb6053c33c828b14e2259455a805f09f60dec3e58a9d0eaa21cc11185bb18de1c123b6cb010cf11c1642e8aaa8cf3233455b450192ea0dd44b141378a020a7c09b834700be0a2c36e88cd06221c1433c471fa4a62b7a33cc67906891c161a9847300ca057a36ec131068d1b5e1ba8aa08cf30ffc8714501a18e0d1c46681370cf20d141a3805f05160d4c36b86dd0a020fea36ec28b00be0d141a383530dae218407b80ef00ee01f48718345029e0e940f581cb0cb60c442dd88730dba420236bc9170552420425c8aa48cf30d140a783a5068e017c1b7886104061b5c33c882d01da02d443c83df07f51b5e10180ef00ee01f44c9467d93ba0e0456a4137a18e04da33cc6791fbe307c07c851b019a046c096802a8cf302d405b81a516ea2552239c6fb0dea2b9209bc31104963e2409b877d0e4e259c18b8aba84972e941458add14ea25bc56784730df607dc32683b10efa1de43da880d0eaa48b412583cd18de2174563413786220d1c09b83fb06220d1c09b8ba50a030a2c1ffc5bb07fd12c622a84ef15990ffe94a8255127104de5d2805f06de218403280f308e6109c09b84e1105a0ffc466835288e72b744b78acf0df607dc09d907887ff1c040af43afa18e2ac21a9c9750702250218ccac50702276214bc37f06fa279a09bcf890efa1c9c4b390611575033e4b48b9b12c1017e14b80cf1452017c2ce86011756253418c8207143604dc8638681144a28840ff864d24420cac0e1c12b1429017e14b80cf14520d4c4a68319143604dc02f80df218e289482187790eaa11cc0e14353819e286c51486fb052e04dc02f80df03ee0cdc1d78d691cca1de43aa847310ce37f214bc0cf143a0d4c18880cf143628a4258877d101a1bec14b86030c021674430828b218e16bc2d68a2507fe19d441e864b0c9a285c32b8a21067a36ba1ffca2909662884095880706810d4e0678311143628a425887790eaa11cc3be880d0df60a5c2ce894d068a0d1c91d870514410a5e0678a1d019e0c4450d8a2909621de43aa8473052e04dc02f88610516037c8638a25038628a410384b307f60ff451083df079204ac38f4297819e)) (q (ReplayFast.packedGroup 6 0x200c24145ef8a9a3f8c2f7469d9db60b24726415f82be2ce458986ff24711a5e3b8837925b118d631a82948d2300a4147461d85ea0d5c0f542598216096220bc42f082d057e1bc8b3902be187233cc5f5257118ae315828f04ea05ec14a807d01ee03bc0798347068a11ec02b8679020a0b5401585d50ce60a2405587d48cfb46c435e46798c560a3c13a817b052a01f407b80ef01e60d1423d805705f207ac082802b01521f52339c7f9257118de0148635a0ca0a320cdc6ef033518ae02b802905a10ffe01d8375017909ce13985ba86f326c430e83ff08ae0de45bf46278dc22c8a30cc5432031043e22a8ac88217042c08745e1a5c228722e4ca1d1586169456045c58a4210322d0ca8b145a169457e4523882614862e285c88a3716ac2b491ae88473b5c2118eea8a0f471c8ab85f10739140621a841b1bb5137e55d8967096e2b0a18cc319155112c61d28b04894f43e441944238846379a24cc333144d112632c9066827b259c5548abf027a2aea20fc1490af90c862a7832087ff116c47e4369906e1142154c2a906d21b6443943d38f722b821dfcfff06ea00f4041827909be484a1d7c01b0e190e8625a8976858f0b1c31b42d785ae1a42111c22317250e0e37b902c855712dc79b4195832a0aaa1bfc6bd0b750dee5b58a2886f312dc5b6437580263efa1b8c67d15590d4e2538edf1bde10bc77d425796ca3572125c25704950d360518618864f3b7c76984311db90a5e009899a85170a2c14b837f070227aa189cb3f0b6d095e12b842b086239ca184c337137d0a5e578838313e50a2e5088b4706fa2c2a13cc19510e9095e7438e6b086e3a0a11ccb87047210cc6d6424b9d2e39bc2168e82821f043c0f54225818e170a10ac225042908e65c38e6e844b28dc1c08373147908564e689bd137d07ce0f886f512250666859819883af15542e58b4f0759073610184ff037106fe0df8d47084235320dfc43b0846362a0c6c37f1455060692a897325062ad20bec1bf075901c6546807114fd05761bc8a7c826f0a5c9378ab6824727645628abf248a2aa202ec67f040e0174397823e822b38341238d78821b1c7c55840cf865e0bc455a40cd8d363652065c0b5016e00aa034ca83150d019e1a9896480bf092c25c87e48053017c1b78029143601a403380cb145603341d288610246045450a81812511019e0148a1b00be0dbc4a680671456033401480671456286c1458a1300be141c0868a25143e033c50a8371065228647c48fd307421de2067c0291436019c5158507144a033c2528a28819f00a40338a2b0a0e289450d81f700be0dbc3c087d3145208e40eb40678052286c033805e80d300a410a802900be286c03480cb14560dbc066802900be286c03480cb1456285c1458a1306de043450f8123142a0dc41898a191f1206343c084991445032e1bf8381142a048c4dc4069805201a406590351455032e0148a1b00be0e0494b89b880d300a450b894d0272286c18e81f700be0dbc5128f890f021de43aa8069019603364dc837314321a1c1be80cd1429032e14580291426017c0868a1f04f2073412b834d251901a60148a1b00be28ac033c37f0702285409889b88053431c145805f00ce00a40348ab1156a1be406581370e0629fc197836f10c2003c0ae80cf0b3a18040be89d703e60ddc54e86870a1a1ae432584e119fd05f608a817d033a307a0aecab514fe0cbc5388a910682089445c823b1c0904de55a8a7f065e29c41038861156e0de41c183a313ae060408a8a9106822c341128e04822b081c0a187350a3603bc08a40cb805201a4558806700be0dbc1458137156e05742ce8ab50df2048c4eb83090f9e20340658143067a22e47ed812720c602047a791a510250c260f981d7901e4bba0aec0290cf204de0148ab1156a1be4034806700be0dbc1458123019e275c2ce81f31f1a0dec3e78a9d101a032c0a1833d061241ac7ed40cf805201a41df8aa881972ad43c291fb152101a60148ab100ce081c4308ab509662aa455680810d020514095811902520d042e183a516c603e2014c05f10c2032c2ce860300d20c9c1788029026e21c434381d7019e04340ae41d7950e0dc4550413785e20dbc35c84e1084e14241d74029864e01a402f8137052e00a2067c1ff084e13841ba40698196019c02f836f064e033c3e28145166e16dc2bb812500d22d2c3438a9e819f180c02f836f10c216bc2d680cf01ff21c435c84951695033e02f88610516033c1a08807045a049414b40cf8102081c34088b9045a045414b40cd8c8a2d2a065c05f06de032c06783ff05e203340eb83ae819b0ffc17883d3019e032c033820700be0dbc145810d01fe075c1d28143150e0dc45508fd30302131428d905d019a03bc8d990b887ff233406543d3819e0efe033828b01020ffc1fd43a184ae4b0a067c0cb00ce081c14583a10f8a051433b88cd019e068c1a08119122e196c7aa91a71286123c2448cc50a19033e03380cb07421f14466820710c20a2c03a807b019e438c2dd8634819f032c1d088cd05e20a2c22480ce8743032c09b806700be0a2c04083fd07f616ec85c88cd075e14842498a568197017c0658137052e00a4193c12b00cd0bc619383351515032e02f81370e3e0a5c18c82f101950c5e4f2838115c90bc6033820700be0dbc430828b0102) (ReplayFast.packedGroup 6 0x74c3008d5b05124b4c588872f0ecd04f6134828880bf157402f83f8826704ac007405f8b1e0fb433c86bd01560a22007c13d001e017c09982570e1a28a45138e8f0b46167c15f821b0e7a3cbc7408fdd1d2104ce02f8bbf0afa4b3c1e9829501d6003c12b87df050a17441ec869080bf017c007870d0052017c12b838c80bf00a41bc800f177e15f42ab805f04ae1a44967405f80be1c7a007c00f0b7204cc430800f04be00a43298d711b32259c1558579099608a42db900306d2163431e81e114520c348bd42ab8052194c6c6842d1b0d097e12f80291e263a046c682511439097e3298c191b19043e0878ada817b0f643f7400f826616740078591079204f4007876d02660afc01482ab04ae03ac6b88e911c5e3a0413a80310ade08842e084350e7636cc79a804304be023c05e42ab84ae3de2007c00f026618f45148a25129a28841558a1a829b43e4075400f8266167409e82bf0d821db42c8814d04da0a1400783c984ae1a92007c27510c2003c01486030b5e156412b81771ae23a447178e810b7a00c42b78221086a1cec6d98f3504be10b40478e6d079202f2360c1330b3a04f415f863d0f9a28a4512894d142e1be48bd91fb10da1b04748881111521f4c4a88729144d15c622880db20c50de63828908826704cc5df415b9d0e38b47e28db0826704cc1f785790afa4b3c20f83c906f221842b890e3005218042d6815b04ae03ac42587790ece1db49499227003612bc20787928ef347dc3bc82888267095c97881330b720f4c967857d10c2048c09e83f907be0f5c3ee8f25008204c44ff80f504191f761ec92d28267095c9788257027a15f49678bbf07f20f7c0148123178604cc792463d975218f23e5c1b1017d1ee62bc90008f2f17d43cb477791ea118c526470d8eee094c386479781ba0a223c4d09902ed1de6792929307f2006c573476d84fa03aa099c277026204cc10689fe8ecf21ac96984351ab51d6609880be8b4f09f42d34753a38209f43a9475781d60a5406882888e5f10d421682451b4118e6075829501da0a222cac44b0d7a1652319c1b1008225fa1f2c0f905290dfe2dd83f886f316e41e485790b66163480092d31e4e0fbc1f2829501d6280c068837905123fd4930809f1fbd0a3e31c85370c6508fe1bf9010837704cc59a413d851e04f40148181037635c43978e810eae118c0c087771d223a0431e8029047e115622a8906847f3a042d690bd085a08fc73683ef21f11d5e4b7806b12111cbe0c081bb027a00a41c6c38d14491ca6014838d871a23ca382c90d0972234a0ddc13d00521c14469896f051e4b3c2be818102b625a422e81bb25a51c1696787050972060409e8029121201ac147857d02b635bc38fc459158d1c16967857d030204f4014828f12e62b74486806b005224340ad8d6f08ba2b2a362caed1b751a4674282551add0e362318e8086f71234136424b859e397a0adc02904ee42f42f483d708a205241fc80d7079200aa09ec181027a25344b989710b4a056c25186911d1d056e09e8971129a25cc2d2896f030215f40ad87df04da11dc4b684e309123a520adc57d027a25c44a6818102b625bc23092d2837709b423b896d09c620d44b2413d830204f40dd83d30eee289a0ddc13d03020a3c1258d711d1e1ddc3a38a29144a1cec3c8837b144244cc73b83d703763a021bdc6f702760a76230838c849704f4147857d06f61c143ef413d830204f41e986c5144d04f60c0829d0d8a15f40c0829d027a11840ad92d2827b15f40c0829d027a056e800826d0af21224125413d8f9a2a5409c8add156207dc09e877d0e4e1d9c0ad82471e1d0a762ce8a29142a28940fc84b909461a9479390010b1e381473b871f053a23643cb471f944a06ec2338a0311e51c361288d968e0b09b424683fc8d8b128c348d0010c79178607683b48a0f0b041668e5889b3130407c44ad81a203aa147cbbf03020a3c50e426d9eaa3c9425484ab0b32489a0a6c26d047616ec11e814d25990a3e2518777200618f2146c10b057508e62bc8f7c82bf08e45c38e6a827b4af41d88b13173900860108123874e03ae348828c8043057c9719215068a008432d814f21c603ac2564021868e0d140af808b005216e414780ef0246140c01087e712f243e482e85e082470d1c1a2815f06222d6c0458029051e03dc07992e9242a4b8c032813d007e00ac3f18227097a048c09890bf209213e43688873031d048e4bc8131024504f687c8029027a136485f413da1f23c4c09e4021804220742839057247e42aa34bcb310b4a2cba0f9c38103e518ae86284d989f21f8226ac02907fd057e0af834687bb20a41ee84d4877f00ec62b871682bf057c1ff815f077e0a32253c83305110efe1df83f5068a057c31584a70d2d135626a8ee1086a37321dfc4d916f60d140af83be8d2f34e41ba8277007a3ffc16a82271096424226cc29502bf0d1c16f815e85f31074779415f868e04c407b80ef02be01f403b80c7020a00ac05381eb0c560d140a782f90d22099405580a701de11340798029094e4534249848d217e136424187290d2d057e07780f7020a18ac1a2807d00ee031c015802901e60a3c07b80ef02be3d2c85f86d305120be424986b98c121f520afc34521c60a3c87c831100ca1ae430482f502be200c77d8eab1c6e378c3448e4e8d73))) (q (q (ReplayFast.packedGroup 6 0x18ec32081768177161405d417982f228fc516832b14a1016e02d818684bf3bec6f1843d1ded070e47b86df11f50506796821c80bf249c4a5899506e6262a007c25f143a003c0a0820b04be070c02f87df05ce05cc5b3867e85cf017c0e1870d0fbe003c0a0825f09be09b424290be828303ac02f8141001d097e43081230386017c00781e301d60a541fd82ab217e0344105904900861ba436981eb005e097c7928237029e268c11342738f0a3d7a0e1c1c304e60a54075800f0416425415590bf015e13e42828bac84e7017c1fe41c3801e017c0f140c1944e174c515405f80be003c2dc80290e0e4974329902304ae35d46b780bf2095017e007805f01d615e40e182951e4e0aac82880c08387003c02f84932189018e2148e7880bf2184031825725e2003c430806307f2163c075812300be056c14a85b30416412485f80d10aee1b4c0e182891e4a018413980b5160509ce3d383b502c60b9a0e1c86100be0a5436780eb01a2003c105832108f2048c04f8cc7170a02dc0d28f19098a089c017825882b700a43839023017d050606c829480bf003c0a085b90052017a0a0c00f028200a482490bf0da606dc06083f90082122481c82730c6618e20a0c00f00bf480402f406381d63f340e1800f0412056c0f581410e6a4a4c960828900c614c41f242ad81d60aae0688ba28183010c3dc80c1013e18e2134c2050529078e07580d98e0e419202fd0c50529006650d8a17142a110450c400f801e049402f836f01b200645128a271372211c50d405f81b2003c0ad81e300be0a543fc8fdb0eae050c792845080bf078c06c805f0032003c14a88b91fb6051413483fb143909a680886730ead078e06380d9001e056c0318fd90529018e0ad8063013e081c42240d9801e049406c81e304d217a402f800f02b600647e68fcf1f362dec714870301d60a2479282ab20e20dac51491e7042a294a134c00f024a036407585eb001e056c0f1828900be00647e68269055700a4714863507f61c0c5bc8f2484d300a451288f3143e26e422e80291c5218d41b587031432216c51541e38032287402f80290c6a1c0c075827d001e2dec836801907fa078c5128a29143626e450b8a2114560c7c95141e3891a3f420eac5e900524c1440f41c383aa078c0b941a3846a03aa031c2110082027c89f813f0939017e007815b00be16e4075829511723f6c0a181452526018c1448f270ce615e41fc4063801e017c14a82071172048c0ad84d880bf006450e800f00c618040ad80eb0512164433f8173040200a4091859d003216bc0d1805f144a28a450d8a21137212cc32686510385017e300805e8347003c2c8867f02e6080400c92931e4a30141fc837b144a28a450d8a1714420c7c259871080c71db4031415b83a63fea031c06301b3006450e40638052006400785ad0b5e03ac5128a291436018c78d906d0f9a2c4432a8a211fde12cc241406394521be401488f303fa09fc2d785ad04ee180430181230b3a285c327831f07621df440686750966288409481190cee05dc0eb813d028a00ac1ef806280bb163c58a401980ba1c3407580d9050a0064007815b02863c6c7ed82950f8a3d7432d86770256024c2868a81073204dc1b0417985e22cc41978aee82b7017438680d90032003c792812503461f1447181d1040e09b4450812b0db20a5456189d9157e2aa4482848f09122af4540870f0ed2139c1be817881b31f7c02ec01900ba400c06c92250945036600c805d200615e40ad80d90f8a08b67aa848907b9056e007805d0b2219fc0b98201003216e4099c029017d0366007805d0b2219fc0b982010032400c2bc85b900524a4c60282ad25e1017600c863d00ba1f343e2406985b2475a02ec00f024a00642dc800f0c0200a40758b4305122c44099891d0ecd006603480190246003c7e680d900ba166c1fd40d980d203ac13e8019001e0a5406c8f1b0e1a3f341fe863516f638a43818b9506c20dac0868aa509660dc42468f5481b3006486180698fbe0066091800f1f9a006431e80eb050609f42c8805d0cfe0a540b9820100d203640958711019f0bc40678a7e81b3005c31e8ff70c0616bc2c8849d0142008c591865720e204ac2c340698c7a4a4c60287850e21006600780190b223f34091805d052a036485e800f0032164433f817304023f34091805d180a018400e80eb1fee09f43018275046a0fe43c2849700d204ac4f6832280d304ac40a8e4500d2056a06cc019001e16447e6812300ba0a5400c90630b5e4a4c00785910cfe05cc10081d31f9a048c02e820f238203641f790e30daa02fc095855d092e124c11680ad0f92145c387830116f2391206cc0190b22418c2f585af2526003c33f817304023f34091805d017e017c09592f1019e08b202fc6030b22083c7ae865b098e195c09580928033003c09180eb0032006c0a088b901b2127403184e5052a0fbc30084a68033003c00b801901d6050c83689831fb605cc3708655020e0a540e985af05122ba409e82670056049c0494019801e03ac091805f0af2006414a8f271fb6081c0688fdf04bf13043ab4019801e03ac0918601003207440f082890982097a00cc00f0c0200a40758017003205cc0e982891622097e3b3812b1239017e007825f028a0784075801700bd097e00780eb002e3f6c00c8173052a) (ReplayFast.packedGroup 6 0x9540df426f80ea17820d0c0c70ab504b62e5826e8237080c0dc811b025a06821f0cac108c22afa1ecc9fb16622d744d38b68878b378c21e8efa86ff2a1c53f892d1519029e17a80a703d50dde9398ab286bf1c34394435b89e20dfa0c2d27d030a1da2183d155156d08fe2c18232844b067c22041a1836a08940d04215860e112483841bf837e19ca103c20f00c200aa0c7c28515f1029e053835f237a0a3203ac12500e904de2538eae80eb01d4079818f001d01c609b8070831f059c103807502520d4a03dd0e111de123c51a4075831e031c389823f040e22e410a807b031e031c0918b5901d601d40b286b8831f08540c780ef06af048c28e418f8256307c1c880eb031e09d40bd423f82de08520c2ca9d06ee275a040c39106b606140c48357169a424203ac12b078a03bc091807509264bea03ac23f078a01d403d80812296152c2a385450052453424b848d0a3a063c3dd809307b23f441f488ee87b30fac3e283d90b421fa477c43d98a0e3a4a1e2c23f001d02ce0598eac876f048c0f5423f824a08fa1bfc77915ad02ce22680b2858b1704162423f82de08fc063859f0252059c103835382462c7211fc49302de0464094812b092e081c68e8391047e0e8c10983570b860f1211fc35301da08fa1a9c59f183e0844942423f824603ac1c883b703120d0444383990722331449d8185169a0a2210ac20701f312b407c410f87b2043a0c7c189094102ce39784eb1611017e52f85d314c500be13b805f01660d4c0b783fd02de1c0c45f85ad0b5e21c43008341071a0fe435983a5096200bc85e823e805f04640b681250e0612243558af5093a164c1f6801b005e103c0c7835b04290d4e02f8346816702cc02f8fa28167017c13b86930b5a16bc05983e106820bdc30186010177195c1b540b380be0d1c092816702da04a40598341074a02ec1ee40b380be0d1c0b783f9024a497434985af0b5a142c13b84890c0620bc24e8341074a0464094816d02ce049434680bb0a2e0bec0758717016620ca11fc4090ab902ce223868d01661014258422da0d60dfa10ac6270681017e095805e8297180c290405f8262017a059c23f02961af4059405f85be0d1405f822d017e0b5437480210b5e16b415f82770f6e0d4c28190c50a6213e40e791b10d16134410a8f9300be131a1a9c0bf0afa0d4a3dbc0bf0fa91ba637483fc89fb13f45be4789885a35320f0ca57110210f46ce414b8c4e0c3c0f0814b17ce281a10ac215085a13f421a805f1a8908565be805f1a9a10bc3c4405f80be08523c4cd891aca35dc1638d608ce736246c184291a8919663398814832f19640cb4423802200741ed4417882e108a3b7c985131d1cbe22689ea81c7032407146938ede1cba32ac6930caa2732280c501141a28442748a088d231c7c1258a8a8cab13c45314373940e0fe202fc05f00d60dca20ec9ef08c60dca20bc4170839193e348825104a63642145c4630515077e3c488da83bb07740ef45c7980a1952280c4f10c9d073621885008307060c0e6413d81aa04f2143c5c7050d1e9e109897a8f4309dc014888e8f270d5c59d424f849e2252395c20f13f9176e370879283af171c0eb41df839e077a162c2c50e5517662ec85db0fb11e2619b8b0e87b70f6c33a47859a9209546f3477989d6278233ec67d0f2d10ae2be842a8ed349f453f4287850e49623b3c717052505f6368817c85e30bc423188d48497092c16688ae8e5f0fdc1fe80571ff91ca650784eb172d1c7e674871f2249092e12588ae8e3f19ac3368f06865b0cb41fe470d89e2138c50542b5964e3b5a085c10b0569193e27a864e86e7247c475891b06e623c2382cb07096e2602070cdc301c235f2374c3df068917c60bf80ac889b138c27889e887d73cec22685f107d51b7e4e389cb0966270a2cacf250b2917fe35e85bb0bfd06f623581bc895312a425b86df08ca11645c146df927a115c49744a98952119422c8b6e895324d422b8928890b12a424287a0895312a425586d123451b0647c8f3a8213042444446b5a34e153c8d546a58352067c25e4683802a483a33cc2f706b20eb233ac5b708a119ce1d182b48b2f165c8574651872a0e8c3284671a2a6086a32ac27718b6121a328c1eb11060eb2327c4eb173118f678a846508c2249231cc6f90ce118ce33386308bff113422580db1ed9174616786428b6f035c44245a39b2a091c712459f840e1c4c07c458d91a20d02220c16703d506ae22089b6834306ac0d081ea8ab3385c1238d848aaf15cc8a98220883b3b3420e8dce87670ecc1dc8ed089cb160c0e344d9844e0c3a265c5ff0781131e3218e9c89831edc91644a784aa35e2037cae900dd128e7ab91de893b3d541a0445d85aa472a088c111132d11061678e46885710ac16782c51cb110ae75e82c91c9105f636c86e10dca05f21f2d0f91e4a1e5a1efc33d00410ed68148f2507ed033e06783b487931c0c31b43b5943628a41958a14871b030c35a4073805e07ac03980d70055028e051868286f312fc3c443718b0a207a1b5c1070b0d0da6322870e831b28540c68a1a86c32784473845d13b50cbe474891111d90ca689f8b53198d0c9e3699304814b02942094321864e10ac2168f0a85e30c8419482f113210ca6198832916890c865458af1066e25f2178c32b13690b9e62d9276830f)) (q (ReplayFast.packedGroup 6 0x43c20680639d0e018c6d8415180fa01dc03a80ef01ee03cc1078b61047609041f280c30b32153c2f78f2500521c2423681050056062c0a880ad220e1032061c493217d02065b0820f00ea03dc077807700fa02042d38f25018641442819049072e0f9c36783b5163612140a840c380ea03cc040807704763c942d383e500522d8412084410b32153c13a8c37021e3a1c6d88e2d085210f47e28e811cf23a0c15f841f15ea133c5cf408196c2083c07b80ef00ee01f401480eb0f3e08dc061808103b20bfc0b183930d160f1c0f5c4411781058e03a80290f3e01f403b80ef01ee083c5b080eb0186020417f81d9064641440a7830501e630dc2208af50afa3a4474684310789030e075823700521e7c03b80f7186e083c03e844901861b44367819502c60e3c357909503d607640e580a906160e8c2e786470c423d520f5c0f3005201f403b820f0f3e030c0b186d101ee2d8484a86af071e06540758237088203bc0f580ad029e0e8c940840b02ee0f1c5e043a3888201d4013857d06b63a320b1c6cf07ce1c248288b78818703ac11b80290f3e01dc07b8c3716c2083c22481630c8e030c25883ad0b9e0c1430481ba82c703ac11b80290f3e01dc07b8c37041e03bc03e844907ce058c323868b228d0e7e2be810f1d0102060f58877010104f60bb8553027909a627e8414847b01d413442238db21b44111823c87071b4417b865883372ccc596819b13e10996011801304ca1c5a10fc57300620b34128821e86fb05bc010436788920fcc7d2436188920a52173c125017d07962b4825503ca1d1a137c26f05cd0cae0d8826f0e9102263008674810f021c03a8088853b04ac12b4209935a0dd20e4c0ef0dd50706024824707d505062b7814083731a1c8a241a18aa60a4a0bfc1b902fe06820b0c95f09721be409d81611512495414e416192be00a448081c114fd039e1be8026818b151c2a18bc8805f00a4017407b80ea0a52013c027128201d414a80c500f626e2062c02712824974073407b82c2275c03d8027128201d4473820913c21c0430a80e9018a276c4f289e10392276424089dc82c305844eb4209804e49744a041f9829204a42db407b80f627740fc89e1089a07244f241f9804e2504250816d00ea14c414a41c98966072203dc065004e250403a89d900f6278c0fc88ef091e1234017800e83f301940078027128204ac4e889d907ae276c4f2807b13c649744f086f9028a275c0fc83a70dca0e941d189cf21de274c4ea927d0bc60e7c4ef41f9804e25040b689d900f6278c0a2807506e201d40fc83ef091a162a0fcc02f022312541ee407b93ca276401389410cee019403a88e703f21b64372865b13a608243408f2300f6276c22f8111079a334c3ce87f3070626e2088c9d9004e250403288ef091a0fe203dc027128204ac0a2836110a20f5c47c88a108a623bc79984892362044403d836684131bdc0138941028a01d447381d30412275c4f0831f08ce20d444687810efe1c94195904d13b50cae3fa8027128201d447390b1087a17f20fcc027128243841e6807511ce27640a28f9113b6334c3d2878313ca04ac4e889d7065622320e4c9d713720ef40b0c33513c9009e0b089e513720ce401389e10df20f040fc85270f9e20340e489e30b4a2bdc36386e68393009c4f089e50df20f040fc85270fa21c8c4dc83390052239c03581c916a90f0601389e1097227920b0c02701cf11344f04027804e239c4dc806b13ae0ccc0fb80e713ba04ec1e081610e4e1df41d886f50a06279a1e0c0e713ba12dc4f2402793ae039c4ee802913c61bfc4dc833307821df4406802713c9039e4f280e713c61c1c22140e781ce275a221d04911ce27644eb86fb06c2110c4ed80c908b2215c4dc40e786c2276422180e713b5110e1eb847f11921142073c33703ee177422180e713ce430447344438bba115c276443f866e132a1b0c9d913ca116c21f8075094e278c92e836113c2276c22188e6894f116c36984a71fe62782253c9e508b610fc4ed807511ce117c22140e7819207d422b80e688b7129c4f189e51282116c26389db0da6175c82488e708b207d406489d701cf0cdc9038d9b0f021c943d1920b01cd129e4f2894108b6131c4ed80290bd6239c4e78503218a279c27c89d708b21bbc4ef8337211e230a21fc6e121ae10fa22dc9e513c212e422d89e30bd2129c4ed445b88b6239c23384430959116e0fc802913c627944dc84b908b61fe44ed445b8dfa116c8198382887f277421f85e9098e278422689e313ca193425984ad11ce01d44a092110f9e26e440685a506722bda263c6d3098e412447344c78bd217d43a644ad898e07d44ed85f5139e17a44f186f7095a4842263c941258227844a089db0bea273c2f489e30dee1b840fe89d921ae277425986a1095b206c4dc444383fa032425684b908862502256c6a10fae1e0c4eb85671371110e37c85d70dc212cc4ee8fd121c211dc1e689df09c6110a253c02911ce1be460d806b137107060e084a489430194007444d88c2118c4f1802911cd0dce1b983fc825b04b41d64449888201d48a680f300424bc2223ce170e5a386a220c07504ad103e03a8020881315cc33844059f663bea1f6c08b001d048627c8477024214bc36c924687d700c438c423d85f608f21f4ca1b145225343988a24837f) (ReplayFast.packedGroup 6 0x84c080830d05de07ba0dcc509052a1c0c0dc91e681db03b41c643cf805209dc17742eb81e6003a162c27502f6154a0b2c281243505560b38165001d0006000815483d7000479c41dd80021b32080c6ad0d520eb207dc6cf0e0647ca016c57709ca05da000c0011099002601d8366800300b4162848f03d6054c1e78159001244c43c387a903ba00a4162857700020bac288851310de214c44e84710202163c171849501f620c42d890bf24ee128c26641dd879e44c43c387a90f360b14004857703d605640a982eb0082000428a85110a2609dc4378853113a11c423781010b1e0b8c00580fb0a7e181c41881dd0ec6100c0bb91e724be224a004c00911590f3e00488ad116600241e881eb02a6000442983f3079d0f46459844911590f3e459800121d2015c42941eb8a26143c8e791308013002416281eb00120bac03a83ae801320844594001800213dc16240058062091c10e4001805a14542888513000211c423780050011000628a85130f561ebc3a7878b079e0f4429980008013002429b917d07a1048609086d109650bae1628495005a0f0c17544f7891e21ba259c6cf096510860a98020805b0b1424b802c8203183c0808bb28747014c02883a2858b13dc162849300590b1627b8869112e15c444c858500724c2c21082c511260b2416780a1261a20c42f9807514c113de44b889f09ee10dc01644f78ae22264021889f112e21a434c85110a1e1234437930b084a1eb444987c70142463427b45718ae2225a2c2c48910dd15c621d802d087a124c44f42eb9132227c21c802c85470bac16082a2888f15c422343a18d3226ba142c1fb20b507c637b83a083df0a141494193804e07c40f7890282ab05540c945678ace4bd22b8c571085e10ec71145719b4e10b46d14567848a094c71043e5848a094c715412382460f922afc123133d052e091814a810b048c042454b824620ea2a1c1230d490cae091832a8393048c0e4411b8246046a053c123014d14f6091861c831f048c0c7410b8246042a29ac1230cf102ee09180ba86d7048c1b54073824601ca146c12305190176091805c8a47048c291438d82460e32297c1230b89075e09181d68a4f048c590452182462c3228ec12313e9146e091872a8a33048c4aa4517824618a2283c1230b250d36091834c89fb048c2c344ed82461612272c1230a7913760918518899f048c28b438982460e2225ec123097911d60918474820b048c08243ad82460eb2265c28524c9131e01e84bf8fc601dc7ff446788ce4b2a259d0ef08ee474a1bcc123005209dc3878475030d0c1e8118026853f009c14f830685eb035c2ad42878d2e28fa112c5eb097e16bc2d68a8f06f1058e09182df02c612c41a08347044a29ac39a40a385aa041c1c184b101460b541a040a382460bd405380a3202a09fc143860308f112c60b68346895b15a427244a7866e395a248c1870d75121e09180a316b11216091820113250fae01f83ea84331dcc3ba8f350e82086c10c853500060982240c5e921f215c2111d1ad228504b609191c104fa006c111812c88f728c41cd89f886531434194420982460822236c045006d117e2f4805b11810a1e09182870259116e100833e88ab00c4123851a88a713747db41df83be1dbc4d5444d8cd60a3a168c0550fce01dc168444383e2464a104cf7101e60822220c0770105107e2078294882b23d422c8a46881708a401744019e6a1d7430586ca87d7015c1f8808687cf1e344b543e5816a0674113895487b71fc443143bd877a10f421a83c589263bfa1e0cdf10862379a1decde70862124c6f842c58ade1ec43a2822082eb15bc162410f821e00a40ba424385d2090a09ec13d0836109477f813d083610842498ed6827b3bac390843109263bc2012c02502790ed61dc9178870b007c1c243af8246157a1d3c123075d07760ed81dc87071b841c1405980b218fa1d2c44901150e8e0d381230dc509be091826e873f1a3c3c94379818e0de21c6c20316490e1600883da86e31594319435b82460dc202dc58f00b50abe063838c83eb253403a88f283cb009c05888f2835f00a403b8f12827f15a42ba8ed6810b028413b803b0b8e021409f81ae8297052c23c404b84aa012c01883eb043a3d9415781e503ea1cec37b91751a790c2e01f8086860b1e34898428980764c42042c085181a014402981ae84b3121c007424186b6009a0f5c03d0482022c0418123075e07aa120c0f303d508ee14a80eb0bd60a220f5c495092e0f720c5c6f10dfe0e120bac17508aa24220bac45908c62b1a0b1c27f01d5058627184e914c5054603a834681ef003c03bc40f00ed03be01a82490a3502060148a2680ef01dc22080f3089200a4978808101de380c97a8db11d0a15a4875843d0e7a3a0c79784910e3e16aa077c435086222ec6db8db50bf212443628a6481034bc474c8db91d0e38240ba8e91086615a48758e970e7a12447978e9b0b55018e200806280ef00a43cf807680fb2a2c5438161150901de079844125e201d4220808100fa01dc61b80ef005211ec22890e3073d020606181ea80fb0ed40a8807d00ee01d407780f701e611045b08081047609041f280c30b32153c2f7818b04b20c142be84c902c50c167308e911c5e36cc3448e40831703cc220815100ee03bc11d83e5018617bc34281638052)))) (q (q (q (ReplayFast.packedGroup 6 0x2e447f8a6308c629140928b810202256c9368a62820307f4380909a80bf02e401480751086017c5318a6712b6118409d8a45240628a202fc84302c202e427084ef0052297c378807512ae017c520813b14520e143be877b0f6a2004080911f14761a8c3168131145d04ee098818c8173138405c8655217e02e432a84e1027627342748173138904ee05c865509ea13ac25984e114524bec522895b03461bec09d84b708a505ce97d893f098612f44728a29096e05cc12c89c882e7174c2328efa817302e42818a24820311ac23b849f14a902e6270851f09e22e343428173127e28a43ca80b913921184184851f0f2a28a449f81f1138611dc7aa842a817328a442780290e1e42ec1b488b111ca189408089bb08c6192c19880b9242105ce270851f171a13c403a88e508c61a144e0817308ee1b7c0e7848b05c1073e35d870f06de272423389be82e7147c03a88e50d0a05cc35d8a350e1e0dbc92d89c9137e1b7c2334173909e46dc34284db039e07640b98311145201d447281fd0c4a1914553849d138505ce0b98079073d12f64e18121138912ce52e812114b10c2e01e830a8103118c230808111e50d6e03a816d02ce0d6a157c2af036e248223cc46b10a9065619e8194855b01dc156442b90320d14144406f88f201ba05dc2d5020e0e0c05d407d885601f2135c26b1d6504260118108895b19b4514410b898a042a254c71f1451128e251800e86531c0c19444a781e63f22012c02510490e160fb84a6803b00741c2424f8092093a05dc21301750f961f287fa84930924256421582860852251c0f30a4d11c603a834488df0cac48043c1878237d2225c3591f99110609286dc884702ac5f3441b9162217a202c03f07490e8e07980be813f00ec08987b30746027a201c65f03d50fb6300802c807300e401a8dc88643059c0b683b6856716dc01582b31e750c2e03b827708460e941cf86c0835f280c0d742e18642101215bd0631eda1812159c0a9076d07360e682e11be506e631e88c1183103c600d801101e203cc61d84bc829b1a544d740fd956600a448140b9929e18e2042c6fb0dee2aca041c37d010a453424b848d0926294c05c807707e2053404190c522023a947598eb11d5203f47574083810a453424b8493017201dc159814d07e2123401f80c701060dd40dc8889056e3ab2159c12b25f60fb20dcc085229a125c2498a53017205341f880770d76123401f80c70036015403c888905660adc5348eb30d323ac20a6cebb1d6e10c475540b9892e4534529830b00aa0acc5284085810a0fc40a64085807e02e420186e10da61b6c2468087003601444a2852301e602140dc4403817200fc1f580c70896280c33a85c7024a1a0a05cc4930172100c20ccec1086a370a201c4310866371205cceb11d5a10f46df409f818e2c4404f819d034e1e9c01580b904fe04121f6ca5321f61a421e8c12b098d087e2b982cd0cd644bc10f43a58882021a00fc011003e007494e8760873f152c2ae435980f201fc3e1432d80ea09dc47c8be6865702c401342899d220cac74084a11ae2106c38882891cf50cae2508d7100ee00a41958e8f1d023a442fc8ac0865712846b88f63229a39b2181c3a5001d0c062c8867f1e92131c00742f9833e06a41db412189f20482177c0f30a2d0b860e682f88373135c8ef85ec82c305840dc8a5c85b70eb41ac84fc858b130c7cb404382624794021875901ea0d4c4bf802907ea15e40078f491e4e1d5a15bc4a90a9226a422c88e0851b010c988426b9d62077634c8eac828f1d6c0ee408d8ade001200ac355198e027c15b855504d60aec399828d002a051c28c808c8573182c01c89308563166c030851a85273c0434d8f02834722dc4ad8337148906062848525030105fe008801b034609e2065c203023a031c065817e850b1c0c7cf425989f24312120c703005e0f1c49041ef81920a120e4c03d065603cc3858c3b0137026c1ab41b989de296a0d0cefb1dee363477a8efd0062222a0cbc493131105f646c8aac82f31c1c27c852e82ef365434c8d928293184c30884ce8227027c87840258226009478f41138292003a012c1490c82044c16d861704260bdc1a3810100ea0bbc012832c82933c7c8f382b106aa190430b80eb058a0404180803d0e2d044e78f81490c2e0b6c080830305ee1ccc08981c9001d044e16d814902020bdc089862507da14b40bc890515762aa456187c52215052607582131055044e16d8f550c2e1ab435490e30a0e196c0808213029e1ccc358882b09160de4149851907b9009616d802503720e42012c57b0c2e084c01282b102260bbc42f82e10719044e0bb81010c2e0b6c39986b1004a044c7a682b1004600542bd82590372084c28183cb032e05240be83d7073d065e2cb865d0a9a104c22580bd04823c0477484291bc905de30b857b04260682012c61705b60ae401282db06aa15ec30b87330d621ab4354821303de0f4414981970f2e0b140bb85cf0916198a1e8c57b0d5a185c10982ef0a6a217c1c6d14d001d00962bd802503df0bcc18082ff03dd009630b857b0d521ab407581970049096614a838d0d5a084c12c81010832179c0c3425983721aa4356838d180a316c5bd861705b60ae41aa82130aee1804267853504b2189a1c6c61705b606e462d82ba84d709fc13541ef8c2e) (ReplayFast.packedGroup 6 0x43948a782bd05b20ecc3038e9d069e1a6c0c3862f08121cec39f87ed011a4bfa0c3c251048a094c6c28e1720523b5a023c157020e011c6e48041030a39ac109818704a209146c28e1700aa0e940b582ff09da00aa0c3c2e9030d062634d8e6b1db63b4c166844c830f060c76d81851cd60b3431787410ed6011c6e480111daa06cc1d18d851da619ac0ac833a830b055c0238dc905aa05820c1c1570692479a0abce4d008e37241a58e9d02ae00c4078cd85039203c409581e882af011c6e4834b1d3a06c41a4839707221a5415f82df05ca39ac76d860b0aae02463358ed2811b17640ab4047808e3b6c057811080970c4476d80251dae16ec0258ec6808f0d242b780471c9a041c04882d507060aec872861f05d20bcc70b837d1b0a1564024808d04621cec13a875f20be3b5c267829101be3d92048c0471c9a00d41a485c10ade327473582cd04423f143a0873f04ea1fc43f6843d1daa024474e834f0d364bfc2ef828f02af1984332866903d50246735810705b206d415d90e50c0e151c30d861f012241b45028ed3043e3612048c091099e08b42da40919cd61afc76b4047812200d41a485c10ade0b2434483510c1608847e28e9d0e761d1413a875d087a3b540c18e6b02ae0ecc7688739076a0b0c152857f008e090c70b4183836a15bc11087410fe2327416f83951da61a541b881810c62177c37b840282af10f42448ed482931db471a4145a3ce3932000c157000102e6144871f1df202e470f40dd80ea09dc06e84870f2d03de06b9049064e2e8a012c02501ed04e607881e8804b051407f8139004a095c978414581fe003c01284d4827303fc1c640f781fe04e407b82948273009407f8302805b00449584025805a009403a80ff133a003a016c0ff001e00942bb880b027201d414b914d005904e603a803d1ff100b695684110fa90096012814500ea09dc24a829510e242ea012c145024a01d413b80ff0aee0b9435686a909ba00b40128fcd00f23e841cf84cf0c7604e2012c075024a0b940a286ad0d5213740168577004a0c8a016c27701d60e441408267005905162bb812b2036052432440ff900a01ec1718577068203fc30b82d705ee0f3c28691e681ff20141a0814300ea09dc2bb83130b5a03fc3f5814481ff03fc2bb88050682050c18985ad00ea09dc3588871024a22c40c38379023204a417d80eb134a1c5a0bfc1fb03fe242207fc8050aee0d040a1831300ea09dc0bf860301fd06062b78bb482ff1fac30c817e82eb393c71b8ef51df605d4755417f818e05120bdc38b073502b605680d501d502b603a801b00461ad405681890be20e440c281ab08de36fa06dc0db05e905de5378dea82e73b5c70b8c9b1b090586220835b04dd057e1ac855e829b1ddc0148a4e828b180c1f6413b82ee363a09cc5db0c4e2d3a090c3950a5a408208ec1c50f0104060fb84c12325039e41187471e09034618f822e819708543ed40bd807a0e942a189b28173093451440b59a8a1e247c94085816a140c05c8191017a242c19580bf010a2b4403d897115c212dc57184f51bda13e456c89a7156502f657180b9158242fc55984f915b2269c05782ac816b02e40c88adb09e202d205ccae1004e02e48288ada81732acc03d80bd15c606044b8808515a2129405c877d09c61ed456c8479093d02f603d897101ce0a6205acab3010a2b4403d8971096a3fc405a80b8810b02f4559808502a60f4c5708adb094a1cc43be87271582032c54b865b029e3e4408740cb866e04e47db4085a0a2009c0f6808515c62acc1bb80d1152e0c740808adb042e032a080c4f301710346570808515c6009c55988a70f021f4c27d833715b604847aa81bd15b1032e0908ad8810b02142818ada810b2b84042802701962a5c06880e78fae1e0c2528ab281a312e41dd90d315b1032e19284c915b2139c065408582a6196c54b8ae102720c9455980850a060f4c22940cb956602e621380b915a212d405ec07b12e102e6213851f0f420f4c03a8145158220d405e83d703f2413205acab301ce2a245518377158202d49208a970636289a05ac3110f4212642258970814f3dbc3b6832307220a541ae8603031e0d0202fc2c9225a00c4110873b0e823cd43f8805f1bca0e846f4405f80be38f421e8e3880bf096c1a4814d072900667b7859100b200642e68da880333954179845d254e0c82008c0b900be03ac13a817b0202080c0088bb9003204740cf8389001d006610180750026006c05a83a501f1004605c805f01d60404068820300ea00a413a817b09c242a40658fe50022006c00c8345046a1d5c26c8caf014d006608082eb09c2040405c80cb00be42a40bf820302622bcc8728018820302e402f80eb09c20a5438185eb02c2040409d90a902623c74286836b02be0cfc00c415f82e60c3a09dc0b909c2017c0b08101030604ec0c0849702bd04ee075827502f60a54080887f030217ac09d818d01d609d40bd841b05290636381815f0452018c51a84510a5d060e05c805f071e05841a3410182020e3c1a381ad094504068a080eb052a17ac8548329077e04020b9c47504ea05ec11b849082c3049405c413b824a04ec1c78181208a40c41a38771051104ee09d8285052904ee0c180f302031104007405f80be04042778a2480bf017c14a82050171040605c905100be)) (q (ReplayFast.packedGroup 6 0x11400282d51f6a03141fd83ca800b125c023836f035600c46c88d931ace15a402580051ac5012e3b690b88063011c1b781ab217209547828e531f8e1cec025876d0061012e2e08400808f3c1c12a8d9480070e343278567098e000c24b812b0d21000e1c6864f008a159c263812502d6012c0ed8059050614842a785990006445c049848d092e124c88f871f25f6011a025c38d0c9e01142b38055010e131c0928075002e0d5c22581cb0096048424b84930e3e011e1af80468097193c1e885668093364c0668d78808f3bfc1298e82800f193c0128006806338ec12a8d628033180430182da802b0b4c7b7400d8d6e397a005c8171d0d001e6ca82511d1100162e0800c8007159c06584be8003000471a8003000a1db42f24005802a1f540028ed9002a3724411873b0ebe00c40008e350a822bac00c83551c9a012420f8e6a800b3b6400a8dc9008e39ac003800b1c9a0014024ced9002a3724411873b0ebe000c76b80011c6a150438a82751c2e160c5de400b80160b7450a4007808e3b6400a8dc910461d043f88003056a001a023ce9d00163b6400a8dc910461d043f880031dae011c16a82e31c9a3b6c34d860b06e23b4a023ca1500173b6400a8dc910461cec3af80471cd60b34160800b028a3b6a023c031083e03ac00cc0030002006471a4015800238d402382bf00923a7400a8e4d058202447354049857e0b2c0b08e6a808f0124001804b008e19141fe8a80808f3b6402385d30092000c76b8d8512b21d043f8804c80973b6402480030062012a026cedb00063b5c14786671da5012e1fe866e8093000471a80f3013d011e513803181d6000c76b80471b0a0954018813f000238d413a827d1c2e160c02481c6808f00a40008e35008e2bac04f87d4808f01940018b7b0052000471a821101d609d413e828104fe099470b85e51452011c01d81130b52008473582791031011e0018ed70b063b646e480391046286c47982490e7601343af80d11081006613a827d02e5002e0008e3505960b0474e83551c9900162148ec88007000c002800b1cd6012c20f8019008d012e01280011c6a028c34e4047800600940028ed3001639ac0008e35005e180c3008449069a022c95681711fe64054138834106c6098a00cc0030892000471a8025000a002c735834d07be006404592ad02e205a480a8271076e13140bd8b4106323a7200cc0030c02000471a8603000a002c735812d1c2e11241a68ed907e6006476381d7009e162424d83d50f321d1481282091b910066108901504e2057c010400b800238d4122876d1c2d001651480251db6023400184491db2009476d80011c6a0d340028e9d0d3628ac23d8294800b00040b18e348007009476d85731b0a00c4002854d0afe163c2c887c11c2e15640018275038d001e76d8ed91d3a1a6c167828e800b36140188ed9004a3b6c0008e35000a17dc3008603000e006470b800f009203ac13a800b0ae61a6c0e38539028100660008148800f36140008e3504a215640968e6a800b000471a85b30a8a1d4c2ac8d85000238d42d985450ea6385c76c80251db60014003400b82c63a72003c573145607040a9850307d1001634a80c08007000471a85411a2a1f52000ced90b82011c0008d85000a3a7400380f3001639ac16580031db6009476b825309a6086439d8f3504c202640478ec90eca3b5434f8387032243c2001c5c10ade1a6c00c8f3504c2000c04782210e821dd41c38191103d006634d8773070e06441d1400d8c161d442009096801700046c2800701e6001474e816f0882408416a82e31c9a0b1c76d4007800a3a74023856f1b9200e489c86891e6a393439d821d204a409c1658edb1cd600947f485e4800b00046c280470ade00146e4803922723cd439d821d204a0afc05e816f1cd6094c1668ed7004a3b6a002c0f10003011c2e0856f193a00c40028dc9009639ac128821d0e761d0c79a871b04c2001c0478095012e002c74e81b10e16009c06f800100d9002e02380310ade012c7358251043a1cec79a80990032170412e85df04c20254047800d000e1d043ba875d0ebe1e440028dc900823274165818b00163934083814702ae14ec1198e17163e09ec103875504463b1a0abce6b006215bc128821d0e821fc439d875f00821f640ab8ed7004a218c76d4157847e160470b82071d8d051e1748f1f02ad002e1658261012a002c003825d0d960a8415182ed0c1a051c13d41579cd600c42b78251043a1d043f881891db5012e0028dc9006217042b780911d3a012c15f82d505c608847268edb08021cea025c0051b92024474e8031008e17042b781571db6009476b87470e763cd43af825d04ea012c70b905f05d23c7c72682a7091e3b420abc0051b92024474e8441008200c402385c10fee0b3c39d8f3508020984726808f006e01d440f409185be0582002c031008e15bc89c8f350e761d1c002821d204a3b5c70b8251057e00947358f6f0d3900660188065008e170404882510ab209547358ed7004a3b6c0ab8dc922723cd439d87f7204a3a7415f82c90031055e0ab8181057e05820abc6950d3633bc74e40918062011c2e0856f043a050439d8f35227209846e4808f012200a404240918f964c3474e869f1da902360488e6a808f060c76d81851cd60b340ab83490b8215bc64e8107008e) (ReplayFast.packedGroup 6 0x2fc13e90fd0095013e558890908d20eaa011cab1121203a4563401ba07e03f40718aaa803316740758005003204cc09281a7033a1104177864e803300a42ce80eb000a036417383e8802b03ac002c01b002a008c1e180030b5a00940148005071a07941889051009e142400c404f80520f0c001800503ca414418882770482006201cc0250065008e00d8025002a008c019c02f001d008e00d80250002001421d84d10c860b341be8e868037008c1be801a804717ac42f80d9004600649784023803617ac42f8b7b002a00a413b8257019e09cc03c807f0286065457d80d5090a2e5414f808304d1006e00783110bd6217c06c801507fa00661e18003143628ac4968a24802b001400a80190036004421c8002803728740028003078612ec12992c6803308e43ea92ad07ba333400280290b7e13fc20980a5081a0a5c87c8f9300ba194a00ac005002a00a41e18003040a079200ac0d90bd600a413b800500021f541ee843b255a333427c84132362103400a801300463cc487c80cf0b220c0403984b11d0d00560008eed255a00a420982971f2600942b680290ca6003c19e801502a607042234015a55a0004792929321f2006c2088eec800b01b400a8005078600e431280331a92015415f82cd059e05dc6d88dbf020e0e0c02c878f0e8a00643c2804e80b300cc6a4896b000901560198d49000a01541f3874280ab00142ba83c300720882019c0151bd217dc00283c3007201546df82cf0065015602a837d1b6101566f1866b059a001454582d9057236a2019d02700b21d0429f83da802b03ac00280331baa09d4034806f00aa37ac49b86c91b620b3c0bb80151b7d01560378033011a09d40198dd500d200141e1803d00aa021c01283f680df001401983c300de0fe42dc878480df00cc6ea827500d201ec26340699b4601a412387ff06fa3522034c06f000900ce019800f006636c46f183611bce094c2564033883e00146a48575006607046d1859b1f6a01a43c28fa102ee190a046c0050786375401c80331a9245cc38e878f226101be8e283050e9500ce00280330aea0f0c01c806f1b620ce4198916a80df0014210806f01fe1e143df406f9bd6054c0028b5f0ba236fa019cde3006601b66f5800507860442019c153000a00cc6d881591a920b3426387ff0d9100ce002815300d200846a4896b0f1e1d1400280331bd2409c15c82471b7e36a400a8da280d31efc002cdc9092e37ac01a8dc9000600146f4856b1b7e0b3c10d87410fe228e42468de080c3489450e405f81b63cea02ec2010a3a017202cc69b0301013e10e80e71245013603a80211aad012e36b8ade806f06fc20b4031800200140184035806a00140008037092e00ac0ee8eb2806f3ac424b802a806b124c000402b917a0a4a002c001000600140158497006a00dc5144035806a125c16f8015104e28b2015c0010006001401a802b00960b7c1688ef91df60fec2b1859b092e3bf404880590b7615849068fb504ea124c17c805f1c9d012e0008003000a00ac02683f1092e012c514404d8002000c00280350512125c249848d0341011e02a806107f500ae1fa800f05be00aa01ac045145200d40238497023204ac1bd804d009e00ae1e390010682180417d802a809f011c01a8497008a28a408c837b071a0136107804b0e3e0184808816702da17fc22282b280970fec168871e808f00d4246826d09264bec5244037806e1c7a01ac49716be28a41c6871e802f1a647414005800600040028017092e00d4710804b1c4900d624b8005006a0b7c2544035806a011c025c6671451011e01a8497000a012c38f80468097093c1be8d94808f125c01a804708aa3652023c497006a07240778dea806b125c0028f051e0e011c72982d9006a02441de40479e0a15cc164821b0e821fc41d083c4806b3c1c742871f20fd005e0008017092e3bf200bc0010006005c023848d0c4a001477c8e1f1c9e3bec41385650b06124c77a83b90c163bdc34c8425135e0bf477387fd006a1ea43ec8de3233216f4162404785be00140838ef91c3e011c249876304bd011e2b2815302de07046c640178002189405c800580960e32001c0010006001400b804700970b7c2bc804502a20d1c092804b020e0e0c03480191e4e1d9a025c2df068e04942c686d10db2065c1cc404780060b7c246800501fe15e410787b920060d0417982fb105e00ae7a48591041e0b7c02c84b10c06133c17c88710ca1005e00080050006005c015812b024a164406380ff0af21ee4801834124ba28c47b782fb0c02180c0d584cf0cae1a340ae8493016500ae002800300560b5401b83ef0f720d14871848d0c061db40ba857d092614a201bc579200500ae001800501fe01142c88f49006e06ac0188311092600ac1bf4037820e0bcc01b831508b6042a015d0c50f71005e0008005000603fc8a6804524e204544c380170b46123434d802b0062110423681350356040c57f83ef09561c14545402b800a000c07f802b0063124c35d402b802e00148a68115024a01c200bc12b00060b5400280c70af2005c1a284930a5643140e8806e802f000c00282d5229a261c1a285d50af90016001837d01d6000c85c8005026e024416f876d002e0a0c0188235068e01140b68321020a00ac24b80a9015900c60018005053604da002c0032172))) (q (q (ReplayFast.packedGroup 6 0x10c01485b9018e0004020803b06a602840a786bd06e5000e00f8003021e00d43fc839d23de009a019c0330061009e00083fd004d00d602c804b0061008e02a82550045007e860801e804f00a40268084803f42fc01880330052021400f84e100620c440268035004e01643538381009e1e0405792be803f0164000820b018e007c02b80f70375015e0018457155500d602c84f9000600d422b8acc806b412436986d10002013c982844f1f2e052c01a404d809a11f402b404d8006013422b8ab8809b0174014804d0cde018a026c05700ba00c40268849079a02bc030831100ea22d44d08b6902022d5c1f180ed1759018e02b884300ae00c402688490c4602bc069806100ba082c188806300ca02dc158867d01d5019603a88a513ee0c6433d406383220e044d381f307b2292c36185fa80c3017402b8031000601d4014898d1666115c2e98b2b009a02bc03189f109ea07b42dc8b3100c20c640cd4061805213e403040638a0a42fa030c2871e190176860805680b30544018404b85be012a02bc00300520f82029c0531b8501566bc8d81085a35dc21884931af9014e21a843309263b02027c031009711c400080f9041601d47ef804b183e0aa4001804f02ca2bac1ce810e809f000407c820b01d6000c3cb810e809700047ef8c1f0236000c014804b1e4a00c417985bb0ac20d941558085009e1ee41348029010a014c001404f809e014e2309080809f008c2fc8d8104aa0204512404b800203ac15580eb21f2043c00140499b3a10d4440403f888200c2001c0750002003c1a382bf007e190c001403f80ea095c014808501be28a41f48a1b03ea00fc10581f7087e154425b85dd1e962874510847f143d00fe01485c90b3a000403a83fd0786000c06183e880770104091822706a500c60078001881e0002004c03d074900060048bc10002002603b806080030f0c0188009000100c603a90c100ee3f042248029006219bc1f2400180060002004c075007e0e9402983eb00ee06bc3708008806300c403b80010052015c07590f910c900c603a8404800300041e18497006100063df8000806b1ef41fe403380ea2d7a011c0331d5e3b0c218802280673a84757842d1d8500ae01e80f3133a0e9c1d783a48047124c75f401b821e001200cc0190afa0a2200cce1901d5005e7e78015a0ba0012004c4af00110036006914d0e0e18142658b7b1a660014014925d0a62408c86281d1061a02fc00a817900c500560ef845911ad003638390230016003492e802906ea43c4315400d8e0e3e6c1f9853103a63f3a005c02924ba022a004c4df0511001e92e850a800b00a401a8005002e002400a800b000e00ec0d9930d094e027404d400b802a02bc005800509c2008c0148311106a240a005c00509c2002401181fd1f321f443918017006a42c40728065000e0c4400284e1004620d428f801901d64b1c5558e1902fa2ad2003c00d000e1a6c0054009800a138402480230052243c00a80af156e1c0445180c9159a06cc0ea4005809e180c012802904ee002400280490e1e1a14438865300aa2af4273804a800b00240328005006a000c1e1804f004a00cc5624009800a013c012801b0622005c35d804f002a02bc014890f01ca1c8c3bf80eb156e07ec7c480090751005e00b80148037005400b804f006a0054002802500521aec1258a8d156e04ac4ba833307fe35ba00bc0290f95001602780250056017400b80050276005401d8367015e1bcc2fb80eb21f2006c279804a800b013c0128059006a03ac002809100ca001c005869904a23a0a00bc04f0052009402c80670276194c01a80030786095c0178007002e002a033c139002901760278025006a000c1e1860300520174032803300a9017601490c51212013c012802b002a02bc07287230efe2b7437790a315610166015826a80ab194c5218abe806b016402a90c5144900c601880351455015602a80010052013c47980eb1436001438080af051a010c35e80cf03de287a02cc0550002013c270802301d6286c00288350086033a02ac04f01d6001401488f3143602bc51486fb00aa0f0c0fd83b10f021c9407284a1004a00bc50e4055853a033a027c019005203ac002804f20763bfa027c0191e0a04f400c8f050052138421e843707820a340004049879203ac0248025005209dc027870f1d0621c4030404f800a009409981b71d15012600280250046147c18892c7012228c2011c02900461c0c0758635000a00940249031017d01260578703005209dc5588a25121205fc55f85ad0b5e28c456e82af06de0cd472b811d004d008e07580050046013c0248a25066a2b72024c029009202fa027c0231562497412b4049847a095a011c0050046056c5584023800a02bc0148023009228944848adf02fe1bd41d4804f0f0201ac0e2896f009704940134049800a02bc0148205004e064c0cc83a88047008c51282052339008e02a804b001311cc1b78025000a02bc0148059040a2b7c0118049001243e202cc027062e110c1c08781118e243a025c0550c0600a40258909121e0e04183404b80aa180c035804b20463fcc033404b86de01543018025000a00a413b8adf021a012c963802b034a089202ac005015e00640148e291dfe419406c86ed15ba2ac4512890902fe0cd41d887810e4a03949008e1d1d5e) (ReplayFast.packedGroup 5 0x175402d4013800e124c0094007800a002407f8003000e15e411c85ad00d61234020802502620072012c003000e08e42d68579091a010400480ff00d600140048003068e049400ec5010039001e0048003000e004c00a8be703ce035c01f804f068d001e00480ff0006001c0178014803b00340e640138102002600980010011003e0a6802c8007003c000801d1a66000c002401d801e0004002800324ba003c00280010016003401d80eb21f208a403c40038006118c55f4019801a012200bc00d03c100460089242801f0014007800308b22ae2007c005021e1c1c0048f4324ba003c2d785ad0f9214c40e983450c020eb417d8064801f00147148b7b021e08ac07540098012003a009c00f001700f40438051006a002c00b400d805600c40074009801a006a003c45f0003000400c8025000e004c00487030e0e1b3c2f4801d000a013c23f802704d201142468493010601642808eb701c2010a013c28b009900060048707000e0064013802500261c0c367800501ae2f9c8d084070002140444d84188033001c0048707000a04c402b8007068e001c0048707003100962f4801d260a017482040078bd204940948b290bd2007400487070e06001c012812500261b3c002812b00660cb420391a10a020574029402580121c0c09481250bd200740038b2907b9001e09280070066101c196401380121c0c36785e9003a004c0928399072e045c031812705b2019c02a842306d9004e2f4801d00260e94012800e802700242f4801d00261c0c027812f0731009600485e9003a0b7c012834305be1c0c1cc81a9072617a402e807500be02ac29e80fa804b0b7c00487031f3900262f48605003a002403d8125004a0c2c007402585be058c075806f0f2d00262f48605004a16bc2d6801d00fe002400780bb007208a40228fcf00c2074c0398531023e01f201cc5e90c0a007403f800900710206012802e80ff17a4302801d02aa01fc007803d07e605ac075848101b901fe2f48605004a03ac20586d480f72d7c004800e80f301e405a84351b1101e605a842f1f2501de3819065056d00c6220803080eb218406d405f90c2017a000c001083901ce430810880df0004053406d800206e2035c861048101a6000841480cf21843e14065800208ea031c86110710186430808880bb21842ad405990c2246202bc00105e1015643085b6809f21840dd404d80020cba025c0010385010e00088dc8083218446f403f90c223e201dc0010ca500d60008fa4806721842ae4031800202fa014c0010529009e000820c803f000447a4003920a000601f8035006201d41a38345006603d4001929d01d6)) (q (ReplayFast.packedGroup 3 0x2c0068009000a0c44003800124ba012c0084007800a00240928a29000e0c44007801f147e270469986fb016201a40f78a46800b00240108005002f004c000801a800b001c0f18005003a001c001801512a617fc00c400d800e000c00680370926005a011c023068e0022011c00524ba008c02580010299008e0038b7b00120094092834124ba000c00c85ff002a011c03b8071172a008a012c16f00110076001800d0905004e3838637000f001c0048013004a4312009c003001a08e43ea4007800e0014300800900060074009806d00b6122424e40258926020200ec00905aa0014300800302560d14009806d0e6e) (ReplayFast.packedGroup 0 0x290026000c0048023000a0cf400b80150b2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27856 : (runProg 6 (evenMask 217) (s27856,get4 s27856 0) p27856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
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
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s27856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),Z5168,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1873 38),Z6248,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u88 Z2892 88),Z7335,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z185,(R (R (R Z4276 u22 22) u36 36) u86 86),Z185,Z185⟩,⟨(R u88 Z1159 88),(R (R (R Z5330 u22 22) u36 36) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2121,Z6503,Z2121,Z2121⟩,⟨(R u127 Z3151 127),(R (R Z7668 u104 104) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4785 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,Z5560,Z1382,Z1382⟩,⟨Z2384,(R (R Z6647 u104 104) u118 118),Z2384,Z2384⟩,⟨(R u63 Z3274 63),(R (R Z7828 u104 104) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4978,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,Z5834,Z1516,Z1516⟩,⟨(R u49 Z2597 49),(R Z6837 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R (R Z5202 u22 22) u84 84) u86 86),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u38 Z1930 38),(R Z6287 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2958 113),(R Z7380 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4508 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1256 u17 17),(R (R Z5359 u22 22) u86 86),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2214,(R Z6544 u104 104),Z2214,Z2214⟩,⟨Z3198,Z7694,Z3198,Z3198⟩⟩,⟨⟨(R u74 Z496 74),(R Z4860 u36 36),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1402,(R Z5668 u36 36),Z1402,Z1402⟩,⟨Z2465,(R (R Z6682 u108 108) u118 118),Z2465,Z2465⟩,Z3378⟩,⟨⟨(R u74 Z704 74),(R Z5020 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5915,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2656,Z6922,Z2656,Z2656⟩,Z3684⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4080 u96 96),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z967 u84 84),(R (R Z5264 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2001,Z6410,Z2001,Z2001⟩,⟨(R u106 Z3008 106),(R Z7573 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4682,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u18 Z1290 18),(R (R (R Z5379 u22 22) u36 36) u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6572,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3235 63),(R Z7728 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4905 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5745 u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6715,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3493⟩,⟨⟨(R u15 Z730 15),(R (R Z5063 u36 36) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6004 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6987 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5308 u84 84) u124 124),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u38 Z2044 38),Z6455,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3075,(R Z7638 u108 108),Z3075,Z3075⟩⟩,⟨⟨Z366,Z4748,Z366,Z366⟩,⟨Z1327,(R (R (R Z5415 u22 22) u86 86) u124 124),Z1327,Z1327⟩,⟨Z2348,(R Z6612 u108 108),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R Z7764 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z590,(R (R Z4939 u22 22) u86 86),Z590,Z590⟩,⟨Z1492,(R Z5783 u36 36),Z1492,Z1492⟩,⟨Z2541,Z6783,Z2541,Z2541⟩,Z3564⟩,⟨⟨(R u79 Z751 79),(R (R Z5084 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,Z6068,Z1808,Z1808⟩,⟨(R u63 Z2821 63),(R Z7016 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z791 79),Z5183,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1913,Z6256,Z1913,Z1913⟩,⟨(R u49 Z2920 49),(R Z7341 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4294 u22 22) u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1181,(R (R Z5337 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6514 u108 108),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u127 Z3162 127),(R Z7672 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4795 u22 22) u86 86),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1389,Z5577,Z1389,Z1389⟩,⟨(R u106 Z2393 106),(R Z6655 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7832 u104 104) u118 118),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4991 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1532,Z5854,Z1532,Z1532⟩,⟨(R u49 Z2610 49),(R Z6846 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),Z934,Z934⟩,⟨(R u38 Z1934 38),Z6310,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2969,Z7392,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z238 65),(R Z4558 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1262,(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),Z1262,Z1262⟩,⟨(R Z2236 u108 108),(R Z6551 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3210,(R Z7712 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4877,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1406,Z5704,Z1406,Z1406⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6688 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3437⟩,⟨⟨(R u74 Z709 74),Z5033,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1627 u24 24),Z5980,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2670 u36 36),(R Z6964 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4106,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z974 18),(R (R Z5271 u36 36) u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2019,(R Z6423 u104 104),Z2019,Z2019⟩,⟨(R Z3013 u124 124),(R Z7583 u108 108),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4696,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1297 18),(R (R Z5394 u22 22) u86 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2318,(R Z6583 u108 108),Z2318,Z2318⟩,⟨(R u63 Z3242 63),(R Z7741 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4917,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R Z5763 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6724 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3500⟩,⟨⟨(R u15 Z735 15),(R Z5070 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1753 106),Z6016,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2743 113),(R Z6994 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3756⟩⟩,⟨⟨⟨Z155,(R Z4238 u84 84),Z155,Z155⟩,⟨Z1065,(R (R Z5312 u84 84) u124 124),Z1065,Z1065⟩,⟨(R Z2055 u36 36),(R Z6467 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3086,Z7642,Z3086,Z3086⟩⟩,⟨⟨(R Z378 u24 24),Z4754,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1341,(R Z5510 u96 96),Z1341,Z1341⟩,⟨(R u38 Z2356 38),Z6620,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3261 127),(R Z7799 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z599,(R (R Z4944 u22 22) u86 86),Z599,Z599⟩,⟨Z1496,(R (R Z5788 u36 36) u124 124),Z1496,Z1496⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6818,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3577⟩,⟨⟨(R u79 Z755 79),Z5110,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1814,Z6080,Z1814,Z1814⟩,⟨(R u127 Z2840 127),(R (R Z7020 u104 104) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5189,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),(R Z6266 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),Z7349,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4306 u22 22) u86 86) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5341 u22 22) u86 86) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2179 106),(R Z6527 u118 118),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3166 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4815 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R (R Z5606 u96 96) u124 124),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6664,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324⟩,⟨⟨Z671,(R Z5008 u96 96),Z671,Z671⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5858 u124 124),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2624 113),(R Z6866 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4034,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z940 u17 17),(R (R Z5236 u84 84) u96 96),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u38 Z1938 38),Z6328,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2987,Z7431,Z2987,Z2987⟩⟩,⟨⟨(R u38 Z262 38),(R Z4576 u36 36),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1273,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1273,Z1273⟩,⟨Z2241,Z6559,Z2241,Z2241⟩,⟨Z3222,(R (R Z7716 u104 104) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4889,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1410,(R (R (R Z5715 u36 36) u96 96) u124 124),Z1410,Z1410⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6696 u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3456⟩,⟨⟨(R u74 Z714 74),Z5044,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1631 u24 24),Z5988,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2694 u124 124),(R Z6975 u104 104),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4126 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z984 18),(R (R (R Z5275 u36 36) u84 84) u124 124),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2028 u104 104),(R Z6432 u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3037 63),(R Z7614 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4720,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1311 u10 10),(R (R Z5405 u22 22) u86 86),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2330,(R Z6595 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3249 127),(R Z7748 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z562,(R (R Z4926 u84 84) u96 96),Z562,Z562⟩,⟨Z1465,(R Z5775 u36 36),Z1465,Z1465⟩,⟨(R u113 Z2532 113),Z6768,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3521⟩,⟨⟨(R u79 Z743 79),(R (R Z5074 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),Z6038,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2755,(R Z6999 u118 118),Z2755,Z2755⟩,Z3761⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4258 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1074 u86 86),(R (R (R Z5316 u22 22) u86 86) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2105 u42 42),Z6482,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3094,Z7649,Z3094,Z3094⟩⟩,⟨⟨Z390,Z4767,Z390,Z390⟩,⟨Z1366,(R Z5538 u96 96),Z1366,Z1366⟩,⟨(R u38 Z2363 38),(R Z6631 u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3266 63),Z7812,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z608,(R (R Z4949 u22 22) u86 86),Z608,Z608⟩,⟨Z1501,(R Z5826 u124 124),Z1501,Z1501⟩,⟨(R u49 Z2549 49),(R Z6824 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3595⟩,⟨⟨(R u15 Z761 15),(R (R Z5138 u36 36) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1848,Z6087,Z1848,Z1848⟩,⟨(R u127 Z2849 127),Z7031,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R (R Z5196 u22 22) u84 84) u86 86),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R u38 Z1926 38),Z6278,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2952 113),(R Z7357 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4428 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1236,Z1236⟩,⟨(R (R u106 Z2183 106) u108 108),Z6539,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3194,(R Z7685 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R Z4838 u96 96),(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1398,(R Z5630 u124 124),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6674 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3352⟩,⟨⟨(R Z696 u10 10),(R Z5015 u36 36),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5865,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2635 113),(R (R Z6876 u108 108) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4060 u22 22) u86 86),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z963,(R (R Z5248 u36 36) u84 84),Z963,Z963⟩,⟨(R u38 Z1942 38),(R Z6344 u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2991 u42 42),(R Z7470 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z294 u86 86),Z4636,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1285,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1285,Z1285⟩,⟨Z2261,(R Z6564 u118 118),Z2261,Z2261⟩,⟨(R Z3227 u118 118),(R Z7724 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z518 15),Z4893,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1414,(R Z5728 u96 96),Z1414,Z1414⟩,⟨(R u49 Z2514 49),(R Z6704 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3467⟩,⟨⟨Z721,(R (R (R Z5057 u22 22) u84 84) u86 86),Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5996,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6980 u118 118),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4172,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,(R Z5302 u84 84),Z1038,Z1038⟩,⟨(R u38 Z2034 38),Z6448,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3062 127),(R Z7626 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4740 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u74 Z1320 74),(R (R Z5409 u22 22) u86 86),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2343,(R Z6604 u104 104),Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R (R Z7752 u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z585,(R (R Z4935 u84 84) u124 124),Z585,Z585⟩,⟨Z1480,(R Z5779 u36 36),Z1480,Z1480⟩,⟨(R u113 Z2536 113),Z6776,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3542⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1797,Z6060,Z1797,Z1797⟩,⟨(R u63 Z2808 63),(R Z7011 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3765⟩⟩,⟨⟨⟨Z176,(R (R (R Z4270 u22 22) u86 86) u96 96),Z176,Z176⟩,⟨(R Z1153 u24 24),(R (R Z5326 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2112 106),Z6492,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3124,(R Z7660 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z401 u104 104),(R Z4778 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1375,(R Z5545 u36 36),Z1375,Z1375⟩,⟨(R u106 Z2375 106),(R Z6639 u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3270 63),(R (R Z7824 u104 104) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4968 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1507,(R Z5830 u124 124),Z1507,Z1507⟩,⟨(R u113 Z2570 113),(R Z6832 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3614⟩,⟨⟨(R u15 Z765 15),(R Z5153 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6095 u118 118),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2871,Z7296,Z2871,Z2871⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z5170 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,Z6252,Z1897,Z1897⟩,⟨(R u88 Z2903 88),(R Z7336 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4282 u22 22) u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z5332 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,Z6504,Z2135,Z2135⟩,⟨(R u127 Z3152 127),(R Z7669 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1383,Z5562,Z1383,Z1383⟩,⟨(R u106 Z2386 106),(R (R Z6648 u104 104) u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3292 127),(R Z7829 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4980 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,(R Z5835 u124 124),Z1519,Z1519⟩,⟨(R u49 Z2598 49),Z6840,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z5203 u22 22) u84 84) u86 86),Z917,Z917⟩,⟨(R u38 Z1931 38),(R Z6288 u118 118),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2961,(R (R Z7381 u104 104) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z232 65),Z4510,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1257 u17 17),(R (R Z5360 u22 22) u86 86),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2229,Z6546,Z2229,Z2229⟩,⟨Z3199,(R Z7695 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u74 Z497 74),(R Z4863 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1403,(R Z5669 u36 36),Z1403,Z1403⟩,⟨Z2477,(R (R Z6683 u108 108) u118 118),Z2477,Z2477⟩,Z3395⟩,⟨⟨Z705,Z5030,Z705,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5947 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,(R Z6925 u104 104),Z2658,Z2658⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4084 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R (R (R Z5266 u84 84) u96 96) u124 124),Z969,Z969⟩,⟨Z2002,Z6412,Z2002,Z2002⟩,⟨Z3009,Z7575,Z3009,Z3009⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4688 u124 124),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1292,(R (R (R (R Z5380 u22 22) u36 36) u86 86) u124 124),Z1292,Z1292⟩,⟨Z2295,(R Z6575 u104 104),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R Z7730 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4909,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5747 u96 96),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u113 Z2525 113),Z6719,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3495⟩,⟨⟨(R u15 Z731 15),(R Z5067 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z6008,Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z6988,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3738⟩⟩,⟨⟨⟨Z139,(R (R Z4212 u84 84) u96 96),Z139,Z139⟩,⟨(R Z1049 u17 17),(R Z5309 u84 84),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u38 Z2045 38),Z6456,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3083,Z7639,Z3083,Z3083⟩⟩,⟨⟨Z375,(R Z4749 u124 124),Z375,Z375⟩,⟨(R u74 Z1330 74),(R (R Z5416 u22 22) u86 86),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R u38 Z2350 38),Z6615,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3258 127),(R Z7766 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z591 u10 10),(R (R Z4940 u22 22) u86 86),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1493,(R (R Z5784 u36 36) u124 124),Z1493,Z1493⟩,⟨(R u49 Z2542 49),(R Z6786 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3572⟩,⟨⟨(R u79 Z752 79),(R (R Z5085 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,(R Z6075 u104 104),Z1809,Z1809⟩,⟨(R u63 Z2826 63),(R (R Z7017 u104 104) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z793 79),(R Z5185 u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1917,Z6260,Z1917,Z1917⟩,⟨(R u49 Z2921 49),Z7343,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4298 u22 22) u86 86),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1218 88),(R (R (R Z5338 u22 22) u86 86) u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2170 106),(R Z6516 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3163 127),(R Z7673 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4796 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z5583,Z1390,Z1390⟩,⟨(R Z2398 u102 102),Z6659,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3317,(R (R Z7844 u108 108) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z5001,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1533,(R Z5855 u124 124),Z1533,Z1533⟩,⟨(R u113 Z2621 113),(R Z6861 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3911 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R (R (R Z5207 u22 22) u84 84) u86 86),Z935,Z935⟩,⟨(R u38 Z1935 38),Z6312,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2976,(R Z7395 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z239 65),(R Z4560 u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1264,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1264,Z1264⟩,⟨(R Z2237 u108 108),(R Z6552 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3213,(R (R Z7713 u104 104) u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4878,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨Z1407,(R (R Z5709 u36 36) u96 96),Z1407,Z1407⟩,⟨(R (R Z2502 u104 104) u108 108),Z6691,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3451⟩,⟨⟨(R u74 Z710 74),(R Z5034 u124 124),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1628 u24 24),Z5982,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2671 u36 36),Z6971,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z978,(R (R Z5272 u36 36) u84 84),Z978,Z978⟩,⟨(R Z2024 u104 104),(R Z6424 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3018,Z7587,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),Z4708,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1299 18),(R (R (R Z5395 u22 22) u86 86) u124 124),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2319,(R Z6584 u108 108),Z2319,Z2319⟩,⟨(R u63 Z3244 63),(R Z7743 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4920,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,(R Z5764 u36 36),Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6728,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3505⟩,⟨⟨(R u15 Z737 15),(R (R Z5071 u84 84) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1761 u102 102),(R Z6023 u118 118),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2744 113),(R Z6996 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3758⟩⟩,⟨⟨⟨Z158,(R Z4240 u84 84),Z158,Z158⟩,⟨(R Z1070 u86 86),(R (R Z5313 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,⟨Z3087,(R Z7645 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R Z379 u24 24),Z4756,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1343,(R Z5519 u124 124),Z1343,Z1343⟩,⟨(R u38 Z2357 38),(R Z6623 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3263 127),(R Z7800 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4946 u22 22) u86 86),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1497,Z5823,Z1497,Z1497⟩,⟨(R u49 Z2546 49),Z6819,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3585⟩,⟨⟨(R u79 Z757 79),Z5111,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1815,(R Z6082 u108 108),Z1815,Z1815⟩,⟨(R u127 Z2841 127),(R Z7021 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),(R Z6268 u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),Z7350,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4308 u22 22) u86 86) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R Z5342 u22 22) u36 36) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6532,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3175,(R Z7681 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z452 65),Z4825,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R (R Z5615 u36 36) u124 124),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6667 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325⟩,⟨⟨(R Z692 u10 10),(R (R Z5010 u96 96) u124 124),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5859,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2632 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4036,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z941 u17 17),(R (R Z5237 u36 36) u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u38 Z1939 38),(R Z6330 u108 108),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2988 u42 42),Z7441,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4584 u36 36) u124 124),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1274,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1274,Z1274⟩,⟨Z2248,Z6560,Z2248,Z2248⟩,⟨(R Z3224 u118 118),(R Z7717 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4890,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1411,(R (R Z5716 u36 36) u96 96),Z1411,Z1411⟩,⟨(R u49 Z2509 49),Z6699,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3458⟩,⟨⟨(R u74 Z715 74),Z5051,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5990,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6977 u108 108),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z985 18),(R Z5288 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2029,Z6436,Z2029,Z2029⟩,⟨(R u127 Z3056 127),(R Z7615 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4735 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1315,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1315,Z1315⟩,⟨Z2338,(R Z6596 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R (R Z7749 u104 104) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z565,(R (R Z4927 u36 36) u84 84),Z565,Z565⟩,⟨Z1470,(R Z5776 u36 36),Z1470,Z1470⟩,⟨(R u113 Z2533 113),(R Z6772 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3525⟩,⟨⟨(R u79 Z744 79),(R (R Z5075 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),Z6040,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u38 Z2767 38),Z7000,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3762⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4259 u22 22) u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1075,(R (R (R Z5317 u22 22) u36 36) u86 86),Z1075,Z1075⟩,⟨(R Z2107 u42 42),(R Z6487 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3095,(R Z7650 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1369,(R (R Z5540 u96 96) u124 124),Z1369,Z1369⟩,⟨Z2364,(R (R Z6634 u104 104) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R Z7813 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4950 u22 22) u86 86) u124 124),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1503,Z5827,Z1503,Z1503⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6826,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3598⟩,⟨⟨(R u15 Z762 15),(R Z5144 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1854,Z6088,Z1854,Z1854⟩,⟨(R u127 Z2850 127),(R Z7032 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R u38 Z1927 38),Z6280,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2953 113),(R Z7360 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4454,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1241,(R (R Z5351 u22 22) u86 86),Z1241,Z1241⟩,⟨Z2189,Z6540,Z2189,Z2189⟩,⟨Z3195,(R Z7687 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u74 Z491 74),Z4848,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1399,Z5640,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6675 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3357⟩,⟨⟨(R Z697 u10 10),(R Z5016 u36 36),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5868 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z6878,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4068,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z5254 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1943 38),Z6402,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u106 Z2997 106),(R Z7471 u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z295 u102 102),Z4638,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1286,(R (R (R Z5376 u22 22) u36 36) u86 86),Z1286,Z1286⟩,⟨(R (R Z2263 u36 36) u42 42),Z6566,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3228 u118 118),(R (R Z7725 u108 108) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4899 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1418,(R Z5729 u96 96),Z1418,Z1418⟩,⟨(R u49 Z2515 49),Z6708,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3488⟩,⟨⟨(R u15 Z726 15),(R Z5059 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5999,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2699 u84 84) u124 124),Z6981,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4176,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z5303 u84 84),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2038,Z6450,Z2038,Z2038⟩,⟨(R u127 Z3063 127),Z7633,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4743,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1321,(R (R Z5412 u22 22) u86 86),Z1321,Z1321⟩,⟨Z2344,Z6608,Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R Z7753 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4936 u84 84),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1481,(R Z5780 u36 36),Z1481,Z1481⟩,⟨(R u113 Z2537 113),(R Z6777 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3543⟩,⟨⟨(R u79 Z748 79),(R (R Z5080 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1798,Z6062,Z1798,Z1798⟩,⟨(R u63 Z2811 63),Z7012,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3767⟩⟩,⟨⟨⟨Z178,(R (R (R Z4271 u22 22) u86 86) u96 96),Z178,Z178⟩,⟨(R Z1154 u24 24),(R (R Z5327 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2113 106),Z6494,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3127 63),(R Z7662 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,(R Z4780 u84 84),Z406,Z406⟩,⟨Z1376,(R Z5547 u36 36),Z1376,Z1376⟩,⟨Z2377,(R Z6640 u104 104),Z2377,Z2377⟩,⟨(R u63 Z3271 63),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4973,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z5831,Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z6834 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3615⟩,⟨⟨(R u15 Z766 15),(R (R Z5155 u36 36) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6096 u118 118),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2881 u24 24),Z7321,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z5178,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,Z6254,Z1911,Z1911⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7338 u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z189,(R (R Z4290 u22 22) u86 86),Z189,Z189⟩,⟨(R u88 Z1162 88),(R (R Z5334 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2167 106),(R Z6507 u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3153 127),(R Z7670 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1387,Z5573,Z1387,Z1387⟩,⟨(R u106 Z2387 106),(R Z6651 u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3293 127),(R (R Z7830 u104 104) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4983,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1522 u22 22),(R Z5837 u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2606 49),(R Z6841 u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R (R (R Z5204 u22 22) u84 84) u86 86),Z922,Z922⟩,⟨(R u38 Z1932 38),Z6292,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2965,(R Z7382 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4548 u96 96) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1259 u17 17),(R (R (R Z5361 u22 22) u86 86) u124 124),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2230,Z6547,Z2230,Z2230⟩,⟨Z3200,(R Z7698 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R Z4864 u36 36),(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1404,Z5683,Z1404,Z1404⟩,⟨Z2478,(R (R Z6684 u108 108) u118 118),Z2478,Z2478⟩,Z3397⟩,⟨⟨Z706,Z5031,Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5956,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,Z6929,Z2665,Z2665⟩,Z3688⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4098,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u18 Z972 18),(R (R Z5267 u84 84) u96 96),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2015,Z6416,Z2015,Z2015⟩,⟨(R u106 Z3010 106),Z7577,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z300,Z4692,Z300,Z300⟩,⟨(R u18 Z1293 18),(R (R (R Z5381 u22 22) u36 36) u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2300,(R Z6576 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3239 63),Z7731,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4910 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5748 u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2526 113),Z6721,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3496⟩,⟨⟨(R u15 Z732 15),(R Z5068 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6011 u108 108),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2738 113),(R Z6990 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R (R Z4214 u36 36) u84 84),Z141,Z141⟩,⟨Z1063,(R (R Z5310 u84 84) u124 124),Z1063,Z1063⟩,⟨(R u38 Z2046 38),Z6460,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3084,Z7640,Z3084,Z3084⟩⟩,⟨⟨(R Z376 u24 24),(R Z4751 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u74 Z1333 74),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2351,Z6616,Z2351,Z2351⟩,⟨(R u127 Z3259 127),(R Z7768 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u74 Z593 74),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1494,(R Z5785 u36 36),Z1494,Z1494⟩,⟨(R u49 Z2543 49),Z6808,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3574⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5086 u22 22) u86 86) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,(R Z6076 u104 104),Z1812,Z1812⟩,⟨(R u127 Z2834 127),(R Z7018 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z810 u96 96),Z5186,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1918 u102 102),Z6262,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2930 49),(R Z7346 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4300 u22 22) u86 86),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5339 u22 22) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6519,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u127 Z3164 127),(R Z7678 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5598 u36 36) u96 96),Z1392,Z1392⟩,⟨Z2401,Z6660,Z2401,Z2401⟩,⟨Z3318,(R Z7849 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5002 u36 36) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,Z5856,Z1536,Z1536⟩,⟨(R u113 Z2622 113),(R (R Z6864 u104 104) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3639⟩⟩,⟨⟨⟨Z35,(R (R Z3986 u22 22) u86 86),Z35,Z35⟩,⟨(R Z938 u17 17),(R (R Z5225 u36 36) u84 84),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u38 Z1936 38),Z6316,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2978,(R Z7427 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z244,(R Z4568 u36 36),Z244,Z244⟩,⟨Z1265,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1265,Z1265⟩,⟨(R Z2238 u108 108),Z6555,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3216,(R Z7714 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u74 Z502 74),Z4879,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1408,(R (R Z5712 u36 36) u96 96),Z1408,Z1408⟩,⟨(R Z2503 u108 108),Z6692,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3452⟩,⟨⟨Z711,Z5042,Z711,Z711⟩,⟨Z1629,Z5984,Z1629,Z1629⟩,⟨Z2679,Z6972,Z2679,Z2679⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4116 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z979,(R (R Z5273 u36 36) u84 84),Z979,Z979⟩,⟨(R Z2025 u104 104),Z6428,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),(R Z7590 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4710,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u18 Z1303 18),(R (R Z5396 u22 22) u86 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2326,Z6588,Z2326,Z2326⟩,⟨(R u63 Z3247 63),Z7745,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1455,(R Z5765 u36 36),Z1455,Z1455⟩,⟨(R u113 Z2530 113),(R Z6729 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3517⟩,⟨⟨(R u15 Z741 15),(R Z5072 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,(R Z6024 u118 118),Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z6997,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3759⟩⟩,⟨⟨⟨Z162,(R (R Z4248 u84 84) u124 124),Z162,Z162⟩,⟨(R Z1071 u86 86),(R (R Z5314 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2096,(R Z6474 u108 108),Z2096,Z2096⟩,⟨Z3091,(R Z7647 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z382 88),(R Z4757 u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1345,Z5531,Z1345,Z1345⟩,⟨Z2358,(R Z6624 u118 118),Z2358,Z2358⟩,⟨Z3264,(R (R Z7801 u104 104) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4947 u22 22) u86 86),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1499,Z5824,Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6821,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3589⟩,⟨⟨(R u15 Z759 15),Z5114,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R Z6083 u108 108),Z1817,Z1817⟩,⟨(R u127 Z2846 127),(R Z7027 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z878 18),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1923,Z6272,Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R Z7351 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4310 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5348 u22 22) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6536,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3177,Z7682,Z3177,Z3177⟩⟩,⟨⟨(R u74 Z486 74),(R Z4827 u96 96),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1396,Z5627,Z1396,Z1396⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6668 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3326⟩,⟨⟨(R Z694 u10 10),(R Z5011 u96 96),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1549 u96 96),(R Z5860 u124 124),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2633 113),(R Z6868 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4056 u84 84),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z960,(R (R Z5245 u84 84) u124 124),Z960,Z960⟩,⟨(R u38 Z1940 38),(R Z6332 u108 108),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2989 u42 42),(R Z7446 u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z275,(R Z4586 u36 36),Z275,Z275⟩,⟨Z1282,(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),Z1282,Z1282⟩,⟨Z2249,(R Z6562 u118 118),Z2249,Z2249⟩,⟨(R Z3225 u118 118),(R Z7718 u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u74 Z506 74),Z4891,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1412,(R Z5726 u96 96),Z1412,Z1412⟩,⟨(R u49 Z2510 49),Z6700,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3460⟩,⟨⟨(R u74 Z716 74),(R Z5052 u124 124),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5991,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2696 u84 84),Z6978,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4146 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z986 18),(R Z5299 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u38 Z2032 38),(R Z6443 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3057 127),(R (R Z7616 u104 104) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4737,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u74 Z1317 74),(R (R Z5407 u22 22) u86 86),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2339,Z6600,Z2339,Z2339⟩,⟨(R u127 Z3251 127),(R Z7750 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z573,(R Z4931 u84 84),Z573,Z573⟩,⟨Z1478,(R (R Z5777 u36 36) u124 124),Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R Z6774 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨(R u79 Z745 79),(R (R Z5076 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),Z6054,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2775 u22 22),(R Z7002 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3763⟩⟩,⟨⟨⟨Z172,(R (R Z4262 u22 22) u86 86),Z172,Z172⟩,⟨Z1129,(R (R Z5323 u22 22) u86 86),Z1129,Z1129⟩,⟨(R Z2108 u42 42),(R Z6488 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3096,(R Z7653 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4774 u36 36) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1370,(R Z5541 u96 96),Z1370,Z1370⟩,⟨(R u38 Z2368 38),(R (R Z6635 u104 104) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3268 63),(R (R Z7818 u104 104) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,(R (R Z4951 u22 22) u86 86),Z618,Z618⟩,⟨Z1504,Z5828,Z1504,Z1504⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6827 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3602⟩,⟨⟨(R u15 Z763 15),(R (R Z5146 u96 96) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1860,Z6091,Z1860,Z1860⟩,⟨(R u127 Z2852 127),(R Z7034 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u38 Z1928 38),Z6283,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2955 113),(R Z7363 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4464 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1242,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1242,Z1242⟩,⟨Z2191,(R Z6541 u104 104),Z2191,Z2191⟩,⟨Z3196,(R Z7690 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R (R Z4857 u96 96) u124 124),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1400,Z5643,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6676 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3359⟩,⟨⟨(R u74 Z702 74),(R Z5017 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5869 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R Z6881 u118 118),Z2647,Z2647⟩,Z3680⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4072,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z965 u84 84),(R Z5257 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1944 38),Z6404,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2998,(R (R Z7472 u104 104) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4678,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1287,(R (R (R Z5377 u22 22) u36 36) u86 86),Z1287,Z1287⟩,⟨(R (R Z2264 u36 36) u42 42),Z6567,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3229 u118 118),(R Z7726 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4901 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1423,(R (R Z5730 u96 96) u124 124),Z1423,Z1423⟩,⟨(R u49 Z2516 49),(R Z6711 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3489⟩,⟨⟨(R u15 Z727 15),(R Z5061 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6000,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6982,Z2700,Z2700⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4186,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z5306 u84 84),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2039,Z6452,Z2039,Z2039⟩,⟨(R Z3068 u124 124),Z7635,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4745,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u74 Z1324 74),(R (R (R Z5413 u22 22) u86 86) u124 124),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2345,(R Z6610 u108 108),Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R Z7759 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z588 u10 10),(R (R Z4937 u22 22) u86 86),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1483,(R (R Z5781 u36 36) u124 124),Z1483,Z1483⟩,⟨(R u113 Z2538 113),Z6781,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3553⟩,⟨⟨(R u79 Z749 79),(R (R Z5082 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1799,Z6063,Z1799,Z1799⟩,⟨(R u63 Z2814 63),Z7013,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩⟩,⟨⟨⟨Z180,(R (R (R Z4272 u22 22) u86 86) u96 96),Z180,Z180⟩,⟨(R u88 Z1156 88),(R (R Z5328 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2115 106),Z6496,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3128 63),(R Z7665 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4782 u84 84) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1377,(R Z5548 u36 36),Z1377,Z1377⟩,⟨(R u106 Z2380 106),(R Z6643 u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3272 63),(R (R Z7826 u104 104) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4975,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,Z5832,Z1512,Z1512⟩,⟨(R (R Z2593 u82 82) u118 118),Z6835,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3616⟩,⟨⟨(R u15 Z767 15),Z5166,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6100,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2883 u24 24),Z7332,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z789 79),Z5179,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1912,Z6255,Z1912,Z1912⟩,⟨Z2912,Z7340,Z2912,Z2912⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4292 u22 22) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1171,(R (R Z5336 u22 22) u86 86),Z1171,Z1171⟩,⟨(R u106 Z2168 106),Z6512,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3154 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4791 u22 22) u86 86),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1388,Z5576,Z1388,Z1388⟩,⟨Z2390,(R Z6654 u108 108),Z2390,Z2390⟩,⟨(R u127 Z3298 127),(R Z7831 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4989 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1525 u22 22),Z5853,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2608 49),(R Z6843 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,(R (R (R Z5205 u22 22) u84 84) u86 86),Z924,Z924⟩,⟨(R u38 Z1933 38),Z6304,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2966,(R Z7389 u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z237 65),(R Z4550 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1260 u17 17),(R (R Z5362 u22 22) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2235,Z6548,Z2235,Z2235⟩,⟨Z3201,(R Z7707 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u74 Z499 74),(R Z4865 u36 36),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1405,Z5694,Z1405,Z1405⟩,⟨Z2479,(R Z6686 u108 108),Z2479,Z2479⟩,Z3434⟩,⟨⟨(R u74 Z708 74),Z5032,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5968,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6930 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3694⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,⟨(R u18 Z973 18),(R (R Z5269 u36 36) u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2016,Z6420,Z2016,Z2016⟩,⟨(R u106 Z3011 106),(R Z7581 u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4694,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1295,(R (R Z5393 u22 22) u86 86),Z1295,Z1295⟩,⟨Z2312,Z6580,Z2312,Z2312⟩,⟨(R u63 Z3241 63),(R Z7734 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4911 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R Z5749 u96 96),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2527 113),Z6723,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3498⟩,⟨⟨(R u15 Z734 15),(R Z5069 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 Z1752 106),(R Z6012 u108 108),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2739 113),Z6993,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3745⟩⟩,⟨⟨⟨Z149,(R (R Z4216 u36 36) u84 84),Z149,Z149⟩,⟨Z1064,(R Z5311 u84 84),Z1064,Z1064⟩,⟨Z2050,Z6464,Z2050,Z2050⟩,⟨Z3085,(R Z7641 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4752 u22 22) u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1336 u82 82),Z5499,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2352,Z6619,Z2352,Z2352⟩,⟨(R u127 Z3260 127),(R (R Z7798 u104 104) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u74 Z594 74),(R (R (R Z4942 u22 22) u36 36) u86 86),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1495,(R (R Z5786 u36 36) u124 124),Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R Z6811 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨(R u79 Z754 79),(R (R Z5087 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,Z6079,Z1813,Z1813⟩,⟨(R u127 Z2837 127),(R Z7019 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3861,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5188 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),Z6264,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),(R Z7348 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z194,(R (R Z4302 u22 22) u86 86),Z194,Z194⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5340 u22 22) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6522,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u127 Z3165 127),(R Z7679 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4798 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R Z5600 u96 96),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6663,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,(R Z7852 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z669,(R Z5004 u96 96),Z669,Z669⟩,⟨Z1545,Z5857,Z1545,Z1545⟩,⟨(R u113 Z2623 113),(R Z6865 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4018,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z939 u17 17),(R Z5231 u84 84),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u38 Z1937 38),Z6319,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2986 u42 42),(R Z7429 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z247,(R Z4574 u36 36),Z247,Z247⟩,⟨Z1268,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1268,Z1268⟩,⟨(R Z2240 u108 108),Z6556,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3219,(R Z7715 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R Z4881 u124 124),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1409,(R (R Z5714 u36 36) u96 96),Z1409,Z1409⟩,⟨(R Z2504 u104 104),(R Z6695 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3455⟩,⟨⟨Z712,Z5043,Z712,Z712⟩,⟨(R Z1630 u24 24),Z5986,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2685,Z6974,Z2685,Z2685⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4122 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,(R (R Z5274 u36 36) u84 84),Z980,Z980⟩,⟨(R Z2027 u104 104),(R Z6430 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),(R (R Z7613 u104 104) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4716 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 Z1306 18),(R (R Z5404 u22 22) u86 86),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2329,Z6591,Z2329,Z2329⟩,⟨(R u127 Z3248 127),(R Z7746 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4924 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1456,(R Z5774 u36 36),Z1456,Z1456⟩,⟨(R u113 Z2531 113),Z6767,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3519⟩,⟨⟨(R u79 Z742 79),(R (R Z5073 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),Z6028,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2750 u118 118),Z6998,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3760⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4254 u22 22) u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1072 u86 86),(R (R Z5315 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2104 u42 42),(R Z6476 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3093,Z7648,Z3093,Z3093⟩⟩,⟨⟨(R u88 Z385 88),Z4762,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1364,(R (R Z5532 u36 36) u96 96),Z1364,Z1364⟩,⟨(R u38 Z2362 38),Z6628,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3265 63),(R (R Z7810 u108 108) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4948 u22 22) u86 86),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1500,Z5825,Z1500,Z1500⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6822 u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3591⟩,⟨⟨(R u15 Z760 15),Z5134,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1847,(R Z6084 u108 108),Z1847,Z1847⟩,⟨(R u127 Z2847 127),(R (R Z7029 u108 108) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z879 18),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u38 Z1925 38),(R Z6276 u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2947 113),(R Z7355 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4408,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,(R (R Z5349 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6538,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3184,(R Z7683 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z488 74),(R Z4836 u124 124),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1397,Z5628,Z1397,Z1397⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6672,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3328⟩,⟨⟨Z695,(R Z5013 u36 36),Z695,Z695⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5864 u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2634 113),(R Z6875 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4058 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R (R Z5247 u84 84) u96 96),Z961,Z961⟩,⟨(R u38 Z1941 38),Z6336,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2990 u42 42),(R (R Z7469 u104 104) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z284,Z4634,Z284,Z284⟩,⟨Z1283,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1283,Z1283⟩,⟨Z2252,(R Z6563 u118 118),Z2252,Z2252⟩,⟨Z3226,(R Z7723 u108 108),Z3226,Z3226⟩⟩,⟨⟨Z512,(R Z4892 u124 124),Z512,Z512⟩,⟨Z1413,(R Z5727 u96 96),Z1413,Z1413⟩,⟨(R u49 Z2511 49),(R Z6703 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3465⟩,⟨⟨Z717,(R Z5054 u124 124),Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5992,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2697 u84 84) u124 124),Z6979,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4168,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,(R (R Z5301 u84 84) u124 124),Z1023,Z1023⟩,⟨(R u38 Z2033 38),(R Z6444 u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3061 127),(R Z7617 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4738,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1318,(R (R Z5408 u22 22) u86 86),Z1318,Z1318⟩,⟨Z2342,(R Z6603 u104 104),Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R Z7751 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z582,(R Z4933 u84 84),Z582,Z582⟩,⟨Z1479,(R Z5778 u36 36),Z1479,Z1479⟩,⟨(R u113 Z2535 113),Z6775,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3540⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1796,Z6056,Z1796,Z1796⟩,⟨Z2806,(R Z7009 u104 104),Z2806,Z2806⟩,Z3764⟩⟩,⟨⟨⟨Z174,(R (R Z4266 u22 22) u86 86),Z174,Z174⟩,⟨Z1142,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1142,Z1142⟩,⟨(R u106 Z2110 106),Z6490,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3097,(R Z7655 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u88 Z396 88),(R Z4776 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1371,(R Z5543 u36 36),Z1371,Z1371⟩,⟨(R Z2371 u42 42),(R (R Z6636 u104 104) u108 108),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3269 63),(R (R Z7823 u104 104) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4966,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1506,Z5829,Z1506,Z1506⟩,⟨(R u113 Z2569 113),Z6829,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3613⟩,⟨⟨(R u15 Z764 15),(R Z5152 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6092,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2859,(R Z7036 u118 118),Z2859,Z2859⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u38 Z1929 38),(R Z6286 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2956 113),(R (R Z7378 u104 104) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4470 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1247,(R (R (R Z5353 u22 22) u36 36) u86 86),Z1247,Z1247⟩,⟨Z2212,(R Z6543 u104 104),Z2212,Z2212⟩,⟨Z3197,(R Z7692 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R Z4858 u96 96),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1401,(R Z5659 u96 96),Z1401,Z1401⟩,⟨Z2454,(R Z6680 u108 108),Z2454,Z2454⟩,Z3372⟩,⟨⟨(R u74 Z703 74),(R (R Z5019 u36 36) u124 124),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5902,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,Z6920,Z2652,Z2652⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4076,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5258 u36 36) u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z6408,Z1977,Z1977⟩,⟨(R u106 Z3001 106),Z7567,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4680,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1288,(R (R (R Z5378 u22 22) u36 36) u86 86),Z1288,Z1288⟩,⟨(R (R Z2266 u36 36) u42 42),Z6568,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3233 63),Z7727,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4904 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5738 u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u49 Z2518 49),(R Z6712 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3491⟩,⟨⟨(R u15 Z728 15),(R (R Z5062 u84 84) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6003 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6985 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4188,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5307 u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2040,Z6454,Z2040,Z2040⟩,⟨Z3074,(R Z7636 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z353,Z4747,Z353,Z353⟩,⟨(R u74 Z1326 74),(R (R Z5414 u22 22) u86 86),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2347,(R Z6611 u108 108),Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R (R Z7761 u108 108) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z589 u10 10),(R (R Z4938 u22 22) u86 86),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1490,(R Z5782 u36 36),Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6782,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3557⟩,⟨⟨(R u79 Z750 79),(R (R Z5083 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1800,Z6064,Z1800,Z1800⟩,⟨(R u63 Z2815 63),(R Z7014 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩⟩,⟨⟨⟨Z182,(R (R (R Z4274 u22 22) u36 36) u86 86),Z182,Z182⟩,⟨(R u88 Z1158 88),(R (R (R Z5329 u22 22) u86 86) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2116 106),Z6500,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3140 63),(R Z7667 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4783 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,(R Z5550 u36 36),Z1381,Z1381⟩,⟨(R u106 Z2381 106),(R Z6644 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3273 63),(R Z7827 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4977 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,(R Z5833 u124 124),Z1513,Z1513⟩,⟨Z2594,Z6836,Z2594,Z2594⟩,Z3617⟩,⟨⟨(R u15 Z768 15),Z5167,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z6244,Z1871,Z1871⟩,⟨(R Z2884 u24 24),Z7333,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27856 ok27856)
