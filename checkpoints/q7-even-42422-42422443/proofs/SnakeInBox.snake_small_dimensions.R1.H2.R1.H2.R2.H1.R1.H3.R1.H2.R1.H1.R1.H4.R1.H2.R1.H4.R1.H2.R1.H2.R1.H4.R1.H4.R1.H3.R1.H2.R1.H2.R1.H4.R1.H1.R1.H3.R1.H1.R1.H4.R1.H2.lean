import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s21828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971125435793466) (lf 57349) (lf 57349)) (node (lf 2751782949) (lf 9298023804341949300790) (lf 2751782949) (lf 2751782949)) (node (lf 16980353181) (lf 111062083518506) (lf 16980353181) (lf 16980353181)) (lf 3162371)) (node (node (lf 13624500363) (lf 9297942718657935556624) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 1004393987374891044) (lf 131403384971431) (lf 131403384971431)) (lf 9076870068535266164902) (lf 3522881)) (node (node (lf 1243006692703223812) (lf 1135012667535654936) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1126004372998078634) (lf 134155384815676) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16040943791) (lf 3375485)) (node (node (lf 1319063) (lf 7084369471799921393704) (lf 1319063) (lf 1319063)) (node (lf 14765605004) (lf 120955675049996) (lf 14765605004) (lf 14765605004)) (lf 16980599019) (lf 927831143905607708))) (node (node (node (lf 1204363) (lf 1135020368882270286) (lf 1204363) (lf 1204363)) (node (lf 15570641060) (lf 9298140903429819285568) (lf 15570641060) (lf 15570641060)) (node (lf 106994141370981130044981282) (lf 14764703804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457297)) (node (node (lf 10537246853) (lf 783712100156669976) (lf 10537246853) (lf 10537246853)) (node (lf 16308920467) (lf 1062954526426628132) (lf 16308920467) (lf 16308920467)) (lf 7315742795) (lf 3211601)) (node (node (lf 5838921751) (lf 8855193845887406506012) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 1098993770618060882) (lf 516151) (lf 516151)) (lf 1153054011731837160) (lf 107212047581200)) (node (node (lf 4362346525) (lf 981877083784003624) (lf 4362346525) (lf 4362346525)) (node (lf 7583965263) (lf 9932767252) (lf 7583965263) (lf 7583965263)) (lf 114852675792889672658419772) (lf 1080971124227833896))) (node (node (node (lf 90169886736517) (lf 864770297587499024) (lf 90169886736517) (lf 90169886736517)) (node (lf 6862972516324592599178) (lf 122607492284424) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929278100447367282850) (lf 14093533264) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195173)) (node (node (lf 13892968591) (lf 1080956277062172696) (lf 13892968591) (lf 13892968591)) (node (lf 3691405351) (lf 1004418177033715754) (lf 3691405351) (lf 3691405351)) (lf 13429788193594314408036) (lf 3473761)) (node (node (lf 12550643867) (lf 9297978754052024352796) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 765703198936973320) (lf 680003) (lf 680003)) (lf 9224480056519836713138) (lf 981891930814890000)) (node (node (lf 1368227) (lf 7084387488397454164012) (lf 1368227) (lf 1368227)) (node (lf 14832787605) (lf 8707610890496253411364) (lf 14832787605) (lf 14832787605)) (lf 1007727) (lf 1080958476085461027))) (node (node (node (lf 9740061023700435124228) (lf 6715371526736136437776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532865973856059404) (lf 1004393986301149204) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16443547813) (lf 1062958370958917692) (lf 16443547813) (lf 16443547813)) (lf 3408175)) (node (node (lf 1812111379) (lf 95665565057048) (lf 1812111379) (lf 1812111379)) (node (lf 8120623129) (lf 15571083368) (lf 8120623129) (lf 8120623129)) (lf 16175177901) (lf 3342701)) (node (node (lf 85837127663781805736280076) (lf 9298239962830412316700) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1900742) (lf 5369200648) (lf 1900742) (lf 1900742)) (lf 8121147447) (lf 10939449368)) (node (node (lf 30239724216359) (lf 9298140892434703007788) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410684874907) (lf 1098968476817063972) (lf 120410684874907) (lf 120410684874907)) (lf 9445859000902036996286) (lf 107214061633582)))) (node (node (node (node (lf 90119) (lf 107215269314624) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 1135007169977974838) (lf 7046766631) (lf 7046766631)) (node (lf 193522637176912) (lf 129753781469226) (lf 193522637176912) (lf 193522637176912)) (lf 3285391)) (node (node (lf 15944059559941) (lf 7084387473004291375120) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 14966620196) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 13282196226605860044900) (lf 3227973)) (node (node (lf 10537312403) (lf 1080983764853276696) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026797) (lf 122610311200836) (lf 35738222026797) (lf 35738222026797)) (lf 8855513644349823500462) (lf 3539325)) (node (node (lf 1269911) (lf 9297978760649094119464) (lf 1269911) (lf 1269911)) (node (lf 15839494284) (lf 76970377838604) (lf 15839494284) (lf 15839494284)) (lf 16846315707) (lf 1080971123422527516))) (node (node (node (lf 1409359877) (lf 1080983770423492698) (lf 1409359877) (lf 1409359877)) (node (lf 32438747488267) (lf 1080977168320561230) (lf 32438747488267) (lf 32438747488267)) (node (lf 1876163) (lf 13288128580) (lf 1876163) (lf 1876163)) (lf 3195157)) (node (node (lf 1171471) (lf 927827290380009496) (lf 1171471) (lf 1171471)) (node (lf 133603213598867) (lf 14966636582) (lf 133603213598867) (lf 133603213598867)) (lf 16846266603) (lf 3277139)) (node (node (lf 13745439023113) (lf 6715389547731715719196) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564855) (lf 1099008066416705644) (lf 1564855) (lf 1564855)) (lf 140753663525096) (lf 774708755769425936)) (node (node (lf 4362346513) (lf 1080956277599633448) (lf 4362346513) (lf 4362346513)) (node (lf 1513271052884099088) (lf 129752305074196) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 139105067245805) (lf 107213658980392))) (node (node (node (lf 4764803079) (lf 79172890460176) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 122608834625544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7047258149) (lf 16375513168) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 44531361882121) (lf 819749693805658136) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 516156) (lf 135801968418983) (lf 135801968418983)) (lf 13429788193594314358828) (lf 3162467)) (node (node (lf 12550627467) (lf 837755300651417628) (lf 12550627467) (lf 12550627467)) (node (lf 178127595151426) (lf 1044928579017981960) (lf 178127595151426) (lf 178127595151426)) (lf 1675407239156768882) (lf 1135014318145765392)) (node (node (lf 10773096719422698307588) (lf 9297996777246626889772) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 2007189) (lf 11006345252) (lf 2007189) (lf 2007189)) (lf 2105591) (lf 819750800632234030))) (node (node (node (lf 2885787659) (lf 8043537100045640073232) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 14966489108) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047274535) (lf 990907372917112892) (lf 7047274535) (lf 7047274535)) (lf 3227955)) (node (node (lf 10134659219) (lf 927841584031383576) (lf 10134659219) (lf 10134659219)) (node (lf 8120508441) (lf 122607492366386) (lf 8120508441) (lf 8120508441)) (lf 16980484269) (lf 3482023)) (node (node (lf 121506840682637) (lf 7600833269868454576168) (lf 121506840682637) (lf 121506840682637)) (node (lf 14698537163) (lf 90169349013516) (lf 14698537163) (lf 14698537163)) (lf 16577880247) (lf 13087211544)) (node (node (lf 127005338443943) (lf 7084369475098456277038) (lf 127005338443943) (lf 127005338443943)) (node (lf 9224371956933029609626) (lf 93469628776486) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056893) (lf 878307492667850806)))) (node (node (node (node (lf 1106053) (lf 1135014321366990912) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 9298023806540972556346) (lf 57727112224777) (lf 57727112224777)) (node (lf 193522637078560) (lf 11945869362) (lf 193522637078560) (lf 193522637078560)) (lf 3211529)) (node (node (lf 9731940491) (lf 864770301345923088) (lf 9731940491) (lf 9731940491)) (node (lf 11289668611578869858322) (lf 105014366863396) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 13282196226605860028456) (lf 3162439)) (node (node (lf 1286293) (lf 138546787581976) (lf 1286293) (lf 1286293)) (node (lf 68723570860077) (lf 134155384815684) (lf 68723570860077) (lf 68723570860077)) (lf 13577380161132323242088) (lf 3539327)) (node (node (lf 1237135) (lf 9297996775047603634216) (lf 1237135) (lf 1237135)) (node (lf 43435743043599) (lf 8117306064141126238228) (lf 43435743043599) (lf 43435743043599)) (lf 9298289549712696230074) (lf 878304193193394216))) (node (node (node (lf 2483134469) (lf 1135039060579942512) (lf 2483134469) (lf 2483134469)) (node (lf 96218878664843) (lf 1135026961187274842) (lf 96218878664843) (lf 96218878664843)) (node (lf 1892547) (lf 14764703812) (lf 1892547) (lf 1892547)) (lf 3424537)) (node (node (lf 9731956875) (lf 1134992876326060056) (lf 9731956875) (lf 9731956875)) (node (lf 16443138197) (lf 1004418176765280294) (lf 16443138197) (lf 16443138197)) (lf 16040943787) (lf 3359067)) (node (node (lf 1269787) (lf 8855211860285916020764) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 76971182751752) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7718199347) (lf 878301992559493136)) (node (node (lf 12953329821) (lf 7084333445201925619756) (lf 12953329821) (lf 12953329821)) (node (lf 16309248211) (lf 909808493555843092) (lf 16309248211) (lf 16309248211)) (lf 139104664527069) (lf 878297596391964716))) (node (node (node (lf 11208417415) (lf 6862891436130552741904) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964965) (lf 860277698176778252) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852564549) (lf 129757136912476) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 87970662170764) (lf 981879282806915096) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107989974220161174) (lf 1826884) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16980484331) (lf 3178857)) (node (node (lf 33537051025429) (lf 8855301932278463594524) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459221259480481796) (lf 13288128520) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16980549875) (lf 94568939094040)) (node (node (lf 10773348923200854310916) (lf 864785694508711980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1540295949585891350) (lf 11006509092) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 2056439) (lf 864786796906020910))) (node (node (node (lf 9597722763) (lf 6420241635954756255760) (lf 9597722763) (lf 9597722763)) (node (lf 129753983254668) (lf 105013293121556) (lf 129753983254668) (lf 129753983254668)) (lf 16577798375) (lf 3359035)) (node (node (lf 12013756563) (lf 1135007169977434136) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 1004423675128807474) (lf 32439015923739) (lf 32439015923739)) (lf 7584210991) (lf 3228021)) (node (node (lf 990879889489084564) (lf 774711502937882664) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14698504331) (lf 747674507984289804) (lf 14698504331) (lf 14698504331)) (lf 8121131113) (lf 756690503801831452)) (node (node (lf 127005875364007) (lf 927837188803641390) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241869853) (lf 108862791794726) (lf 6241869853) (lf 6241869853)) (lf 8658034753) (lf 981891933365026870)))) (node (node (node (node (lf 1138823) (lf 1080977171206242382) (lf 1138823) (lf 1138823)) (node (lf 127554691580068) (lf 1135009369001230394) (lf 127554691580068) (lf 127554691580068)) (node (lf 827459) (lf 13288128572) (lf 827459) (lf 827459)) (lf 3244301)) (node (node (lf 9731940485) (lf 1080943083460100112) (lf 9731940485) (lf 9731940485)) (node (lf 12282388627) (lf 122606553006116) (lf 12282388627) (lf 12282388627)) (lf 16175145189) (lf 3244363)) (node (node (lf 1677910023) (lf 6862945485923151052828) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311901) (lf 1004423676739420234) (lf 68723839311901) (lf 68723839311901)) (lf 13577380161132188991568) (lf 107215269134371)) (node (node (lf 8191210140627507527822) (lf 9298023796645367906344) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 999912930287337614) (lf 8117333085738890510356) (lf 999912930287337614) (lf 999912930287337614)) (lf 68727329366077) (lf 981891932425502760))) (node (node (node (lf 4630814725) (lf 774698303697911824) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498123) (lf 122606686879752) (lf 129204227498123) (lf 129204227498123)) (node (lf 1925283) (lf 13288210502) (lf 1925283) (lf 1925283)) (lf 3359007)) (node (node (lf 11745222795) (lf 864783491727163416) (lf 11745222795) (lf 11745222795)) (node (lf 16376021140) (lf 14966669354) (lf 16376021140) (lf 16376021140)) (lf 9224444023324234301610) (lf 3318163)) (node (node (lf 3959644179) (lf 8855220867485170778140) (lf 3959644179) (lf 3959644179)) (node (lf 1597507) (lf 11006148616) (lf 1597507) (lf 1597507)) (lf 16443662515) (lf 878307490117713936)) (node (node (lf 319523) (lf 6863008545114027376684) (lf 319523) (lf 319523)) (node (lf 1810643) (lf 8117477200926966628372) (lf 1810643) (lf 1810643)) (lf 1153060609606910172) (lf 878307491996762156))) (node (node (node (lf 13745036271623) (lf 702640714760290320) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538124849165) (lf 105012756250636) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443580645) (lf 134156257230956) (lf 16443580645) (lf 16443580645)) (lf 3326251)) (node (node (lf 10738606222) (lf 819750793317302296) (lf 10738606222) (lf 10738606222)) (node (lf 4362526745) (lf 14966997074) (lf 4362526745) (lf 4362526745)) (lf 16175177957) (lf 3342697)) (node (node (lf 51131384569869) (lf 927827293198991388) (lf 51131384569869) (lf 51131384569869)) (node (lf 13893165191) (lf 15570108424) (lf 13893165191) (lf 13893165191)) (lf 16980549861) (lf 107214597963800)) (node (node (lf 11611185285) (lf 9298086849239174463532) (lf 11611185285) (lf 11611185285)) (node (lf 12765696388745191374874) (lf 134151425392676) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2023663) (lf 981891932828155950))) (node (node (node (lf 11476787339) (lf 7600833256674315042832) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 122605479264276) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 16040911015) (lf 3375425)) (node (node (lf 15944596496403) (lf 1135009369000722456) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816351084699) (lf 122608834625596) (lf 102816351084699) (lf 102816351084699)) (lf 16175194343) (lf 3424633)) (node (node (lf 221199) (lf 7084333443002902364200) (lf 221199) (lf 221199)) (node (lf 14832722061) (lf 9395798028) (lf 14832722061) (lf 14832722061)) (lf 8389615707) (lf 878297595318222876)) (node (node (lf 8486285992611741450374) (lf 9297996782744185028662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16980353243) (lf 91264834306086) (lf 16980353243) (lf 16980353243)) (lf 17249050865) (lf 927848738104918074))))) (node (node (node (node (node (lf 90117) (lf 107214866939962) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 927841586850152502) (lf 22542605918217) (lf 22542605918217)) (node (lf 16980353181) (lf 11409162282) (lf 16980353181) (lf 16980353181)) (lf 3187075)) (node (node (lf 7453250302387237781643) (lf 6863008529720864587792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 860280998322323492) (lf 131403384971407) (lf 131403384971407)) (lf 1908841) (lf 3547567)) (node (node (lf 1243008891726479364) (lf 1080977167783411736) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1126004372998078618) (lf 122608834625604) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040911055) (lf 3391869)) (node (node (lf 1319055) (lf 7600878305864728363048) (lf 1319055) (lf 1319055)) (node (lf 15839346828) (lf 127552744914956) (lf 15839346828) (lf 15839346828)) (lf 16980599003) (lf 927848736091652124))) (node (node (node (lf 1597579) (lf 131954482479190) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1080969471739166784) (lf 1400875) (lf 1400875)) (node (lf 1892581) (lf 15570108476) (lf 1892581) (lf 1892581)) (lf 3490065)) (node (node (lf 11610988677) (lf 819740897712504856) (lf 11610988677) (lf 11610988677)) (node (lf 102816619585683) (lf 1062972118612672548) (lf 102816619585683) (lf 102816619585683)) (lf 7315742763) (lf 3244369)) (node (node (lf 12282159251) (lf 756690507358601244) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 1099000918718709842) (lf 516143) (lf 516143)) (lf 132507124990184) (lf 734172510832263184)) (node (node (lf 270365) (lf 1134999473396301864) (lf 270365) (lf 270365)) (node (lf 5436465169) (lf 115458653700116) (lf 5436465169) (lf 5436465169)) (lf 114852675792889672658288700) (lf 92367030124579))) (node (node (node (lf 1105927) (lf 927820693310210064) (lf 1105927) (lf 1105927)) (node (lf 8633913991695816810658) (lf 14965768200) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7315726437) (lf 14764703824) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 1187857) (lf 92367030124568) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 1004423674591936554) (lf 30239992635415) (lf 30239992635415)) (lf 13429734148749317144620) (lf 3490145)) (node (node (lf 14698127515) (lf 7084387479601361141788) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 11140382728) (lf 1630403) (lf 1630403)) (lf 2007157) (lf 1080953530431176720)) (node (node (lf 1400995) (lf 7600896322462261133356) (lf 1400995) (lf 1400995)) (node (lf 16443400341) (lf 93469494558756) (lf 16443400341) (lf 16443400341)) (lf 909375) (lf 94568939716652))) (node (node (node (lf 9740061028098481635332) (lf 6862945479326081286160) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 95119232770189) (lf 860280997248581652) (lf 95119232770189) (lf 95119232770189)) (node (lf 1099008067021611172) (lf 990902974870536252) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3506479)) (node (node (lf 3422724115) (lf 1135002771930857496) (lf 3422724115) (lf 3422724115)) (node (lf 4362412057) (lf 15839256684) (lf 4362412057) (lf 4362412057)) (lf 16980484325) (lf 3285391)) (node (node (lf 86322065875085) (lf 1134992876326813724) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 120952453627912) (lf 1663051) (lf 1663051)) (lf 7986896951) (lf 13086933016)) (node (node (lf 88859811120682653817520134) (lf 1080958476622889004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9224371956933029675210) (lf 990882084149657636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105473) (lf 1135002774548742190)))) (node (node (node (node (lf 155655) (lf 981891934036115520) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 7600923351756606799930) (lf 57727112241161) (lf 57727112241161)) (node (lf 193520221159456) (lf 134151828045866) (lf 193520221159456) (lf 193520221159456)) (lf 3293443)) (node (node (lf 24740957921293) (lf 9297996761853464100880) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 1004400584444756004) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 13282160193960349040680) (lf 3260741)) (node (node (lf 1220755) (lf 119854821228568) (lf 1220755) (lf 1220755)) (node (lf 35738222026781) (lf 129755190755396) (lf 35738222026781) (lf 35738222026781)) (lf 1974385) (lf 3359103)) (node (node (lf 1269903) (lf 7084387486198430908456) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 1044912086343712780) (lf 1695823) (lf 1695823)) (lf 16846250203) (lf 107212853674012))) (node (node (node (lf 2483101701) (lf 119859854639194) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 9298239990318203011150) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1876131) (lf 13556596804) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 3154255887) (lf 981870486713761816) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 1004400584578973734) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 15906726091) (lf 3359063)) (node (node (lf 1677910037) (lf 7084324429206577840156) (lf 1677910037) (lf 1677910037)) (node (lf 1564847) (lf 747674506507681800) (lf 1564847) (lf 1564847)) (lf 1990771) (lf 783715955024183312)) (node (node (lf 270353) (lf 9298239969427482083368) (lf 270353) (lf 270353)) (node (lf 63228026216531) (lf 134150351650836) (lf 63228026216531) (lf 63228026216531)) (lf 139105067180253) (lf 1134999473395925027))) (node (node (node (lf 4765048839) (lf 1134986279256260624) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 122609640030216) (lf 1417261) (lf 1417261)) (node (lf 7852630117) (lf 127557442535506) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 10035172900632860393480) (lf 837764092583575576) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 1564732) (lf 135801968418967) (lf 135801968418967)) (lf 139104396091627) (lf 3228003)) (node (node (lf 14698111115) (lf 9297996768450533867548) (lf 14698111115) (lf 14698111115)) (node (lf 178125514752004) (lf 11945787400) (lf 178125514752004) (lf 178125514752004)) (lf 1675405039932162148) (lf 107212852920344)) (node (node (lf 10773348923201055662114) (lf 7600923344060025405484) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 134155184259220) (lf 11006410788) (lf 134155184259220) (lf 134155184259220)) (lf 2105583) (lf 878301994572759086))) (node (node (node (lf 5033271307) (lf 8855193839290336739344) (lf 5033271307) (lf 5033271307)) (node (lf 95119165653132) (lf 1004400583371014164) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449927751) (lf 120952453726276) (lf 7449927751) (lf 7449927751)) (lf 3277107)) (node (node (lf 10403094675) (lf 100061329932312) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058061467672) (lf 122607492431922) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 9298240007368016167084) (lf 3506545)) (node (node (lf 121506572181645) (lf 774711500656181288) (lf 121506572181645) (lf 121506572181645)) (node (lf 15772278987) (lf 738667308729532428) (lf 15772278987) (lf 15772278987)) (lf 16577781943) (lf 138551552344088)) (node (node (lf 100616656707719) (lf 819750797746552878) (lf 100616656707719) (lf 100616656707719)) (node (lf 9224371956382669815962) (lf 8560054953404329705510) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067521) (lf 927841589735833654)))) (node (node (node (node (lf 1138821) (lf 981897979403911246) (lf 1138821) (lf 1138821)) (node (lf 7046766601) (lf 9298140900131284402234) (lf 7046766601) (lf 7046766601)) (node (lf 843877) (lf 11946033202) (lf 843877) (lf 843877)) (lf 3293449)) (node (node (lf 95118293049483) (lf 9298023783451228373008) (lf 95118293049483) (lf 95118293049483)) (node (lf 11289920813158002606098) (lf 122606552907812) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16175145191) (lf 3211591)) (node (node (lf 1220741) (lf 6346436651858344083484) (lf 1220741) (lf 1220741)) (node (lf 68723570860061) (lf 1004418178912763974) (lf 68723570860061) (lf 68723570860061)) (lf 13577312605488510992464) (lf 13086515224)) (node (node (lf 1826967) (lf 7600923341861002149928) (lf 1826967) (lf 1826967)) (node (lf 12322920481182758551566) (lf 91269397528596) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2072701) (lf 864783498371137576))) (node (node (node (lf 4630618117) (lf 138551552344184) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 122605478772744) (lf 129204361732267) (lf 129204361732267)) (node (lf 1892515) (lf 15570108484) (lf 1892515) (lf 1892515)) (lf 3391773)) (node (node (lf 9731956871) (lf 774711497837576216) (lf 9731956871) (lf 9731956871)) (node (lf 16443023509) (lf 1004423674323501094) (lf 16443023509) (lf 16443023509)) (lf 16846250187) (lf 3391835)) (node (node (lf 1946378259) (lf 774704905868115996) (lf 1946378259) (lf 1946378259)) (node (lf 12953567392) (lf 1044912086343319560) (lf 12953567392) (lf 12953567392)) (lf 16577896691) (lf 837759150552727568)) (node (node (lf 12953329809) (lf 8855220876281263800364) (lf 12953329809) (lf 12953329809)) (node (lf 14698569875) (lf 945837291111677972) (lf 14698569875) (lf 14698569875)) (lf 9445872513900345131228) (lf 878301994438541356))) (node (node (node (lf 13355901063) (lf 7084252365015470014480) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898317) (lf 860280996711710732) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852564517) (lf 134155183489116) (lf 7852564517) (lf 7852564517)) (lf 3162411)) (node (node (lf 87970662170764) (lf 1080958476085461016) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107989974220062870) (lf 14966898758) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 139104127639725) (lf 3211625)) (node (node (lf 33537050976269) (lf 864776898415689756) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 13556596744) (lf 1630279) (lf 1630279)) (lf 16980549875) (lf 107213926793240)) (node (node (lf 11611218085) (lf 9298023798844391161900) (lf 11611218085) (lf 11611218085)) (node (lf 1540295949585793046) (lf 120957285662756) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 2056431) (lf 878307492130979886))) (node (node (node (lf 10403029131) (lf 6715389541134645952528) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 122605479165972) (lf 1433647) (lf 1433647)) (lf 15638257863) (lf 3506491)) (node (node (lf 14161436819) (lf 864793387331960856) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949035) (lf 1099000916571226162) (lf 67623924949035) (lf 67623924949035)) (lf 7449927727) (lf 3277173)) (node (node (lf 990879889489084556) (lf 9297933724652820332584) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 129206509461643) (lf 8560036924712169029644) (lf 129206509461643) (lf 129206509461643)) (lf 13872528070710259515496) (lf 878294296783290396)) (node (node (lf 127005338427527) (lf 7084387493895012302902) (lf 127005338427527) (lf 127005338427527)) (node (lf 68725718605853) (lf 11140726822) (lf 68725718605853) (lf 68725718605853)) (lf 1056881) (lf 107214598504502)))) (node (node (node (node (lf 1204359) (lf 1080977173353726030) (lf 1204359) (lf 1204359)) (node (lf 127554691580068) (lf 8855365002464456196160) (lf 127554691580068) (lf 127554691580068)) (node (lf 876647) (lf 13556596796) (lf 876647) (lf 876647)) (lf 3293453)) (node (node (lf 10537279629) (lf 9298239956233342550032) (lf 10537279629) (lf 10537279629)) (node (lf 16308953267) (lf 1004418176631062564) (lf 16308953267) (lf 16308953267)) (lf 15638241449) (lf 3359055)) (node (node (lf 3691192343) (lf 7084306414808068325404) (lf 3691192343) (lf 3691192343)) (node (lf 68723570745373) (lf 1099000918181838922) (lf 68723570745373) (lf 68723570745373)) (lf 132507192107241) (lf 13086933027)) (node (node (lf 1318945) (lf 8855364989270316662824) (lf 1318945) (lf 1318945)) (node (lf 1071978770998050958) (lf 97866467393556) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 68727329235005) (lf 1080956277062172707))) (node (node (node (lf 10000375941) (lf 783705503086870544) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649227) (lf 105014769303560) (lf 102816082649227) (lf 102816082649227)) (node (lf 1990851) (lf 129755660517446) (lf 1990851) (lf 1990851)) (lf 3408159)) (node (node (lf 13892706443) (lf 927833887449874456) (lf 13892706443) (lf 13892706443)) (node (lf 134152365310100) (lf 105014769516586) (lf 134152365310100) (lf 134152365310100)) (lf 1941613) (lf 3375457)) (node (node (lf 6107389979) (lf 783712105122873372) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 90163980304392) (lf 565315) (lf 565315)) (lf 16577880243) (lf 927831143100301328)) (node (node (lf 352291) (lf 7084369473998944649260) (lf 352291) (lf 352291)) (node (lf 2007251) (lf 8117513229723985657876) (lf 2007251) (lf 2007251)) (lf 1139548161054703836) (lf 927848737165393964))) (node (node (node (lf 13745036271621) (lf 9297861653864642740240) (lf 13745036271621) (lf 13745036271621)) (node (lf 59927477723173) (lf 1062954524816015372) (lf 59927477723173) (lf 59927477723173)) (node (lf 15638241445) (lf 97861904072754) (lf 15638241445) (lf 15638241445)) (lf 3375405)) (node (node (lf 10738606220) (lf 837765192095219736) (lf 10738606220) (lf 10738606220)) (node (lf 8120705079) (lf 14765514844) (lf 8120705079) (lf 8120705079)) (lf 132507057823917) (lf 3178861)) (node (node (lf 85835946946058649289785356) (lf 8855419025868775440412) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15503777927) (lf 15838576648) (lf 15503777927) (lf 15503777927)) (lf 2072821) (lf 107214866432024)) (node (node (lf 15369347237) (lf 1080958476085805100) (lf 15369347237) (lf 15369347237)) (node (lf 12765696388745191309338) (lf 90165322678308) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2023647) (lf 1080959579020197934))) (node (node (node (lf 13624270987) (lf 8855211853688846254096) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 1004418175557320724) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16577781959) (lf 3408193)) (node (node (lf 15944596496389) (lf 927847081589604376) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001260109995) (lf 122609640030268) (lf 138001260109995) (lf 138001260109995)) (lf 16175194319) (lf 3449251)) (node (node (lf 516111) (lf 783718702192640040) (lf 516111) (lf 516111)) (node (lf 15906463885) (lf 108861046964236) (lf 15906463885) (lf 15906463885)) (lf 8389615675) (lf 878301993364799516)) (node (node (lf 8486322021408760414342) (lf 7600923349557583544374) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139103053766813) (lf 11408998442) (lf 139103053766813) (lf 139103053766813)) (lf 17249050817) (lf 107214866661434))))) (node (node (node (node (node (lf 155653) (lf 1135014320964337722) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 9298140897932261146678) (lf 57727112241189) (lf 57727112241189)) (node (lf 1827035) (lf 120957688315946) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 1155085) (lf 7084369458605781860368) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 1004396186398179364) (lf 855780147877691534) (lf 855780147877691534)) (lf 66528037642343) (lf 3178821)) (node (node (lf 1243008891927830532) (lf 113257751363608) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1126004372998013082) (lf 14965932100) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16040911023) (lf 3416479)) (node (node (lf 1564833) (lf 8855256902879259574312) (lf 1564833) (lf 1564833)) (node (lf 129757137682572) (lf 129751768203276) (lf 129757137682572) (lf 129757137682572)) (lf 16980598971) (lf 107212853395484))) (node (node (node (lf 7158066364012550996100) (lf 13087211606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 9298239982621621616704) (lf 32438747504683) (lf 32438747504683)) (node (lf 1925349) (lf 15838576700) (lf 1925349) (lf 1925349)) (lf 3522833)) (node (node (lf 11611119757) (lf 837755296490422296) (lf 11611119757) (lf 11611119757)) (node (lf 133603213631667) (lf 1099000915631702052) (lf 133603213631667) (lf 133603213631667)) (lf 7181262891) (lf 3162451)) (node (node (lf 12282159239) (lf 9297915703657241051164) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 1062972122370768988) (lf 1581247) (lf 1581247)) (lf 140753663541484) (lf 878287698908119056)) (node (node (lf 2214797329) (lf 981877085797302312) (lf 2214797329) (lf 2214797329)) (node (lf 62127843434513) (lf 120956211920916) (lf 62127843434513) (lf 62127843434513)) (lf 114852675792889672121417788) (lf 92369916461096))) (node (node (node (lf 1543577607) (lf 981863889643962384) (lf 1543577607) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 12818350088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7852597349) (lf 15570108496) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 9346855575561) (lf 1134999473395925016) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 1099000916034355242) (lf 65424633258023) (lf 65424633258023)) (lf 13429788193594314407980) (lf 3514795)) (node (node (lf 12550627475) (lf 7600896313666168111132) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1062940778772611080) (lf 1663171) (lf 1663171)) (lf 68727597867109) (lf 1080971122617221136)) (node (node (lf 1466531) (lf 8855274919476792344620) (lf 1466531) (lf 1466531)) (node (lf 2007261) (lf 765702101975515172) (lf 2007261) (lf 2007261)) (lf 14093889000144529899582) (lf 107213927415852))) (node (node (node (lf 9740061028098951421956) (lf 7084306408210998558736) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 130303739125925) (lf 1004396185324437524) (lf 130303739125925) (lf 130303739125925)) (node (lf 1892455) (lf 1062960569982206012) (lf 1892455) (lf 1892455)) (lf 3522863)) (node (node (lf 5570207763) (lf 837769590141796376) (lf 5570207763) (lf 5570207763)) (node (lf 8120705065) (lf 16376127604) (lf 8120705065) (lf 8120705065)) (lf 139104127590573) (lf 3375473)) (node (node (lf 121506572230797) (lf 6715389554328785485864) (lf 121506572230797) (lf 121506572230797)) (node (lf 12175328513094792527882) (lf 129749620490248) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986798647) (lf 119859854393368)) (node (node (lf 100617059377319) (lf 9298239971626505338924) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191345281055680184474) (lf 8707854084876131860516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067577) (lf 1135014320159031342)))) (node (node (node (node (lf 155659) (lf 1080971125838446656) (lf 155659) (lf 155659)) (node (lf 2751766537) (lf 8855301948771138011194) (lf 2751766537) (lf 2751766537)) (node (lf 193522637176864) (lf 93463857561642) (lf 193522637176864) (lf 193522637176864)) (lf 3350935)) (node (node (lf 9887652990688889487364) (lf 7600923328666862616592) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 105014366797860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 13282196222757368004648) (lf 3293509)) (node (node (lf 10537312389) (lf 1135026961187029016) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311931) (lf 129757338239044) (lf 68723839311931) (lf 68723839311931)) (lf 62129722695761) (lf 3383707)) (node (node (lf 1564827) (lf 8855274917277769089064) (lf 1564827) (lf 1564827)) (node (lf 44535523139655) (lf 76971183210508) (lf 44535523139655) (lf 44535523139655)) (lf 16846250171) (lf 1135014318951071772))) (node (node (node (lf 4630585349) (lf 1135026965952036954) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 131949449314390) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1925351) (lf 655428) (lf 1925351) (lf 1925351)) (lf 3293461)) (node (node (lf 5301739535) (lf 1080949679992307736) (lf 5301739535) (lf 5301739535)) (node (lf 12013838485) (lf 122606687060006) (lf 12013838485) (lf 12013838485)) (lf 15906726059) (lf 3408215)) (node (node (lf 1677893641) (lf 7600833263271384809500) (lf 1677893641) (lf 1677893641)) (node (lf 1581121) (lf 9395339272) (lf 1581121) (lf 1581121)) (lf 7852679251) (lf 878297594512916496)) (node (node (lf 532513) (lf 1134999473396580392) (lf 532513) (lf 532513)) (node (lf 50033618214931) (lf 8117369114535909539860) (lf 50033618214931) (lf 50033618214931)) (lf 141304224719085) (lf 1134999473396146216))) (node (node (node (lf 11208351879) (lf 6198808649475800924176) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 134155384815624) (lf 33538124898341) (lf 33538124898341)) (node (lf 7315693637) (lf 129756465823826) (lf 7315693637) (lf 7315693637)) (lf 3227943)) (node (node (lf 10035389081661512728588) (lf 864785690750451736) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 855784546461073558) (lf 1826876) (lf 855784546461073558) (lf 855784546461073558)) (lf 16175177963) (lf 3309923)) (node (node (lf 14698373275) (lf 7600923335263932383260) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 491528) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1675407238955417700) (lf 92369915805720)) (node (node (lf 88255274378863047984037892) (lf 8043645201829859950636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 65426781003847) (lf 108862657576996) (lf 65426781003847) (lf 65426781003847)) (lf 2105567) (lf 837765199141748782))) (node (node (node (lf 2885902347) (lf 756683910288834576) (lf 2885902347) (lf 2885902347)) (node (lf 129753983303844) (lf 81368088805396) (lf 129753983303844) (lf 129753983303844)) (node (lf 6912794663) (lf 1099008059235991620) (lf 6912794663) (lf 6912794663)) (lf 3326259)) (node (node (lf 12013707411) (lf 1080963973643681816) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1004411580500721714) (lf 1531963) (lf 1531963)) (lf 1957999) (lf 3539313)) (node (node (lf 720662262378037388) (lf 8043555127638289121320) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13893197963) (lf 738667310071709708) (lf 13893197963) (lf 13893197963)) (lf 135805928259766) (lf 756690501989851164)) (node (node (lf 127005875314855) (lf 7600923345159537033262) (lf 127005875314855) (lf 127005875314855)) (node (lf 1810525) (lf 11140562982) (lf 1810525) (lf 1810525)) (lf 8658034801) (lf 927848737836482614)))) (node (node (node (node (lf 1204357) (lf 981897981551394894) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 1080966173204283450) (lf 128104447402149) (lf 128104447402149)) (node (lf 876645) (lf 129754318340146) (lf 876645) (lf 876645)) (lf 3326217)) (node (node (lf 10537246859) (lf 927820696129224720) (lf 10537246859) (lf 10537246859)) (node (lf 11289920815357025861650) (lf 1004411579561197604) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 132506789404841) (lf 3162443)) (node (node (lf 1237015) (lf 6420223628153316507676) (lf 1237015) (lf 1237015)) (node (lf 35738221912093) (lf 1004423676470984774) (lf 35738221912093) (lf 35738221912093)) (lf 13577380161132323242064) (lf 107212852977692)) (node (node (lf 1564815) (lf 8855301938875533361192) (lf 1564815) (lf 1564815)) (node (lf 12322920481182758518798) (lf 93468420816916) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 68727732019261) (lf 878307491728326696))) (node (node (node (lf 2483200005) (lf 702640708586242064) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431499) (lf 105014366601224) (lf 102815948431499) (lf 102815948431499)) (node (lf 1990891) (lf 15838576708) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 11745239183) (lf 783718697226534936) (lf 11745239183) (lf 11745239183)) (node (lf 11946721428) (lf 1099000915765919782) (lf 11946721428) (lf 11946721428)) (lf 16846250155) (lf 3490139)) (node (node (lf 3959660571) (lf 9297933718055750565916) (lf 3959660571) (lf 3959660571)) (node (lf 17181450430) (lf 9932275720) (lf 17181450430) (lf 17181450430)) (lf 16846332147) (lf 878304191582781456)) (node (node (lf 105563922071696) (lf 783720901215895596) (lf 105563922071696) (lf 105563922071696)) (node (lf 16309182611) (lf 990873288056471572) (lf 16309182611) (lf 16309182611)) (lf 1153060609606975724) (lf 837764099630121004))) (node (node (node (lf 13356032135) (lf 7600761199080276983824) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723179) (lf 12818939916) (lf 59927477723179) (lf 59927477723179)) (node (lf 6778560549) (lf 129757942218856) (lf 6778560549) (lf 6778560549)) (lf 3244331)) (node (node (lf 9731948684) (lf 94566053412888) (lf 9731948684) (lf 9731948684)) (node (lf 9076653868811560468630) (lf 13557555274) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906726061) (lf 3260777)) (node (node (lf 51129237020685) (lf 9298023790048298139676) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 655368) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007283) (lf 95668450738200)) (node (node (lf 11342749829) (lf 8855364991469339918380) (lf 11342749829) (lf 11342749829)) (node (lf 1794139) (lf 127554355527716) (lf 1794139) (lf 1794139)) (lf 2056415) (lf 107214061355054))) (node (node (node (lf 11476770955) (lf 6862963493724590800912) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 1004411578487455764) (lf 25841409253391) (lf 25841409253391)) (lf 15638257831) (lf 3522875)) (node (node (lf 7748434236364146507923) (lf 1080966172666970136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 12818350140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449731119) (lf 3309941)) (node (node (lf 990878240020267148) (lf 6715398561528040243240) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8634058124478159274122) (lf 93467883945996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2056315) (lf 774708756574732316)) (node (node (lf 127005875298439) (lf 8855274924974350483510) (lf 127005875298439) (lf 127005875298439)) (node (lf 8389369885) (lf 127554489745446) (lf 8389369885) (lf 8389369885)) (lf 8657969217) (lf 878307492936286266)))) (node (node (node (node (lf 1335431) (lf 113262784872526) (lf 1335431) (lf 1335431)) (node (lf 127554691580068) (lf 927847084408291392) (lf 127554691580068) (lf 127554691580068)) (node (lf 942183) (lf 655420) (lf 942183) (lf 942183)) (lf 3326221)) (node (node (lf 11611021453) (lf 756690501989793816) (lf 11611021453) (lf 11611021453)) (node (lf 12550824083) (lf 990896932388569124) (lf 12550824083) (lf 12550824083)) (lf 16175145129) (lf 3457359)) (node (node (lf 5838675991) (lf 7600815248872875294748) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 1004423677276291154) (lf 532543) (lf 532543)) (lf 141303419347177) (lf 119859854393379)) (node (node (lf 2214830105) (lf 927833890268758056) (lf 2214830105) (lf 2214830105)) (node (lf 1071978770998018190) (lf 9932603412) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 68726792364093) (lf 1080956280485314600))) (node (node (node (lf 11074117765) (lf 819734300642705424) (lf 11074117765) (lf 11074117765)) (node (lf 129205167055019) (lf 1564680) (lf 129205167055019) (lf 129205167055019)) (node (lf 1990819) (lf 129755928952906) (lf 1990819) (lf 1990819)) (lf 3490079)) (node (node (lf 11745222791) (lf 92364748423192) (lf 11745222791) (lf 11745222791)) (node (lf 16375906452) (lf 122606955561002) (lf 16375906452) (lf 16375906452)) (lf 68727060930661) (lf 3408225)) (node (node (lf 10537361555) (lf 7084369465202851627036) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 990882084149297160) (lf 581699) (lf 581699)) (lf 16846315699) (lf 927848735286345744)) (node (node (lf 417827) (lf 8855256905078282829868) (lf 417827) (lf 417827)) (node (lf 1728661) (lf 91270471270436) (lf 1728661) (lf 1728661)) (lf 1153060609204256988) (lf 107213927137324))) (node (node (node (lf 22541666230281) (lf 6346436645261274316816) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403915789) (lf 860277698713649172) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443613413) (lf 5369266236) (lf 16443613413) (lf 16443613413)) (lf 3457325)) (node (node (lf 1204243) (lf 864786790262095896) (lf 1204243) (lf 1204243)) (node (lf 3691323417) (lf 14967079004) (lf 3691323417) (lf 3691323417)) (lf 16980517101) (lf 3244397)) (node (node (lf 85837127537679366701088780) (lf 981870488727535644) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035941177349128326) (lf 16375513096) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007269) (lf 107215269134360)) (node (node (lf 8412490009117514285188) (lf 8855419034664868462636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 138003542139083) (lf 990882084149493796) (lf 138003542139083) (lf 138003542139083)) (lf 1958111) (lf 1080971124630487086))) (node (node (node (lf 11476885643) (lf 774698308798349328) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 1062972117538930708) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16577781927) (lf 3473729)) (node (node (lf 10182728842672787832836) (lf 1080969471201902616) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001260109979) (lf 122610311200828) (lf 138001260109979) (lf 138001260109979)) (lf 16175194287) (lf 3187075)) (node (node (lf 10551816850932691550222) (lf 9297942731852075089960) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15906611341) (lf 9395896332) (lf 15906611341) (lf 15906611341)) (lf 8255135803) (lf 878304192388087836)) (node (node (lf 8486322024707295297670) (lf 8855301946572114755638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2072797) (lf 11409063978) (lf 2072797) (lf 2072797)) (lf 17248952513) (lf 981891933633462330))))) (node (node (node (node (node (lf 286725) (lf 927848738507571264) (lf 286725) (lf 286725)) (node (lf 2751782921) (lf 1080963974181027894) (lf 2751782921) (lf 2751782921)) (node (lf 1827023) (lf 127554758180906) (lf 1827023) (lf 1827023)) (lf 3260675)) (node (node (lf 15944059559947) (lf 819734305072136208) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 12819136548) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 66528037642281) (lf 3195205)) (node (node (lf 10537312403) (lf 8053768216) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 122609640030276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040714415) (lf 3506557)) (node (node (lf 1826977) (lf 819747499211669544) (lf 1826977) (lf 1826977)) (node (lf 129757137682572) (lf 134149814779916) (lf 129757137682572) (lf 129757137682572)) (lf 16846315739) (lf 981891931620196380))) (node (node (node (lf 872488965) (lf 138551552344150) (lf 872488965) (lf 872488965)) (node (lf 25841543503883) (lf 1135012667536113728) (lf 25841543503883) (lf 25841543503883)) (node (lf 1990885) (lf 16375513148) (lf 1990885) (lf 1990885)) (lf 3178773)) (node (node (lf 6346382602072256233604) (lf 864776894657298456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133602945163411) (lf 12819152934) (lf 133602945163411) (lf 133602945163411)) (lf 16040960235) (lf 3227987)) (node (node (lf 100065692762246) (lf 6420241642551826022428) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564859) (lf 1099000919389798492) (lf 1564859) (lf 1564859)) (lf 140753663541480) (lf 878294295977984016)) (node (node (lf 270361) (lf 9298140890235679752232) (lf 270361) (lf 270361)) (node (lf 7583965201) (lf 127553281785876) (lf 7583965201) (lf 7583965201)) (lf 114852675792886373586534460) (lf 92367030345768))) (node (node (node (lf 2617319431) (lf 1080943082922508304) (lf 2617319431) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 14965833736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7047258181) (lf 15838576720) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 44531361898509) (lf 783720896249823256) (lf 44531361898509) (lf 44531361898509)) (node (lf 100617327796375) (lf 12819251250) (lf 100617327796375) (lf 100617327796375)) (lf 13429788191944845590572) (lf 3539297)) (node (node (lf 14698111123) (lf 8855274910680699322396) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 11408850952) (lf 1728707) (lf 1728707)) (lf 13724936103172250681444) (lf 107212048367632)) (node (node (lf 1351717) (lf 837764096744439852) (lf 1351717) (lf 1351717)) (node (lf 1810581) (lf 8117333094534983532580) (lf 1810581) (lf 1810581)) (lf 2105595) (lf 1135014320024813612))) (node (node (node (lf 1138699) (lf 7600815242275805528080) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 12819005460) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047274567) (lf 129749620490300) (lf 7047274567) (lf 7047274567)) (lf 3162419)) (node (node (lf 5570453523) (lf 864791188308672536) (lf 5570453523) (lf 5570453523)) (node (lf 8120705049) (lf 16376389748) (lf 8120705049) (lf 8120705049)) (lf 15906676909) (lf 3457393)) (node (node (lf 88521223348365) (lf 7084324435803647606824) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328519691862294538) (lf 81373255860236) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7986667575) (lf 131954482479128)) (node (node (lf 96218610196615) (lf 1135001672419835948) (lf 96218610196615) (lf 96218610196615)) (node (lf 9224371956933029675162) (lf 9003074047650059616292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658067569) (lf 878304194132918326)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107215269593152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 864793391090106426) (lf 7046766629) (lf 7046766629)) (node (lf 1585337443753263136) (lf 8707854088174666743850) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3178761)) (node (node (lf 9887652997285959254020) (lf 8855301925681393827856) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 122606552842276) (lf 1466419) (lf 1466419)) (lf 13282196226605860044840) (lf 3342661)) (node (node (lf 10537312389) (lf 131949449314328) (lf 10537312389) (lf 10537312389)) (node (lf 33539064438813) (lf 134153237332036) (lf 33539064438813) (lf 33539064438813)) (lf 111225898279995991999184976) (lf 3506559)) (node (node (lf 1826971) (lf 837761897721184296) (lf 1826971) (lf 1826971)) (node (lf 61028197556295) (lf 90169885884436) (lf 61028197556295) (lf 61028197556295)) (lf 16846119099) (lf 878296496611885096))) (node (node (node (lf 1409392645) (lf 131954482544752) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 9298239996915272777818) (lf 102816082665643) (lf 102816082665643)) (node (lf 1990887) (lf 14093533252) (lf 1990887) (lf 1990887)) (lf 3326229)) (node (node (lf 5301985295) (lf 85769960259608) (lf 5301985295) (lf 5301985295)) (node (lf 16443138213) (lf 122606687125542) (lf 16443138213) (lf 16443138213)) (lf 16040943819) (lf 3424599)) (node (node (lf 10330320810210796666888) (lf 8043555121041219354652) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4362575905) (lf 76969840574472) (lf 4362575905) (lf 4362575905)) (lf 7852679219) (lf 819744752043212816)) (node (node (lf 10805813393) (lf 6862972516317008347180) (lf 10805813393) (lf 10805813393)) (node (lf 12470512453668770955282) (lf 891794094777925652) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 141304224653533) (lf 783720904101576748))) (node (node (node (lf 13355835527) (lf 6346382602065745772560) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 1004384090159480844) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315693605) (lf 127558113624156) (lf 7315693605) (lf 7315693605)) (lf 3309863)) (node (node (lf 10035389081661512728584) (lf 927836086473162776) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1107989974220161190) (lf 1564740) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 132507057873069) (lf 3342691)) (node (node (lf 1286173) (lf 8043645193033766928412) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 557064) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1675407239156768868) (lf 107213658325016)) (node (node (lf 10773348921001831055364) (lf 8855301941074556616748) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 47834326425623) (lf 111061680865316) (lf 47834326425623) (lf 47834326425623)) (lf 2105535) (lf 878304193596047406))) (node (node (node (lf 5033517067) (lf 9297915697060171284496) (lf 5033517067) (lf 5033517067)) (node (lf 129753983303820) (lf 122605479100436) (lf 129753983303820) (lf 129753983303820)) (lf 16040927463) (lf 3326265)) (node (node (lf 12013723795) (lf 100063611633688) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 1004418177570586674) (lf 33539064487979) (lf 33539064487979)) (lf 7584211023) (lf 3178869)) (node (node (lf 8117288054694580748428) (lf 8855211866882985787432) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15772377291) (lf 91268860657676) (lf 15772377291) (lf 15772377291)) (lf 8121147509) (lf 756694358065217564)) (node (node (lf 100617059360903) (lf 864786794020339758) (lf 100617059360903) (lf 100617059360903)) (node (lf 8389369947) (lf 11140628518) (lf 8389369947) (lf 8389369947)) (lf 1056889) (lf 107214598225974)))) (node (node (node (node (lf 1597573) (lf 1080977167783411747) (lf 1597573) (lf 1597573)) (node (lf 11342758052) (lf 9298239979323086733370) (lf 11342758052) (lf 11342758052)) (node (lf 942181) (lf 557116) (lf 942181) (lf 942181)) (lf 3178765)) (node (node (lf 11610988683) (lf 9298086833846011674640) (lf 11610988683) (lf 11610988683)) (node (lf 12550856883) (lf 909832139095752740) (lf 12550856883) (lf 12550856883)) (lf 15638257833) (lf 3195211)) (node (node (lf 1677910035) (lf 6715371533333206204444) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311917) (lf 1099000917913403462) (lf 68723839311917) (lf 68723839311917)) (lf 13577380161132323209296) (lf 107214061027363)) (node (node (lf 1826959) (lf 864783495485456424) (lf 1826959) (lf 1826959)) (node (lf 1071978770998051014) (lf 765693304540315668) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 68727329366109) (lf 927848736896958504))) (node (node (node (lf 4630683653) (lf 756683904919994384) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 122606552645640) (lf 129205167038635) (lf 129205167038635)) (node (lf 1925315) (lf 16375513156) (lf 1925315) (lf 1925315)) (lf 3522845)) (node (node (lf 13892722831) (lf 819747494782369816) (lf 13892722831) (lf 13892722831)) (node (lf 16376021156) (lf 12819185706) (lf 16376021156) (lf 16376021156)) (lf 15772246187) (lf 3539291)) (node (node (lf 6107144219) (lf 7600842270470639566876) (lf 6107144219) (lf 6107144219)) (node (lf 140750441922720) (lf 81369229328392) (lf 140750441922720) (lf 140750441922720)) (lf 16443662547) (lf 864780748316999696)) (node (node (lf 303139) (lf 9297942734051098345516) (lf 303139) (lf 303139)) (node (lf 1089990970752647314) (lf 990873288056537108) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1153060609606975708) (lf 878304193461829676))) (node (node (node (lf 891803995751956615) (lf 8855139796094808195088) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 59926403964941) (lf 14966423564) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906709733) (lf 134155988795496) (lf 15906709733) (lf 15906709733)) (lf 3309867)) (node (node (lf 87970662170764) (lf 1135001672419213336) (lf 87970662170764) (lf 87970662170764)) (node (lf 4362526761) (lf 14094426194) (lf 4362526761) (lf 4362526761)) (lf 139104396091621) (lf 3309929)) (node (node (lf 51131384569877) (lf 8855364982673246896156) (lf 51131384569877) (lf 51131384569877)) (node (lf 15503843527) (lf 14764703752) (lf 15503843527) (lf 15503843527)) (lf 16980549861) (lf 107214061027352)) (node (node (lf 15369314469) (lf 927836089292013612) (lf 15369314469) (lf 15369314469)) (node (lf 51133398278219) (lf 129753378816036) (lf 51133398278219) (lf 51133398278219)) (lf 2056383) (lf 981880387217866798))) (node (node (node (lf 13624254603) (lf 7084324422609508073488) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810447) (lf 1004413777510744084) (lf 61026049810447) (lf 61026049810447)) (lf 16040911047) (lf 3350935)) (node (node (lf 1220629) (lf 102262634922008) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 14965833788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16175194347) (lf 3252619)) (node (node (lf 990879889489035404) (lf 6862972514117985091624) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15906611403) (lf 9395732492) (lf 15906611403) (lf 15906611403)) (lf 8389615731) (lf 783715955829489692)) (node (node (lf 8486322024707362447522) (lf 837769594302578742) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1810651) (lf 129753513033766) (lf 1810651) (lf 1810651)) (lf 1056833) (lf 927843788759089210)))) (node (node (node (node (lf 1597575) (lf 1135020366734786638) (lf 1597575) (lf 1597575)) (node (lf 15570641062) (lf 981890279936835648) (lf 15570641062) (lf 15570641062)) (node (lf 942187) (lf 14093533244) (lf 942187) (lf 942187)) (lf 3375377)) (node (node (lf 95118293049477) (lf 774704900767711256) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308986035) (lf 1004423674189283364) (lf 16308986035) (lf 16308986035)) (lf 1080992019110461608) (lf 3490127)) (node (node (lf 3691175955) (lf 8043537106642709839900) (lf 3691175955) (lf 3691175955)) (node (lf 516155) (lf 1062972121699680338) (lf 516155) (lf 516155)) (lf 1153054011731837160) (lf 13087211555)) (node (node (lf 2214830097) (lf 9298086847040151207976) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092016033906830) (lf 9932668948) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 114852675792889672658419804) (lf 1080956277062393896))) (node (node (node (lf 11074183301) (lf 837748699420622864) (lf 11074183301) (lf 11074183301)) (node (lf 129205167022219) (lf 1826824) (lf 129205167022219) (lf 129205167022219)) (node (lf 1597603) (lf 134153975529546) (lf 1597603) (lf 1597603)) (lf 3522847)) (node (node (lf 13892706439) (lf 981877083783626776) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 945860936517435434) (lf 1499191) (lf 1499191)) (lf 68727060930605) (lf 3440993)) (node (node (lf 10537361547) (lf 819740902141902876) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 1062939679260966920) (lf 614467) (lf 614467)) (lf 16309182643) (lf 107212048089104)) (node (node (lf 1351843) (lf 819749698234925100) (lf 1351843) (lf 1351843)) (node (lf 16443482323) (lf 8117315080136474017828) (lf 16443482323) (lf 16443482323)) (lf 1056879) (lf 981891932693938220))) (node (node (node (lf 9739988966106397196292) (lf 6420223621556246741008) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59927477723149) (lf 1004392886789505044) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906676901) (lf 120952453627964) (lf 15906676901) (lf 15906676901)) (lf 3359023)) (node (node (lf 1543675923) (lf 927837185984806936) (lf 1543675923) (lf 1543675923)) (node (lf 8120623145) (lf 15570821224) (lf 8120623145) (lf 8120623145)) (lf 139104396091565) (lf 3309933)) (node (node (lf 85837127663781805736280084) (lf 1080949680529866780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1908935) (lf 4563894280) (lf 1908935) (lf 1908935)) (lf 8121147479) (lf 113262784528408)) (node (node (lf 1368103) (lf 981879284820557868) (lf 1368103) (lf 1368103)) (node (lf 138003407855819) (lf 1062939679261229092) (lf 138003407855819) (lf 138003407855819)) (lf 1958079) (lf 95668451344430))) (node (node (node (lf 13624369291) (lf 9297933711458680799248) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 1099000914557960212) (lf 96218744414351) (lf 96218744414351)) (lf 15503777959) (lf 3506497)) (node (node (lf 1243008891927830546) (lf 105561169854488) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 855786745484361882) (lf 129757338239036) (lf 855786745484361882) (lf 855786745484361882)) (lf 16040943823) (lf 3219847)) (node (node (lf 1319067) (lf 6863008542915004121128) (lf 1319067) (lf 1319067)) (node (lf 15839494346) (lf 115458116829196) (lf 15839494346) (lf 15839494346)) (lf 16980599027) (lf 878307490923020316)) (node (node (lf 1384489) (lf 864791192066850870) (lf 1384489) (lf 1384489)) (node (lf 1810589) (lf 108863060230186) (lf 1810589) (lf 1810589)) (lf 141304157569216) (lf 1080966176089964602))))))
set_option maxRecDepth 524288 in
private def p21828 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2638686c88c171c3430546b18e1a1ac2355c70d0d551a6e386869a8ce31c3433846cf8dc61bca351c6f70d451a6637b86988c331bdc30c46a18dfe1a82210c6fd0841180637e86008d4b1bf435245c58e221712366c70f0b891b2638585c488431b24210463f8d9e108231ec6cd084105f631e817c8c7318fc0be460b8c7205f2007c60b001d181e303800e8c03180400742f5863e0bd217bc31f05ed0d9e19f8366875f0d041d74d29835a34a268ec3271a39344e0e18d129a1f0c9c6874cf7835633da67ec4a519f933ce29f8cf286a30cec1a84ccb880a332a264c32b099103ae19380ea850f0cac143428d86560a321cfc407073d09060e18240848b070c12242438386090a1f1c40507c50dd61a283748733101c1cc4397880e0e5a1cec40707390b3e19482ce85a70ca416942d586520b52183c327060d0c06193830085ff0c9c17f41fb838207ea0fbc1c103ed07f60e081fc848f070c12343b7868e0eda166c32905990b4619482d0855707141554249838609221aec34306b90cd6192833486670c941994c8189f632021f5c40507d50f9e20283e687cb10141f243e9880a0fa2684c3431a5d261e22f8986887f070c684401f887e007a69fc1b119f134f606c804d03f118c637d86308c7718ec0be4d3b82061b2e365834e8c5b1ae431681009a7301745a64d378a960d3c69ac68d0de934ce0d883369a63320c37a4d2f80aa11fc1ae4d2d838a16142bf82aa9a5702f405c8024869f0cec1a74d298bee1032693cba51842054c5c04d25865602d42644d2383420c2c690c13502bd347e0d186c702be18de34186369a3306b468c4d1d8b0a0c02473c4f909ee110237cc6fb0df11e563ca88e711720b6c45b48e785ce0b844c0479585d20b7c17288e68e9f34743a782e70f29347617482e50eb9346e23a849e91870cec01b81010d960d3a16bc8c305ad345668a878a93ff27fc4a98949061224ca47fc8ff11ee0c2446a47a98f52203c17187689a3317dc2068d17998a0cc268ac80f0616200a689c345096e11024ffcd1313a20c2c4e34987807a09a40ee401f8862007c0fd4303864e0c0a32cc4a300d2108411586cf0cee1962461c8c305c60b644c348c3932e0b744ff42d791de230c16b88fe88fb0524182447988fa11e42f04293837a0a4a689c30f062a283a688c25f16d1343e2c283029a1b1b5c309c6b90c2532660e0847503ed197e64c865e84fb02ac13e4305864e0c12685c3270b0a0c12684c4b70102091a145c32b0515341e19281b1066534165ba8b7704aa2e12681c4470919340614385058a0a1404220434b86760d2a67fc5e70b450d36019834c99fb06ec037822c8d1b1ae43464c838d7218b2365c68f0c5f19dc3174591885a10bc2c8465588fe320a310c45708ea3362176c5fb0b71047e1d381ab0be613c419180ab05da1aec360870d0dd218e432f870b0c421b9c67d827d019a033c28a8517044611a40238069004e128c221822d0cae195435c86f70c161b2c326800f0842078c08f856302fa17140988575060933ee2788323015609ea67cc5fb066d33de2f983a7081d33d60d98336992b0cec1a6c44d069931b60348cb68ccf112c64a40db8dfa199a06ac0db030603525f0c0b701a52f7e5ef8453089e31b25efcbdf08962f82679c0f3076d33c6016834d00be33be308868699db116c0ee4ceb805a0d32674c02519120a9c1684ce788b633961318ce3807a0772670c70d0cbd337e0c2819501a53376207815d19b71af4319c7050c6533662c0857f0881335e0d98cd5816a0362669cbd117e6080c5aa41dd837e07720fcc1c103f1320e0e08c82809f0d0c0d980d9009e02dc1ae4cd1826e0f6a667c4f10a2d333627881e104f90e6e20380c10735332e2c383b107cd332605a80d4998f103c662c67f0d871b143614cc3864e163427b85e082ef1014193858f0bc105d60ba817f02ed32c62108cb1098d330622481ce997f07340308cbd8c82184637f8610997713f42924cb98b2e131a65bc0270192023265ac6030d0932ce2108cb18db61bf43644caf8942130a656c0a702c6059c0cc4cab869a131c654c6890dbb1bdc36e4ca78b321532304c6090de6153234ac6950dfa1a121a8c451006e0d42652c51d0a361782651c0e5020532860d1817d081a18e438686ba993f1914315c6e30c55327634a86fd0c2d326e27d85248a53060c0c0828b0bb20b4a264c4fd0515131603a80a6882b132420a84c48a47148c2e58528992712842634bc78a9610742464b9b97560abc5cd40eb8b1a0c02074c0eb01d206621cdc50707350a2619582888b7b09545e345bb8b76171c2de4651880e0e6a306c60d0ca1194e649865299331c3437246918dfa1a52301c6030d21325e37e86528d271a4c34b4c958b32131a337c60d0cdd1aa630486a88da71234302c6050da519ae304866a8d2718143494c938dfa1b6a142c32b0509192e37e864a992319a4647c6f70ca932363608c8b8dd21882644c1250246009219bc325066d321e05580ce990b149422b8526990701540fd4c81880a0da41cd417b82f605e42bd82f70b4a31fe338870d0e010cc618e833098fb2dd412e8c0898f72da45eb8257178531e62e685cb06860d141cf41cd836e073263bcc250a1a308a63ac5cf0b9a31ce0268051033131c612f825516e931be12a825b1785) (ReplayFast.packedGroup 6 0x38a605880b300490bd609a857b05e9389e2f483ef081d31d62e58c75051537460d583a31ba138961fa816087a304742af83d09c470e844674e21841a2f5270fc1b306653566644802505320b424f0c29d060524d60d1813707e2356420642f783460bda497c92f13c20fc449a492f87de0fd44974e1d87de22c270dc5791ae53866088816c9baf02fc27d8dd69c2f05041824c858b8e16242c68c85088104261ff810f021200926efc5f3097e15e41f785a49453091427f8dde912b225444c83a3145122561d383a11129385628380c10739384e09f80838176020a708c0a1021a05d26bbcbc916ee093c5fd4d758b9616da6afc0750cbb12b4122465b835a357a2dfc57d1aed0986112830904c2196c32e8ce10cfa09ec2df83309ad3074c1384d5d8282343a17bc1350afa0fc417b867302c10ec61fe858306d235a46ae83e306fe062c1d884d11aea0e62707c0ad033e0e8c6d38c8d991a0332668c5f303563342706c0bd03de0a2a6c7c1ab1b1e033a678c11d19e21042705c04703c537f62838dfc9c130a14703c19105a938162bc85a49c0719cc0af469d82460b321c9c3930d3a1b02084c13d021205ba330c6e30cc1350e2068d430b4505ee112817a9ae717a46b94e019a560a2a6ffc347068a0f926fec0c1051537ee1cd843f1a9137e61b485c70b960fa40c586509bdb0cdc2e485cb1bd918de31b81608ce718d43394df7888e0d3a6fac03b098937ce01d80a69a5f01746974df184620a221edc2f71be20f6a08ac31f0ce2182c17a8115051e0b426f8c6770ce537be0c583e89bdb0794145819105a535260608d489bd708b4023800f0cad37a630286869bcf163411b83049b830c9c6e04de59a8610326f1c18b01b1378618a8dd29bbf12dc3284d698b0635a26eec3590731376e3198160998f06b46634dd98d5e1afa6ebc3590739375602e80ce9ba70cc40b086350cfd374605680cc9b9f36441a74cd189de02b466844df8bf2137c65d4da58a4a01d427b82449af735ec117833702fe060c6d246ab8d561aec2084dcd83de0a8c012466b8bfa33d2303c119022e0a4c33586069b4704d46d14dcb827a04fc0124da38626368a6e4c1b319f1371e0a08d0a9b6f13c405586bb0d82338464586e719f636dc0664dc58b9217442dc4dc38c3a1b826e0c589060636fe29d85e09b7b06c46ddc5fd066d36e627a827a9b6f095c28a4641891a18143204db58b960a2a6d9c033011d36c6052826e9b5f16341824dad844612ec1374dab863217ac19844f3862613ca6d4c0ab0199369e1fa85e9081d35ee11785c70b960c140c58d7a999f1b043738c8b0d76338405584f1199e09f410580ce9b4b35ec2e983049b4715ec17b4da1895a090a6abc5eb1aad367e2fe85269aaf0cc42d286e30cf532062fc8d56876732041b480bf01760f941d980249b3b026c06a4d539aa61452087c0a1021e05ba6a2c5f31a8a33da6cdc36307253666142828b0a02091a6cbc4551b2b00e46c9c349039e3646324868e9b1f32342084d8d99c2187a6c5cc8905a536262c783ea9b0f1274293417983460e9c0458cf71ab61b040bc8c8b0199136e26d84409b0b159c09083d29b07138429144f38af604d418f83f50bd2068c35d86bd0ce218cc37182f705ea057c0b085a50b461c2c03484a30a5e038c26186db192e036c210822b0526159427986c89b030e9c6634d7f8b12051415483069afb02d46bdc22f051135e624e85228c6f18dc3844c6d893a31b26bbc13b07b535d61ab8440996b32d419e4d739a8a103a6b8c47503f135be0a183e89adb062c0694d6b826e0fcc2bc83da9ad30da41f44d5b8346356a6b3c09b035e2f82041c36d01051c061b4839a82f715ec2d2817b0e02338413d451986d205342c783e881af027406b45138a3216fc2894d658342358e2fa83309ac302d41444d5f8bee0cc26aec4e30aae16ca6adccf71ab3336c0b04d5789ba326a6a5c0b51a95331e2fb8cc70661355669a854e8ddb1a043764d539a9e10426a8c40f1a9f1b0c3754d4d816a08bc6a5c4fd0511352628382889a8f10346a2c5a51a871b8c35e4d4199ee34be64680ce9a23082c5ea4d018d1a18f2678c60b0d7533ae007863c99d3115c24f4cdd82fa1b32668c0cd0a2a189631286ec998313ec1ce4cb988a234da656c4571a3532ae2bc8cd098db13ec29347a9979611445ec474f8bd21c461fa840c8e1f138465d470d89fa0a1a33ac6750d8d1c2e2d1844b0b49047e193811e8e0b00ec656465983761962381c32919d11bfe19d8caa8dfb0cac68046fb8346337237bc33b19e11bce2f7840c8dd3112c65c46c58e9e1ea235cc25b1a2109f6191827c85af1e5416b46218382188235ac33b19d51a0e12b8c6c8a5317f42924365830a14a20dbc1b719810a460de8290839306dc0e4427b864609ea116c1bb045908ae0dd822a83c706e40f14355867e0d9213cc32304f1073e0db81ce839706dc0e541d1836e074214ac1bd05290d2619d8348867b0cf41aa46398d0618e2340c6830d0119d634186748ccb1a0c33246258d0618920bec6c502f918d636286348d3f1b1434f46778d8a1ad2311c6c50c45192633b86488c3b19dc30e46158cee1852336c6770cd9003e35c800e8c371ae430d46e78dd21b9a34ec6e90d391976374865c8d5f1bec35746e38e0a1c0a359c7050d65)) (q (ReplayFast.packedGroup 6 0xf3c5708ad11bee1a3c30e8e9b011e2b340ac8adc869b29a455186a91d260d3457083cf150a128c12b84431532373c36f861b0d0628da1a6ce9315460f1c5708443079e10842428ac3157a0cec1de8ac1069a1a2c36785470a5a130a2a3c3cf05662b12261c5970a8d12165688ae1077a1214374844309860acc5918531161b0ab457946e99d2a2b82261c33b094606ec3744485894606ec22184850676130c5598b1d0a5a1ba6680834c890b128c12b81bb08862c1c7448485161110865708443079e0ef41598421157a2c1c7448b09162206ec12b84a3090b0d042cb852d196110861e784210ae22b12210c421090a128c12b803308861bfc1a7868f0c3a0fd4724442184ae00cc1de84c3163a14b421044c386761ba4654834c890b0acc5934421894606ec221833b069e1a1434484210dba12142614aa38d522b8453e8aa3161a111474b4b0d963e00cc5864b1f95c21aa453e8aa3161a0ef458f82b3165214b42b88d3695730eac6754a2f87e228ba354ce93079e1aa41278ab88d5300c457084490d521a3c1a78ad08d532b8432486a8804f009c51f4e9b959a094c55c4e99871a0cf274bc2b316513a56234846705662c52244c4890d0d3a4e70e8e91878e29a254ac4ad048d2a0623484671502342454a4e8f8ae2340a746c40708d2119c5308e8b9a1229d26c7c3a3015a363a744c40708d2119c5578d0916053a061a98360962b101c55a8d09162d2ace203846908ce2acc6848b149ca712b42754b0f8be6354a378cd4f0a291aa6224803103a1122630284888d4f0d2c587868e867b012c236833c8d33100c0b843678946394c378400389421a9c35486990d160d9c0018c948c1318243454e4b8722040270ec08507011ba612b86e89bd3113437f43cf880a101c1e6c081096e0dd21c8c62b0d160d2a1c7c3cf079a0e441c78cdc9ba700640534db9880a2c2a486c2d105a60a6c0f68440915722ac1f883f51219364e22888c294e329c43474d6d815e36e2679cb21081d329e26e8520994717cc1d38cf71643353c28b4b0f8c5e040a585c34719e52bd625583808b4f17a42d34abf86320c4c4794abb889a3a2a455ce1d1155122e6f4848a954305fc6b64a9d8b060f8a54bc06b01192a4603584a106a91bd665381530dea320c6514a8d8b0a16d2541c4691c1529c6317810094b717442e485590b69296611a814905fd294e0d08dd29427115401c8a1294a3039c29883ae93d327a4565417d82fa1b324f4ca8714a2296401c845513d2092c126825b14a6393452d4a51950e29445674a63801a0a52528c03908aa2944323868d14bb115401c834e94a30744125824d1c9e2ada509c24b13d1272625184c68cdb284c1f8894a8c7f0a54336863e8c1b0c644e442278c1a1a3a0e4c1c9044e2a1a20cce890dbe131a113ca51044e0ab420c8e57159e299c56b8acb194e3a2437a4a51855e2b92113c2af15ca2b3c1138ae2948b098c72742278832089c52a4a3b8ae227fa113ce6f1cae0ab41138a63157e00dc0728a45020204b451d4a458c561a2c1a8422784d20cec5338ad7006e14b40728a67154e06e4194832b147a011c09681011ca2189c72586011192089c46c4a35825a230a20cc41908a22b3a20cc1c9064e0ca45228ae50a720aac15782b101ba297401b844d08322a9c0dc82af151a29445508e81150629c4313837b152e01bc3008047146929c60818157078a2a72522ca91055e2c3a0e4caa71b261154229844f14b22c3c58582b11d022bd45388abb040200d4590824d0392191c6418101025a2912745c34f1952130a590c0dd16413a263468350994f14b46534d939b262b3a743c2db05ce23626c9c0391b263a161008aa69d0715c42a54e81864e0cac2568e668dd3128c3744e7f80420aaa73ec0611a1a122a73dc06f094a0e341aa4e5f88ce122a349c69306a92a9e5538e7b1cbe0d8273dcacf1cfa11541948aa70656326410a8e7b03fe364a73ec329154e0cac64c8215150d39ee01c802d146939e621a82489643039419383291cae0aac29c8b209cef00b41a78cef00c139d6138826b095a0922739c213005a1a3c34386150c0a018c1708d029ce30b8417389ba9cb70c9c194832b0486396c1204e6f84ca3932736c2bd056e0c9c1948e3f81da0aaa32fce3f0cbe09f2735c6cf0a9539a6024812d00c5399e03a82489ccb0c9c1958e63896e02041244641894a0d520dbc4490c8206da0bec0af02f9398641e82db1081327e0718c9e9cbf0ca41958e5d88fe01540fe4e5b885a00640fe4e5988aa00e44f44dcf8a1a130a4f4cdcf03a123764f482e111b9395e19383291cab03cc29f82aa9ca71b7426349fd94460b844fe4e51864e0cac19288f311ba08944664e4f864e0cac72349bf93a20b644df4e4d864e0cac6d04e4b85b60b64698c1011a62152a724c069011d391e03a8240993f040464f81b69c8b00d40808c9f039d390e2338d028c8b1b3c3224e418a5e152a71fc4f10a2938f618f857b0d91364601c83491b22073271dc1c303820a1a6dfc53d1b7d38e62bd85a49be300946958df0839300d40e44e3785120a2c11981e9088138d60c186509c6712ec1c14e318b9217642904393835602b41c9841082e7026c0d781729c5f00ac106845300c632f665e81ce9c5b011c016806319de0d2a715c14d0b1e0f9a6a1c5e91a85) (q (ReplayFast.packedGroup 6 0x3b56512895106262832510c95507e22882769ca6f0e053a760c08e9c9da3074c1104ecf813a0352766c44d1ced3b1e2ef85d30bba172c7634ecb80e601c40cc4ec989620912763c47903f93b1614b8d0f1d8706241684ec1802609120b7c09b035e2a840b74de382fe378a75fc18b060d03460c080d098ff31fc71c4eb7829a3ada75ec3f1026e328275dc3471c5620b26f8c3f51be22c0275cc4b104853ade1fb8cca9d6b00f42624eb38ba6172c2da837d0b6d3ac614f8c928fd31d7417087e89d5f1cc417087209c13070c0e081c51c113ab60e081bf042d3aae0d583a308213aa629c8d0e9d4b100c7524ea799c60352752c4dd102d3a8e16882cf024a07e2750c14904893a7e0a18cca9d3b064406c4e9b894e13aa74bc1411d2b0a5c1814e9387fe05d2747c1c1038a0b3a746c4b1004d3a2e2e985cb1d130ff42db4e838ba6172c2da446f88de127a52bc50314ad3a0614f83029ce3079c02b4e6983ca0a6c16749bf9ce226fa72fc37d01a937b60e283470a7e11021b2cded03ca0d923a8c7510ea611023e1c7c30f8a1102721c29b05a132360e181c1191938de2ad85b69c4b01e41224e2187fe0e226f2cde51c71386e24c8df687f70fec6b74df789b2148a2d3c19d0bca0fd46f285a69a3f347c2074879874e0e8443c4df199b610326f4c5ef1351378617382d9140d36661d081a71b31374e0f282189b9f0a5c68743d38abe0f4a6e6c5f3082136ae2f98408998301246608e5e81d303a40934da7813232226ccc5f30a1e1042231c55d08c536460788198936326c417388c68cf71acc33d4637826e18dc7024d818056011c65eccbd00c135961ff838690cf21ac1d088669abf0ba447e4d459182265416c89849a6f0fe42d94d0d8b261532681c14d060d340602a81f880cb33bc0324cf1808e39da50dc3a3143533ae2f781a7082133460088dd2999b00b46f448c985b623224b2c96512e20b8445940d183220342660cd0d00c132c601080a68c9b0ff42d946198c3219324eac3a313a9327e67786b4992705041814c8d816a0a12287c6c10dce143a642c1af01b131d606d82948917122c1a74227844e0d3a5e3c9990636246a354c0e30d5128d62238a34965338ec6f84b278a0a38da592c5d319092c8e0d38cf0963f07146e6465984ae1962381c43b0e052c762228e828deb112c37a4b1b87de386a58cc4551b212c5601a8c9e87270e8c1c9465f89e2197a584c3a519a12c060d18e2494ef11bc53b476383461d8a527c1ab149d2bfe01a81ce95fb113464940bd817a31d2087c3ff021d2bc60d58d8095a70c8c6664aa984ae2aa2537c12514dd2b1618a8d649507082c54142f586260bd2561c1a11b552b060d18da6957b099c6af433b81ee0cea559c0b719812aae22386b4955301a4115c4a304552a8e228834e953f36641204a9986da02ec1cc4a8588de11c42f04a8187ea351253fc07500e20a2253ec189030205ba53cc4af06e929de2538457088129be0f582d294cb084c7104a61835e02cc0cc476387e210323b0c7610ec6110252bc4ff0881293e05583a7191a33da51dc1a30bee37821cac0ad074a13bc1ca4a2f80ea091a40bc5cb0ba616ca06bc0b70366035a374c1a302bd1aae0d181608d5314bc14946838bde069c35583d08c7f03940718aee8a8f101429b83b68a3f0b7414943d787ae120c74044c38bde24d2260ca9f02ae2a3a242c33705ad10860148e6887af2b4c2038d0915510f3e32281ce868300d408041bd8d121b7426041b988d2119c1e78db9037a06e41eb80e506810f5e2038ab11a122c4a0dcc1b914d10f3e0dc8e8d08ce11a41e78aed01c606f41a0c41306810f3e2348413080e34245558a3901c60d0609688c31d1106f62038a491a1228e20dcc3c9090603dc19d81b908d2119c209841d162a15c474480391a6d06e62038a80804f01d4122400795c2001c013833b1d1a06e41df8a7b14e6111c1be8a7d06f229dc2508341055e29ac0de85310c7a1a3435a8a3283730cec53f833b079e2b842228e8d004e001c2ee85cd06f20df453b8a7314fa147c53c833f094214341eb84070372205c530838d1d150f5e31e868d06910f3e202852d0a5e29ec5858a6a869b342410f433b878e001a013c02714ad001e2ea85cd000e16e4534800706760acc1a68b29164e1674580434d869a165c2cd8afe869b2c942cc8afc867729a4570840505662b74573857114620fc4088896280cf28bc4b04007804e001c527826900ce0cec53f8ae10baa17340c3818f02e229bc182833714750cee0138a4f06f629dc0338a65094a06ec19f8ae11d1a0abc5358a6f05de0eec53d833b088e29ca19dc0e70a6218fa033c269007a01d432e8187031e05c466a84c4800f117c2ee85d50b9a001c2568265056616dc29384ea800f0f3c570833b088e295c033837b130e001c00282b3055a0d3458c8ac315662bf45938af1094a14bc177863e869b111c1eb83bd06921a14352834c87af07fc573844706921a2c34386cf0c0a2f1a1e7c18f0baa0c1457085cd157a2c2457b82b3055a2c442db8aeb0b360bbc2b88a1880cf2b846fb8a570d0a1a1c1bd89870d4a181415982ad03fe019c5598e8f164d019e03383bd069b15c458d8b2315e60f5c5284067888e340c721841d08d234dc58a40279d260d340138405080e12ac1ba806706ee) (ReplayFast.packedGroup 6 0x32a46cdcd491a1134ee01b8d3a92070e8c4814c7189f63b82580c0b505151c2e2568267145d1b2e19085610d99078e29781e28d731b2c07f469f98e2341233ec6b917ae09645c2465988c20772329c1fb19320134144463783ca0a2a311c255098e194c67e4161826a0c4c0b0451587e618da1c2c67f0d3e0e9427780ad1b3602b41d2867f0cfa188c37380cd0a2a021425d83848acb02d464245638ce20fd42bd81351b460c4c71e8e390e162c042b185650cb134c629680e51a613df64fe890e8a8b0c8408d8638897b151425e859e9ef706241814a538bd604dc1f98a529ef3322c360840a9eef17f419a4f7587462b02740c5891d010bb62c282ec9ee73cec6744661888e39da2d0c4bf0af608942d0866119f53dc620185ba9edf13c4590c5f31e920e9c5904db78be63d241d38db69e73039c79c40e981d20662783c3811e8e0e22368c6d11e0d357e1728d5e9447243c1718a229edb10b4212849e9ed710cc215849e9e87070c7a14e7f85320b32464c4351cfd1b4619688c882ab05545b3815716ed0a4e1a48d351639078e23482c104121234368864b01b6078c00582929ed300fc6764f6784ca35d21aac35514b90f3e22983cf0d293d962fe85209ec70fd40d18d428d67060419b46ad8d661ab27b0c8e70a4d3d7e0d980d8828f052c0a34f5d855e0c0a7adc36906fd3d660a6858f06053d5e1a28f569e9f0d1422e8f4e828f051c0124f5786d611026f7c3970732174c6f74d89829a36222c5c3f907c5161e2c3858b08813d5627d86509ea702dc1ce4f51807a029a7a7c4ab08811a5e35086969e9b01c403b86508273083c57f406d992e01b411681390c013ce629882929ce7100c79c4e0b84ca1972701c469008e1a14739864b1c15136e26784da98e731cc0fe46a3826a380c6d146898d461a22299c5350a6617827a5c19f0636022c0b04c9d862e0cc254bc3190dd113960e982bc89a7134c272451589de0e9428a4a91952e327454843d3823a0f4a7a4c5f303560e9c2084f4789560dd27a2c47b0bc13d0e0e0828c9e830d141c34f3f83520cc279ec4f10d913cee211842d09d53ce627485ba9e6f067c18d808b0c6d3cd625484ea9e67124c24c8cd89e63156c1fe85ba9e5f171c19a4f2d814a05d2794cc771839348e2e985c70a490f5e07b8d22820b0f5c57040ff820a001407f4cf38be6068c6794919861a24620aac15502b22e724f0c0811cc627840124f0f92362664189898a92c30c344b04a258be617a451246f5805e1bd223ec23508f93c1625d8f0e9d6317ec19a4e438ad2390a734c5691cd134062c48eb087f7160c1fd4ca988fe3402303c11b0c0d0ece6ff83b298fb3c146e64c7b99520d22127cc7b1e5231f41278b849e572f4472c8c2c9b5710fc1c0496992d225ba6aac451006e35526bac45f03b935462e98d748de317cc3788daa978317cc6a88514969325fc185891696830a5c68e450f8be6143c2074b33969208245a04b2b966608245954b4592ce22cc1738970967f116c237420184022f0459f4201978208045a24bc1841a081c5e04f2998f6094463e4f0198aa2d6c1088bd692d30e844b446ed9ac61bb4780464180de1902793cefb139d3c8679080d49aab35541a74f25840208345a14f2381ca230a790c55b1d651ea63d4845308aa30da6c0c2031b013c762868b5a9a2334445ac8f1d167134467908d1117793c86108820317e93c7e5ac820f16713c76108820516853c6e36786958a5a15321aac69506a93c665ad8b3904a22d1a78bcc4704a2300a78ac21119793c4e6038c23049a2f52788c5590aa6239a474c2db11d132f60158cbc80cb1ad401680649b2307146c84bf18092011c5f84f0f889a2f7a326c55b0c993c265e8825d16f931be6378f089e1b2ff41288bca97ff2f341288bfe98df31bc604824d17ad3c2e5fd8257184931c61298c7118113c265fd8c2504a22f22783c9bf11993c162f98b209deb06fc0ea802493f70b844fd48c9937e232446a4ee59dca3bd277dcefb12620c244a34ee585ce3b923f9c2251ad91fa63f487f28dd304dc1f886e89e0711546784ed7970615c45c347e99dae0b9c3f44f018bea145277fc3c70579353e6d58d4f0a2533160d685f70822331432d45118dce144277ec36907313bee18a830b1389369e0488da6921b3a3c4864ea19a3a3a846874ef9862a0c2c4654ef787d20eda77ac93f05b222ba33acac10cea368a779c8f705b227da3f9c7f30ed12526779830d06322522779c96306162862449c851112501f62ef85dd0962092403e807903313bc60e181bf04d53bbe09b8b228097012c0f14e93822a1aea444c11102e9214e0888e928e231794388485190a2214c189888898ff31fc6d14851861a0c6442848df85ce237a4a7c3ef129d3bb60d6841089cb13942204eeb8dc6167a6c8cd9100493b0e27483fd05d9398614b8ec3060522167758e6105ce0b844424eeb9122212416c88869dd30d6402b4ee7866e06041694ee5914e0b6c4514ee391e60b6c4724ed78fd20b6c3ac47f3901e0b643f94de587ea379252cc29714b136462ef85dd01de364203ec07d1dad3b8623b835c9dbf02dc1cc4edd88aa39da6f0c0b300ad32fe0158cbe91fb23b416d88fc93fb37844fe4edb835a068c0d388a69db329bc6ac4ed78962092200ec01d003200440f58c8900ad)))) (q (q (ReplayFast.packedGroup 6 0x2741d086751b5a3e4226fc3a5018e387c408801f098620347d28807085210dc1a183450f7213ac25f8c6118ca0e34633422f803e0e94063811b1c3e2044261880d0bce1dfc2148437068a0d1c6c4880b026e0fcc11787b909d612fc70287070c6a0e0c04286aa845f031c08d83a51c3e007c40884c3101a1dfc7d28807068e0d146c4880b045e027413781a3074212ec58d401f818e046c1d28e1f10221dfc05a831306361fd43dc8d7d045e0a142e98301052e007c0e9809d04d5130e1d280c70236387c408877f09860c4c18d87f51a9a1ee2261c11b018e0e9470f877f0346352c1118811068a0d1c40787110d7619c42618da3101636243fa44c383461c4435e86e307ea17a41a284c3010a137a2b1c75d1f4e1e321d2c0c71b923ec408d877f07e2068c0d88fa5100e0e4e25d84dd101a13bc1d08bc083630d14090c3fd06fd046e2b280c78726031c08d81211a0e0b843c541219a0e1d2a08dc0c707261c3c2b183ed02420e942fd811b06ca3e947bb81b1066d0e9631c83651eee0e943d082e9105d0e967d283a50f2e0ba440e43a58e620e946838772874b0e9405681a500ba033c64586c1081d1cc62f185e71a661e320d8c1a503621e0c3b98789015a017440d8d408c73341c3bd4121818e1d2c6838392823734fc3bd40c787261c3c2b183ed0e621cfc09080c71af63e9408d8821100a02b418f81351eee0e8c41388310be62c8a08dcfa502360c4c31c87ed06ca34e43cb463982360c4c2bd819f07463e44560867509761af4111863304de02140b0411b9af6067c7d287f90fce02b41b283a30f2234bc56040c782421cfc6bd8563033e0fb47d28345068e0c8408d8639018e1fe405683a315821aec3058131026e1ff479783ea818f046c190819f07da04d418985e9194237c40638c1c8c73067c4108805015a04d42a286c719ee3ddc41841218ac63e9409080ad0ebd048639f8d7b0ac6067c1f681210ed61d643ad857b062604d47bb83350ece17247498cf6824335ec09081350eb504867d281210d8e1d7c7ba876a82430c840cf863902421d123b0c5d9050d1d1621d8429086e10c43b0473f8ac6067c7d2873f0f761f1c056874506ca1ecc1d18ac10d8e1e3c2a287528f1f0d141a38137026a1efc6c487b68e8b158c39f87c70f1e3e943dd80ad033e0e8c56086c11916033c02e87528e7f158c7d2808b029e008c00b80a70e7e208418d8b768e7f022c1d18b7c8e6b0d141c147319d620e4a2b1c5630e4f3ddc3a245638ac61d1a365c6cd0abe1cfa2b1c6cb0e6a0c7c2f983ed1a0e1c940d18fa50e7a0e8420786bd0dc618cc36186bb09de09cc19c8cf30e4e0d9439885630ac21d2436683f90afa1d02365c5f307da341c39281a31f4a1cf41d0840f0d8613bc7578cf30e4e0d94365873099e7121c6794eaf868e0d146c487410af21d242fd8eaf1b9e3efe0bf83368e1f0e4c38787470e423abc17483650e4d3ede3928fa10e811c3e1c98d070e1d3ed62f785f3105d3cde05282708e1f0e4c7ce8023002e029c7da8fa51f723edc0cf80851f7e3cdc056870f1f823eac0664fc187e220a27dfcf9d0046005c0538fa51f72310a7dec55b0b751c3e2fe870e9f773ac47da882c9f730d141bf84e110370e8c1d3881a9f6f3e943c18023002e3e74053834506fe021425d84e116121e227dac345068e3ece6ff83e31f5f05fc2e3833693ab0c4c4ea4fa787e220b279bc3f110292a761a283471539389e2778b0e901313cc560475d87ea0fbc3c346018c02183c03144df9c6638121cac55f10110e4e1c987391f4a201c1a283a3072a0dfc0d583470976138426e87b9102217a43ae86bd0dc6137c3bf8fa110160fbc2bc859f1aa7150c55cc1110795137e1fa84de8ebb2b047138fa68e333e8440543959f4a201c39c839307460fb41ca84bb09c213743dc881109be1a6e1ff877e8d070a5c15b44df835617a420786bd0c660d141a3831b1e963cdc7c88131101615d41f5439587fe3e94403873907260d143bf83950706137c0428e0f10210e560118017068a029c1c14393901a3e9440387391f5e203c2f981ab09de0e941a2875d19d6016402d86bb0d82354c1c9869b19161b9c25d84a1072a374428b808500d6119c22183870eba203c38c833910121a0c1fb880b075a2ae27d7cfaf0e713ec62c5880a9f5f20347d28807074a02b47d6c1ab019e3eae64586c11e91162e1a283470b06162a7d2c5071f493ea63fa85791b12202a7d3c80b1f421dfa7d2c343068a03041cf4c0f831206040b84be586860d1427d839e8b7b303c2de8be4981f093412d8c0e9f4713ec1cb4fa1828637fa6b6cdd11b1a35b27cfc09b1f3b0d141c04f9b827a041c0b84f99836205c27cbc6551bf93e5617482e5120116be1fe83ca8b5716bc2d585e09f27117476a46898d120ea27c8c3f5034635ca7c7c07f06e90f7e1ef83ca894f129c25485e09f1b139c26a84409dab141422084ad051131fe14c80f4942f129c2568d6093ab17a41fa8c7e92c33b544b089470632285a4b0c30b12c121ee4ea887a93370e8c4cd4f8b8306172c144437381760dca7c4c5c706092a362fd8a8c9f0f091412084b506053e16131824480f312b403c4f83806e0d3a7c0c27319513dfe2e485d90a4d298e1778a63045901e654a824300f20a2a770c37d02e10dce1b986509c73) (q (ReplayFast.packedGroup 6 0xc8c416840f1bfe33d409887490156182a07cc5ef0ec63eea001c54302de0f14001801f01f205441a2834706320fd43a282e70aea15e41f1876481f30d141a3878b06320fd43a285750af20f8c4154003871e05bc1e28543068a0d1c11783e30ac6000c08d8d290d7a1b8c07c878b10560c6438340f981f20546173874a81f30c6438382e70ec9000e1a3834507c603e42f4854300060cd42e485fd02a21da43b2874b0eae1d9c2bc876306260c8c27886bb0d92157c2b086ab0eb105462fe8347068a0f8c2f4843b085210dc21881a7081a1aec35e86e30b420c4c0a981510b7a20ac3e187e1105e15e4527859f0e8e12ec04e83868d5739843fd45bd8b920b8409585bd0f9e39843e545bd8b920c8c65080a9015e31e43fc8e610fd916863c587790f0e1e241d783230af23cf22bbce59167915ce3a5875702a615da117c5430aea171c1178dff0ac61d142b9874b0eae0c640a9811b0aef33d43908e0f149e1d7c06387668ae7150c2ba87450b8e17a40d3840d0d7e1aec35e86f90dc6167c25d857306320cd408d45738ba615d43c5877906460ebc364857305ce13c4241811b1eca1e221d7c55f0f0908be2e985750bd20d0c1a2813103160e7c11783f50e961e2c3bc87850f06069c191811d0abe05f2117c17f0b8e15d42a18745066e046c18c874b05ce1e2a07cc543004610dc12583af045e03e400f811b055e0914001873f09eb0bfc7d78300875f17a41a18345068e0fd43ae874b0f1636246ff83e3034e1df4098818b0aea174c18f839f0f061e1408e855f02fa1de41d2c2e7003d05f627a817c81f3092c2f48023086e0d141a3822f003e0914001831b0b7a1cfc3a584bb1b12069c3c3840d0af21dca001c345068e1d142ba85790aee0f8c41587870eca169c07c8c5f18c631a400183ae845f0d141a381ad062e34a46a186bd0aea15e437183e30f1e1d920b7c38f0a860ffc07b8fa102de0fbc415876505ce1dfc7d083ef0bd2007c08d87d91f3205d40c58141010a026c3fe822f062208942d08d6d10522f9440a416f81ee17a435583a50e6210340d581a702de1c82398cfa10bd21af4371877b0f1e046c7cc81410e6212fc38c85a3062236f4400478f862e0b9c383882a8ef73e843b285790b460c4418b875b023605047cc46ab81ee3cb21d2cfa10bd210ec214843708621d443df81a70af2103435e86e30b3e12ec1d2438f878a0e3c08886ab0ef62ed43bfcfa107de3cb43df477b9f42008c21b824b176a0fbc415876505ce007c08d87d91f3205043fe8225048a2e5a355cfa10bd2150c01184370d56092c1888317003e046c1228f9902821ff43ad857907de069c5cc840d04aa1dce77586bc8d571dec0ba8fa1087610a4011843708620d141a38f2d0ea21f143df877307de2eec5dc8bad0a621aac1738b99003e3e123bdc1751f420abc3bd80a50ee71efc1f78773176d1dee7d08429004610dc1258311062e007c08d82451a663e642fe814109d61ff41f785bc871f0f241c747459ec6350c0d3874a871f17a41a18345068e1d145d88baf14da2ecc5da83f50eba1d2c6ff83e3034e04c40c585750ba60e7c3c2838f0f051d163a2856317491dce72c8b908e8b0d141a38d891bfe0f8c0bf85c70ee60c343a247738efa0c643a2c33702351cfe18d83110ef91ce63a4840910411cd618c8a528e63167c38cc57b0af21ff2387c3ff07fa1e32383c5790bd6168a378c64b00951aae07382ef052a324467e469b82820bfa31cc11f0c6b0e9c66745659e42358226fc297059e0b342e88f7a898711540e6446d9f4a1f82207c345068e171c2fd83e310590e5664f8062809711b402543938ba216d2117c3ed07ea0fbc7db412186420c8c3e5411b845e046c408840907261dfc0d181208727162c011840301363c1a090c12102362044011822f0812162c40583ed07e20e547834121845e102408d8811100e0d141c9812088130d0c1a28ede845f046c408840f153a202c2048085003e08bc40687d30e7202ac01184370356130c52780cd07e2187c3bf8ce1014a33ec12287b9044a137a207c409010a08bc4068739003e1f4c1f68a4e8813102420744df9b8e1fd2207c739098606ac00f87d3045e20342788f4109762c3a204c11b07fa2042117c11b10220d1426e83830e72046c408822f0986100c3bf819f07da007c3e980ab010a3de4066422f8236204426e83a4836313740d8411b8236103c117877f07da0fbc38c411b823612ec1a284c308121ce2261c3a7074620340638806881f17a400f87d309861ce405581ab081e1b0464584df010a033226fc11b09761cd2261c11b09760d14204c383045e0e5604d877e823717a4117877f072a046c2618fa110160fbc26f84090b3d137e261822f0efe0d1c6a944c3845e1a6a204c7070d86102208dc11b101a08bc3bf80c7100e0e8c6ce873882f70c440bd411b89be0fb4261811b003e1f4c27886f089bf08bc3bf8fa110160fbc261822f1f3e1dfa08dc343068a0e8408d44c3803e1f4c278873903560e9c5e043a5868a0dfa1cac345068e15ec7d4422f845e203c2f28395003e1f4c1918345068e068c1fa840d0d761b0c3668e3d1f5108be00f87d306860d1427684f5072e201a08dcedf100d031e1a183451f45007e1d280c70236387c408822f0fea15ec3bf801f098620347d2880709be) (ReplayFast.packedGroup 6 0x6fc0e184e904d90d0e1a187c90eaa0b843ef4343838a070416782cd0b921aca117c14d045d0ce63f1855b066307140df82b6863b07140e18d1c84af17442e48fbf0605089e228802d0582089c025402786060bfc25a8026837b106c0de415582aa349a117c1c50386163c183422989c209b20d8c263044105f6348864082df363413e412183a6085a07dc31b1bbd035e2f4840c818f378c6e740af805a0e5200fc5d10b6d005e363840c8007000c00b81b11f69005e07d80af0e8e005c7558f49018e207200bc0fb087610a421b843101ae207400b81210f85005e07d8017003e1f84057874701f2031a06bc6c1191603ec00b801f0fc21da40578747034a000c1d181210f8a03e46d4808b105e02143c584dd01ad0486001811b87fa13a47de4017815e03ec0908017103a1d1c08d83a7018d048607d80af0e8e02b41d1811b863a03ec3b480030b1620ac2fb8121104a3bbc3c540af81f610ec2148437086202bc08d41319e422c02057c0fb02de02bc3f0801f0bee3bb436386810ed2069c0988330815f03ec21d8429086e10c4057811b8f8605bc0018dc9023617dc77686c70d0203ec3b481a706621b143f4855b0242074c15b82971a2902be0b780fb0ed2069c057811b0bee3bb40988d1682df03ec0018343068a3b7c40e83a1036220ba057c0fb0ed20c8c001858b1056102440e80af024219ac3c58fb5026e0fc40b7413181f6000c18a81210f1504ae1d08e2681f7000c2c5812b02621d943a5855b026e17bc1f880fb02fa000c1a2834707fa0f2c07b8e1d0df505f61a183451dbe1d7c0d883a10ecd03ee2c587650e9608a435e863303460fc409b855b068e1c8407d817d02b903ee21d8429086e10c41a2808501161d441fe80fa845317bc3b1413180060b9c098417d81ee16ba098ceb1023504ae001812188020d1c2ad8ab881f713a41c340f9835636da063c0c7105d035e1a28d64804702d431b40178e8e2074055846c800704c400b80f90006035c090801f02360fd42f481a3081a1aec338814f067204ac415871d0fb20c8c01180f701f605f438c87fd06260bd46d181350e8a14bc11486070c16387c055874082fb057c17087f082bf0a5c15c402387ea17a40d1840d0d7a18cc09787fd004610dc17482e10f321fc414b82b703a60ccc19a824502a305fc7c4412f86263482095c345068e0fdc7d9412187ea17a40d1840d0d7a18cc1a2834705ce20ac6c483f710060f5c1e540d787ea17a40d1840d0d8e1a0406b8ac30235035e196801f026e15e41fa85e90346103435e86e3004610dc06b824b063609146f885a504ae2fea06bc32d003e04bc07b83f50bd204dc06b812b02be054409080ab05c21f2a0a8c32d003e0fd42f481a3081a1aec3388f7705720af4147829703a60bd440087910c6a1f3a090c1a307ea17a420686c70a8a04840a8412b865a007c0958e1f0e5904ae1fa85e9064605f40958ca082fb02bc0548343068a387c1cc873c81af0cb400f843b085210dc21887e10f860c8c0b780af0156207406b874682df328408e8824825f0fd42f481a3081a1af43198339152e1ba400f811b06360c4c097871f0fc2200c70f87470c723ddc4174151994204743f7412f8bd20fd409b81a3081a1af43198a97003e1ba418d8579023605440ae80890d761ac4655806b06260f6437186bf0d5e18c419c8f7702de04741e983ab075a04bc0648059018a328419185c30e2e1f746518bc1001e12f423384a10c7905be19c871b0ff6208c31c87d482bf1ec419180ab194204743de415182a2387c39341518bd210343618e1f0e5a0c8c27886ca8263005c07c83f50bd2068c20686bd0c661aec358800302be1d942bc813702620f643908151152e387c08d41518ed20fd42f481a3081a1af437180e502a20c6c18c81530ea6046c04e80d70cd61d7c3b383a1097a230c5c641518bd2068c0a88df082bf0d141a38d8907ee1d6c1e58313026a03dc0af413187ea17a40d1840d0d7a18cc2bc81371e9604c40428151152e1ba400f875702de0c4c3ad416f8ea61c4c19c83450c721d9c270838282a302141fa85e90346103435e86e3068a054c71985a482630fd42f481a3081a1af43198137029e24d40ae8319003e046c3ab8573149e17f43b340f980060d1c09880f90e9504c60018347026203e43c54131834e005c17382e9003e046c68381311c3e1c92098c779075e1c542f483391eee1e242788db71e92047c35d8e3d0ef903e608883ff0795005e00b870f068a0d1c07c8137026a20b46c4880481f31dac0d388330bde005c1f6840d0d761dac0988833034e03e41d287e481f30c8c30580ab015e1ce200bc76b106617bc0018347079603dc088878d01f21af431980171f3904c608e8826802f1e3409881a70046005c1a18345068e02140ae83f10ac6054475d8dff07c61d2405388050316174c18f839f104e20847dc80ad164504c609881371bfe20b20a8c0850f1a0fc42b18ebb1bfe201404e81310f8e0c3c0ad40f98bde069c1a18345068e1d8c675882d1d7637fc1f188051bde04c42ba831f10420dfc1c08eab07421c2c4138749106204742af8d4b02fa1f92001c0030ed620cc07c82e71a0e046a07cc00310661dac3c683c50bde069c173801f02361f941918827023a03e435d81511d7a02a405580af0e92208463c8cf482a3))) (q (ReplayFast.packedGroup 6 0x1a5416086ef01b63ce2113c4510d6a089c3458f1b15dd063e02f854b055a2ba41138a42820711546ca820d147d017e56883ed00be0f2c0818a691b7210140c780dd01c60edc5208af30a5604b422883510d721a2c0a786cf1a1a22aa0c7c407031e189c342810106a204b4526440794822bcc19bc12d1b25063e06d83370a5e063c3544337949a04b4725418f88a20d446c9868b05c239aa02fc05f0207040c01b802d1465040e5398029148d017e1dd854b07da061c0c78407066e29cc58380e502e22bdc0ab81030c5218445828a47009204b402f83a311510cde35283ed030e063c0b885cd066e0eec202855b056a22ac2608d971cb2092c38c81ff05ae04b4174829713fe290a38cc20d14650d061a080ff01ca1c62352c34b0ab60abc0c985db05a20fb40c3818f02e2173419b868f0c5e1a1435283bb0e5e29ec5358a5107de0fc41aa89548e5f0eec31f8101020604b40ab8a428d4f055c353454b86be2c0c2a583c9077629d4589803701ca1cbc538835f14ea00dc1a5472f86be04b4524454b86be2c0c1f68b1708a21cbc1e58a751b720d4457686850d16038c29780db0d9e364c35482e10a951cbe228835f077a2c4c397834f0d161b3c34a859b15f11cbe1af802d14911cb61f7891e8e5700dc35c44c187da297c5498a9b09820394353c0370d4d1ca62298d948e4f042c01247238a5a14bc3918a9a8e4b0fb41e547239b722a2a390c49708111c7e2a984088c032b8408283b387662aaa022c0450c011c7620886c119161be238dc1111f311c660ab8afa8e2f15042044715888a112455243df9b722baa1eec3dd07bd1c4e55f88a5061a229a359cdd303ca39a40ea81d7073e11b42fb425784ae398416885c70d651c4626684d908111c3e297844b0b32128c2a686ef192e036c5314709825a34c2383c4510b2e182464a47038b0634da37ec6171c911be60d580cc8ddb17cc28b46e988ae13aa365c14d0b1e3a52362c5fb1c6d1aae04084b704891a6e05f80248c7b0c5466346379bf20ec2269c4d3046e296c20440018002002c0804433886611d42398057004918d671583791b1112462bc83ef0d921aec06b448f8122034a209c4910826123a23bc4771e890e161ff8143070a0da405083808007000c4f0463180063b52310c0031f25181e0018f8c89a7000c26945f7800638022c3c0030b0d051e00181468b87000c7b045bd8006372a2d7c0031b1516960018f3289b7000c26d45a3800636422d0c0031e21167e0018da68b17000c486457580063bd200ec003003915ce0018ed88ac7000c52b4505800629da27fc003165113b60018e288987000c59344bd80063562084c003021111b600185048883000c59243b180060ec221ec003163d10ee00188e6886f000c37e443180061882214c00319b1103e0018c88804b000c012440980061102200c02f15210fce1f38f0687af174c293438783460e1a198c5eb06610ece1038e02868f10f41a34339887a0ce21d7c03909850eb623d835c87573a1454343a58bfa32ea09cc44902710e7e0918e7e872b17dc512437389fe0dca054c00304e602a4695438f8346347a1c3c5e91bc90e161fb83b286ab0cb477243478ad23b4a1a2c4ef1b310ce62b48702833b06743884321817e3ba2179cf25177a081c59c42f19e2e2f420b9caa102e50b1605b865085872dd41268b6881970174065422f97da2f241018b4c84530d7c7a940c1837e071415b83c9056902a611480a9191a0d1417883a3072a1d0a054c229018207140e081c3191a38ec38682850bb213b42e585d30e8602a40c581831c120c1c19b87330be606fc0e18737035a08bc394830918062f4412886ec845f1cdc0d687330e5e08bc19081c50382070c62d8c0d05862fe2117c347070d0306060838f045207040e18e3b050a172c0c18ead066e1e4a060c1ab01860e3c11480c10382070c2fb822f06720e141aa865b05e638ec14285d909da02a470482c50fd50e1611781c50386304c1778c0286730e54756879c845f08a411781c50382070c71d870d050a174c75f87fe85e303040e081c30e1a2062117c5f7035603040e282f1198e196c17987f7045e204c1f883ef0f02357440f42f387da0e12178c0c1037e070c19c87f705e21ed4778826d010a12ec58442f1837e070c1788b0904aa096c5e242f1837e070c129825917890b1619081c50382070c2fa81a91826300c5f982c385e20bcc16182c519b90e560e081c30e190e3e11481c103861c3411480c1191a0e3c1a28743074620621c7c1bf0382334a1a2c22901820e9c1a243878e6e1ccc185872286ab2bc4663834587421cea1a1c3f5198d0ce60e281c305fe0c040c585d31e850cc61868f3e818303042838f4284530d0c11487af037e070c19c833118dd0ce60df81c31aed0cc61a18229085610e419884eb0b260ce21a1c2290f5e0d0c3e88309062e1f3418e87e286630cc43bb81bf0386026c1bd872b183a2fec5e48c1b182e0e8c03784a506a90cc61be84dd0fc60fd46104229837e070c114834506610d1e0528ef0868b0d0c3e883450fc60e1c18c830d0eee0d1c3e64387870e1ddc0e281bf02220ad21c3c3450fc6150c1a187d1072a1f5c1c78386872b0d0c3e887db068a1f8c2a185f5045e1f342bd83f50b460e3e384868115850e1e1f98706868f07140e1869a868b) (q (ReplayFast.packedGroup 6 0x1c9412580d50ebe31ba344c24b1566126424986890d270f3421f8eb71a251a26061850b04b61a4c3448c1918361c5460b468996a62d443448b4e8f632f2c5e68715179d1a4e06a824b0e4a1d7c3d844a5894a01bc1c686931d311a261c6868914b91ec65e88c1d04b6311a3d0c7a10f62250c18889548f730ca4204875906763a8a38ac38d0e291ede6118b4d04162fb234fc69f1e1634123dacf0d18691e5e5e48c23169a08443cb47b388e215b2392c79101aa378c6bc84cd093a0f5c3928305020a2af40f48d248e4b03546bc849d0f2200f40df870b1a961c9410f47b186120c5c4a547af8e2622c23d0c31506360c3c508479d956e095457147999706097c62a47979792308c5a68c19089200ac660479397922fb45a68f03182d1e4624e82208f1f2adc1268a8685872f441268c0284b335dc161825904a62f0a3c6c67d17922ddc12e8c248b8717e426b85c28f17111c2218c348f130ba417088608f0f1d6416847859c0e13223c1c4570efd1d7e22d8ce288ab114422a8f0517cd0c1e18385890ebd1d9e1408216821302c4084406780ce0fd41f7895a85530aa401241e3864e06e40f187668f030fd44a7477f880e13aa3bece5507951dee2c78d028a4317e4290443989c613443ac442b887210ac275477986da19421ebc5c707ad1dde2e485728ee739741b0434b9cb6060c712842d06951dae3ac81b880bf017c432476996da365c5c647678b12102239dc73b144d1d960d388408ebf1634204475d886a129a3adcd1306fd1d662b585690811161e2c38757828e0fa23aac56111d512ce25981b8850f01e41434753895a10223a8c31b12011406280846d0e973404123474992a20c3c506474793d60b644704745805a111c660474386660cd40c18db48e830c142c681048e7f01d4013c02704811cf603980a68b4b03042fc85a50b691cee50082e112011ce65078311144d1cde22f8e528e6731dc2ed473183be2a9c19d82c9080e1022397c03d0e4b02441bd83611cba15cc2ec8723858a342211ec23d020b03040eb81048e3307ec2de840f03311c5622686890d691c160c58635830605c20b2c16902ca066214ac0c1016a18c427e8d4b1bc60a5438544b780ea12dc21f863506e91bc60c18f9a8ddf2f1c18a831712491b560a68cca8d73155415e46a98552102221ec099087a19541b046a78b5a0f3a220c0c10881122e223848a8d4b011c2348e7c892b146c24a444188820c1224ac0c1092a115c28e8295081118fe07680248c533a9c22d8df68c4f165c2ce8c268c47161c2d54621864e0a741ef80248c230a8c11f80248c033c2462345e1828e0f9a1f1c58707c517762e485d90a49176e4fe88fd1ef9175650e82d9140517365ff8c3a84a32f4c602825118a1040e27b81028b5712cc1ba44158b3a10522a5c4a30c45151e2c383e8867f128419f844b0a5a32cc65743e586e20f92299c1490a630514012452b824603d2260c3091989095e14b8256894f344c2568382891b0144026819882c7058c0cc448589f619441cd8e2488f3155431044778af60c4c7b14007800e11da203c007094d101600385aa81d3001c07443df800e3b2a1e7c0070a650d2e0038c728693001c5304341800e2a1219dc0071b7d0a560038dc0844f001c382420f800e11e2102c0071949078e0038cc28373001c2f04199800e0662046ca651e3d00160068005011906de1738992832f032437b41938a620a520c7c427093d061e01581b680bf0e8c4c94007947e001c56e8e9100be001c56e83b915b22b44072833680bf017c57341059d021022081c4cd0a49037612e8b1880bf001c1e28adc800f017c1e4800680bf001c02f833b15c21c541de80dd15262a6c552852d0525037600383bd00be0cec57087150372083c6ca8b11160e15c4296848d00be001c19d8ae10e2a1b5c36a868d0d9e0d2458e8b10800f040c003805f01ba1c946dc8a69025a2b84223818f030d040e0038a69025a291a06ec00714d204b452380dd00be2b840828209000e29a409684471b2a28da06ec3bb14d20abc31f8ad10d4e2b32003c00714d2040c202855b022222aa003c05f020604145708007040a112457f8e450c8e037464185470681040e02f8ae1000e11241f6820f020603dc58a83cb1b2a0f7a081ca6900be2b84003820f089210146ca8b110ae2044445783f11215001e5688103006e017c0038a888207017c570844715120cec003818702061ae40a784050ab622aa081c05f15c2111c08183ed079636e40c7c05f15c22934520857103c5061e02f81048207017c3008ad080bf017c1e4810316220ef45838a47031e2a4c0c3859b15ed063e02f81110792040c58883ed0baa064c2e685db080a065c15682d3155e2bac2db8af70582166c50283f11281061e015820d079d040e0c781ff0206017c0c985cd030e176c544819705a612120c7c10300be0f242a5818f154a29340cb802d156a0d2c342864b00960b04586418f8206017c1de8451031e065c54d8a370d6a1a2c36786950b362a3a0cbc47503820ef41e485dd0baa065c0c985db08b600fc10a82ad19da0b442a08c99081208cc144418f88a2017c1de818f14722ac435a868b0d9e1a542cd8aac831f1144081854b031e1c8c51b802d0d6a38b465c868505c21bc20c7c05f077a152c0c7859b08a20ab41138a4b1482) (ReplayFast.packedGroup 6 0x24f445382e112a5230e46187b704a625fa4cdc4a31575262e18d83150e75260e491891785c2245a4bfcb330426081c5f54967825a38b243bc87710fa0b9c41c495b83fe261c688495586760f3c15c495185a6062416981811c3106f61a781bd0915253e0528e20929706ac0d188348e5b0fd439645b5878a16d2480cb8917162dc41d98b2e9137226c480831111e51f2e4a582e30f95252e42082e5109125263de88fa8fc713f43f144b9856e38fc15e423980ee08e425c48f980aa16ba3edc0a30081017e473805f07461f6c4ce47af85920ad2389c7130f5e240418588f8928700fc6ba494189f60a547a68df2926f346402f491f84261e62279c4f30e21246e71188d292330e7405f8d70921b2f441068b549217143420949038682102247ec75905a523ae713891c83c71d640f148e7906e21b4173886491872cac109820716e522e66cb8b388ca711d432948b39eee0b5a44dc317061223e244bc1b9000e15b2448c759059d219e61a8c1704be2de242bc20d040e2efa421c46119c520ce22c849e851b062c14640ef81de0aaa2a7cb5b0a9308345eb44178a9e105c2a447cf8f9e3422418c98705791c9e01f81dc8a23044c39340d3897e069c2f783f5033a0c6c2d380d30d8215c42e08510905f158c162482d89e22c3a415c0b51c49209e2b183968a630e9c436423b86020c0c11d853090431c244b08827090e20845078313144d20a652c853105fd1fe621a87f8904f1c244b08487129120964b083a710a103c607883a1074e225a411c4f109de24da410c94912a5207e1ab8f56903b0e8c4e5474f83121d3a40dc39b1a11206640383a712050b666a283a105b120562868ba88d3b0ca4077869c882b143420a40f191360e8c51540ef81de03c23a4cefb0e923c9a409c2dd141120463f68f2a901f0dfc1ce8f8e901b0ca416b480b88ba101c2d484ea89672f2458c8c16887b17ec21e42d5895e12ca153c2a705a91ff612587fc8fcf1f9c01b803316cd201e42383a1108501f61cc83971c2a060c0c8807c8ed70ca43b548059f2e385217cc2f91cf20aaa3ecc2330fb11d7621684250eb92006400880391821f963f289949003357c51147ff9cc63d641e647fd8d56093a0c7c42f031d0b6645d898305b2264a3fdc18502d91fe621384ea8fef0f142aa87f59e9e0e023f8c9570746215a3f7c92113560e1c4c647ed90ce266c1d388668fd7158c1ce47e988da0a2a3f3cb79005e2e7a3f2c2e713511f8e70684fe8fc32f246cb8c168fbf2f2472c8c168fbb164410744a58f8e39646148c2b17de30b42528bfc8fb70b9c45d47d983e210223ebc7590b5d12262238489069d1f5614b83008fa717f4773474f830205b2308c1c30c21061e10881868c630304318434b84fe0d2a247c0b1091d17de71d85f6898703042614437818210da397c5890e5d1cde1318eb48e23068c3a743e584ca1cda0a5c14b07c90eb60608710835f14f40d7405380a60eb23e8c0c10049135e26b84cb05270304204420f83be083a0ddc451052501b60dd806c8d470c4c35144bd9d1e12f23e7c39b19511f3614d82b48f970ba444847c98c1a274217ec2fd168919ae0a2866a8f8f2f345e78bbd17a212945e147938a721e4a3e2c2d11d1e103a3c3c78703820b323e1c2e712351efe17282e311c11ef617282e3120916be74785ae8cd70304335830481e303c40cc47bb954e081c51e472f853e0c02384c72f0e110b6e4c5897f05b6263a397cf0f06320c2c4c84709924a246448d46a9853a0bfa335c2370d520c0a14acecf0cd61c2414a872f1a4a1eec0f28b448f7719ac14a86d08f630b9c4eb472f8e5e12743d8472f8a461eec0e087b104421cbc06a47bb843e1ec63848295116625c414a866b0e120b9c4b3479793ce0c344e343a9875223321c3c313070d16e62fc85b88f2714dc07a472589321022384c66b0e111c561e28efe8a570ee41e3852a8e130a5417e438d871a233236ac3f513cd1a9618989c08c5332a41b0460d92660c644f344418616183221ec58303710ea646b830d11950436083810d00490e3646b8319113d0d2659d8e5916bd0bf617e89d105c6235217ec2e505d223320fbc1df03ee083e553820e852b092c3928629075213741d483491bc6147422b80d50cd6124c14a8abd08820e341d480d50692115c28e8493052a2af4392850b01862fec60e82fd169a2f24654879304062fb21f5cbfb183a2fb460c84a518350d2606a83a90e4a092c1eb8de3069212b455e8a2f00ea349421e83028693378c1eb80d50cd61c9428580c31a963c4c1828349071b026c3d0434997922d343cb8449005632a40db8bec85fb0dec60c838d183506be17e80f1055504262c783ea81a717a46a340d1813606bc66f80d11542034c1a481088b3f167c06846a180320d721f5c3e907720faa1d4c3a90a451a5e44e88c511721cd445f420b884610b476081dc836f082c3524147917606dc4ce407f80fe051c1ba468980521c221d4c35f0d110e361c683a90d2e1902344c68918762acc344824b0e4a03543af8bd7188e1264249850b018630d452e86870d420ea41c68c3d0e2a352c21f8d13079a0de436a471584961c9406a875f0d5631ba344c35f0d121c52349c2e905c6254a344c24b1566126424986930496035434487250ebe2f4428580c30f622ce2344c6890e2b))))) (q (q (q (ReplayFast.packedGroup 6 0x13a42ff84e709aa030419482970536181c1c083611a361ef43eb83710b2101ce09e80c1017a0df4039810903a6117c0ea8cd1099210a43bc835f069904264bc8073817a04840e9813d1ea201cc1be845f0852132466881d5036a03040d78109024e0f7c2e785d70b6e1fe40a14109877a01cc1bd837d06520f7c15c854702120b2c24b8480835f02f409081d3027a3d4454c807100e633441be81b509760f2c15681af01d20cac46f41af817a04840e9813d1ea201cc39b82ff15320df41bd84bb06c2120c10a82cf07d6007c3d086ef12c20d141d4412182420ef415e4121817a0df409e83cb022604846f980710e7a334404281b5056e072425380e9058e085a090c37b036a030427484d5012e24dc2ff82b70a220d840908497091a079c0f58607035e27cc29d820e8a1305541fd44299aa23a6a1fdc7f1074e14243f843e185160a1c0c58d0e85f307fc4bf41798ef20d7205ec2f903aa117c0e9813d036a03040bc8381095613ac6a8801f017a0ef4156810b140621541f0849708510f8622f81d3095613ac00f894b03aa03042b9836d07bb0d341b040bd803e075415c83cb01e62c2c6f683dd07c20dc424b85b70aea15cc05e894a82f3075422f81d303fe04f406083ed06ee0f1c1fe82b91e761fe42ff83e51d3605e414b873105320fec4ff835f07d61ff444941798da20d5444285db131605e21fdce9b1e760304398821e85f307fc09e81b501820af415b8715077a044c085838109560be450182590442115c24b840905360fec29f42f98216044c1358e650102144410b882903d60be4246453f8ed21ee43e9815906a9042615c83cb01e62c2c29f8109055607ac0f68586885310a438b48df8da20fec46f46319e761fe431848df910a176c0d580f91c4e27b446f89f087f722141d385da827b214c052811106f60ffc1e580c1027a0fec58582b8827b044479d87f9027a05fc2a3c2bd0572117c2a38b0a941331746cb8bda940b0e04501c43f01021aac7158f47004a0d6470a4a0187ea0fc4518417189561ba20a1c37b09923bda09ec171027a050c1db497986be08824a5c773043d22ce2568ea11b41224e5aa8c39174231246168029084233bc551488b8ae2355242dc4f1161e1efe0d3894a85070a0c712442f885e15a475146e79c1a07bc2ec85ae886f346c0c784368a27200423483a7105a373436086e70a26216c24387bf13dd216e45a897b05ce25e2428c08d1a360bca3acc7590b1520a611888b28e5f224c428888b0616216a281c3570a060e5a0fac72f105207d420449ff817627f62b1865093ef31242cd8c4293e70e5c1cc804d1d8d27ae5ab80c91701278627f81fc93b3005415549c198be365c5ee495981760e724a8cb8f1b2e2e7a3bcc02501761de2447cc371cb22f62406c80d111d25265c78e59173d230e21b8d7f118524fe19383ab0e1124de04289e88d132ce40648b68832b209c3f58689032a0d0203ece6300f9240658c8a8691cf06ac4ac8e2712bd230e05482849167079c01248b186b20db4288488d935a0fd449145778aee2d8a40dc81b06c1027e72c8c368127024c04f80248e471c8c1b046198c3239223b0c18b030605b2153c761054d21560548288904b2f4c58c8c3090472f4c627821116ad0a9e21b828503220a9c05440838642020a406c3a1074e2232344c0c106d21fac34485908ffb209407846cd89e21b323eec823161d1a6e46283ef117d083e10781b8817702ec34d47d5809a0e723e9cc6b16322f8a3a8cd1b0c51007e2e4801e8a831d444264509874221521e0c3c10a81083e10785088f9724fc504831313ed020e04180248f7b0d0467447b997b6396462e47858fba07e23b5cb6b01922f6a146c0c10e5e0bfc236828c8ea321bc1898862800f001c204470d85ca22ba2c6c58d0fa91bbe4ec89cb061a270a350c7bd143a0ba44a44109829a0422344c18b05fd19f66ec8d848b8703d4219404b97de012c614453d96ee30740648b4c899f124c1d644c9802a32c2253c3df1be50e9625383a5114d129e18a8750888b15c4222868889330b844f9437386e61a82234c7cb11cd061e2348186874b0c5c4584239984e30942cb8c2083c72fb41038b4c80bf017c270852300be03047bb849d05ae078c24984990a36147426784db0f721d643b5853d0f09078e7bb805f01820b5c24984991a461774167829b0876102416b82cf0536078c253826e83c70b5c16981250472028c25e405f80be078c7bb83a5043e0b5c17e829501823dfc16982cf03220a6c14b84c90b86368410f82d712a2230c37788e7183a2d340648900874b017c7bb81e3043e256c4c382fd05ae03047bf82d3059e0a6c2e18715074a044460743a58dde1f820f1c52300bf127402f407996ce03245d0405f80be147422b851b09263ddc06082d7074a030425681e300f10e9638684cd0f71017e24e8493093217741af805f13821f4c1d281dd002622cc34f4601864a20321d2c5dd0fa619f4300829507060e243fe83ed074a37f449b49c18bba0bcc0ee801311661a7c4b2cf7705f922ce45982d3059e064414b8a9e80bf177467182f30fa6017c63747d385fa1f4c4b2405f99c6017c4bfcc2d1b2e2f4202fc5dd052a03044bf82d7059e0a6c02f8d13104d25fe2fe83a51b4924f6432884d063221ba439c83910fa0b84439435586aa) (q (ReplayFast.packedGroup 6 0xbea10dc21b1245115622a8bde8a27070402a80248a13272c496830b138514062e485d10b6a3712273cb4d17da011c60b8b4d0cc2308a20cc44b083113561f88a3a89a722cc72944b38efa0ae2258c4510c1112a62e885c71015129e3068317062a258a1f4c1ad07d112964e689d31ad624aa246c781144112062af875488fb1e3c565443d83ca37f2203c4d103d50fce40683a714350fa60d5876486af030401283e9014d0bee17d8c30869322e45a742fb9b2e2f4a003c407000d06565a780c916f1056e14d83ac82b312a444b415591d223ea093c1910eb102ee27480ba82130084335824881db38e41b040bb89021554270845d049603041e483c501da07fc0e982b512f2042479680a306f602ec7958949096620940ab83fa8213074c22e826b02b60c82076c4810aaa138422e824b018203b413488510c0e0dec281881081db12041e283c90776138422e824b0976030444483810fee049c237847101da17fc08483e51cca0ad442881b905f60d22084c5ff08e622242aa80c104d60abc0ca8155021103b624084e1078a222406087f70792155422e8333030610f428480ec824f0e04270848104960d8423f835702b2049c135808d079a38ac1a441279db61174093415989aa1384240845d01820cd419985c702fe06041f988fd08fa03b43f6889507f6056407843bf877e03d2240c4e100e511e64f58c4287bf1c4c02e872e86931c241a48a0907be11a221ec3570fd510161b08ca900bd0fa62de80f487bf1dac0648e5917110b2e0e182ca81d303a42ea43b381821fa21c2c0c107090e7606086b286e302fc6ee4355812a384a1a6c32508790d2e2f58c9c868b062c1a5428389620a0a0e2c1c50c7d0c860e18752863b17cc31c42f983821c62001c1c300050b2e2808ec8858f0714310423d847a1d02161c1c50e610a9e060847884b30c74269424d853e08ea10dc3f1134902ee4138399054202ea0bbc177035d083e18d83fa83d7115c390408381061de20cdca0112c60fbc4ae417787f60c6c078415b892e0d8423f821a82a31b440a1c98b06a903a617389fa817b1d1c4f7408386b22562039c0731d6203a422f8073027a0f9405e815101063cd427584ab066a0ccc10181210b9205fc0c083fb112a03c43f68751060a056a041c0c100e603a41f2813d017a054422f81430336020c19a81770665066e1bb83350666080c0bbc1210b9206041fd889501e21fb43a8815b85a605660f182e905be0c4c472415187ca117c0e9824d09d606bc1fd889501e212ac18d8c270ae2308c1af821507d5048619a8f8b066502f603980e90242261c05e820f027a03b625d8333033603b460e8b7d02b2310a0a1c33502a20cca090c0bd041e03a41f2845f00e604f425d833503a60ccc2f185c71e7613ac0bf818309561d041f48631183a310c4fb866d02ee0c3c0ad40bd81d201cc09e837d017a0fb41f2845f09760cd419985c70b9605fc0c1830505121d446168b5517e60ecc1038d4f0fdd03b609081ea817b0f9405e845f0976074c1998f3b02fe060c3a0863101d902f605e8c1c81db03b460e8143062605da107c0e907ca117c03980c1041e09344c3808315ea13aa041c98708be07646a4875107020db419a83330b9605fc0c0818301060c841ce881f0542144415c424d88be074c10184ab09d5083e1bb8203866a0ccc2e58e3482b71efc0ad86bb19c21f744ab89390fe6251a0d7c87910f5056e3df841081db24c442d892681d303b407480731d62056c7b9808d0fda25fa0adc0ed01d2092c2738851102103b603980c1066a0ccc15e85cb03061944458839c81d301cc09e81ff1d620cd419985cb030625e41ce82f907f603c4074831b0fc103a60398eb1057a0adc19a85c90b960ccc0cd817f0302060c4bc839d05f204f41fd80f101d212ec43d836108ae1ba47298daf070e06ba074c89512f203b414780f701821354273858b06c2125c30382171d02044c4f0801903ce39d404280e9026a0c4c17a867302b503a610182e101d1080e4fa83a71105048609087bf05d222b471388a883d723ac49041b598d6365c5f141af874e21d20bbc9b710b627920a1c9af10b62712074c807074e23d203dc983113901ce03980e900f6117c4c3894303ba004c15c82fd10020b5c2348297074e14f454a80bd96fa094c601407b80e603a403d835f027a3b6c25d80c1057a0adc04680ed12fe1fb41ac8715077a144408980bd00ee0e6c28940e980f601cc09e8edb09ce03a4093c26503b212ec16b85131c720a9a074c24b00f60d7c03980c1057a0adc076808d01d2028c04b802506b22042074c07b06be01cc27384e9056e0234125813d0e2a0e0406087df10221c2414f881e80f701cc09e807b08be261c074894306c2127c59f8f7308e23b6c25d8601080a05540848e150a2504261fd81088243239c42c41099db6200471386a1123903a6039807b04ca117c09e8edb09760d8421b851280f701cc09e80c100f60dec074836108ae346c0c78827021237d415e41098f8e12941f582c3049a1fb45f48203168d03a61bd824b09ce099c1b08d1b094901ee03d82bd078e0ef4089810b017b01cc06082fd140a096203dc2bd056e03b427485ff09ce1354039813d036a030438a8113017a0e041b0849f031e11bc2388e6d097225640bb8f071f1e006403d80e8817b) (ReplayFast.packedGroup 6 0xd0672683410e3d11b622e857f1ca6070c2c980d5157a1c2c6f18ea908d9164e2bf845d1ca616b42d48e4d0d4e06e4190847b06c115fe13380d489eb089418782f682f7179c0bd40cf819e189437643df83561c721d4c70506fa1d82183c3ff0e09089e6fe847f1c2907ee22e80bb09d505f61c5817c82970324678405182220f1c6f9807706fe0ea426c84dd12820ef40a5807119a200ec262873d0182089c02f81fb093a146c249851d060e01420fdc22700be127428d84930a3a0b0c0fd43a982220f1c6f9807706fe0f24039422786c2017c23f835c80a3061c14487850032014411340eb81d604446f98077078e0acc1d480eb022237cc03b82b300be25041e38d0906fe18641b042cf9a120b3a1d4c07306fd08e611c85b30b550e4e21181d703f10d9e1f980f1062e06ba171c89b075103ae0e980ea85b7113405742b182d616ea075c03b0182098c0ed82ad09ea03ac05282db056609a4158836707261c4c38483df05c62d2c5a382ef14210e4e13482b3055a13d401d8393012e1f121b3c24b184e30942258c110a5e2fec1b3854c8563164c01d80c104c6076c15684f501d6029416d82b11002152c2bf870910420f7c5ac457f81820ac40ed82ad09ea152c1348f288a97346c7b6889083eb1f0c49140eb81d607d426f42db85b60ccc21681810f0d13d615682b104c6021416b8d071d6213d409084b90a9615fc17482df114623b441e859b11b115fe2bf88e11092243c457859b87ea293a2bfc2dd110e1f2c69c454b80f60fd42bf854b135221b4527897a8aff22d44608a4f106d152e170878912ea293c4c244b9896623144c482e1135912ce2598813122112ce17482df11e10b6e19a8121055a172475142b183a60ab413182690076025c02f85230bba1f1432984fd1931061e04282db150e0ac41bc8a4503922b3c0c3837d15962b945638ab715c62b5422882ef0b32152a16dc1c70756365c56742b1959e061c3dd82b1150e1ca457242b195b602140e481870bae173c2db8a45154e0c9c1948ae5158e2adc56582c105de166c4fc41878566061a0fbcaa7064e0ca41928ac715960b045a48980830f07dc2598aa706520c945438adf147a1e540c341f789660ca415885d7064e173c195832503ee0eac7b68e67156e2b1c56582ef05b512ce55381df042d127e5e98b8104ba31421edc13b07b511ce76780ba8863055c69d43998bbe172c2ec851b0f050d1e06080830fd90aa601e82bc85070e5c141839883d708843e741e781a2079c1108e9d1b920ff46a880c109a2138c1bd8361058a342447e82d683cf13a406883fd1aa2117c753821f06f61c8a068c4e901aa10c42e5837b058a02442fd80c101a23b6c22b84bb052a378c0f38cad093e2c04239865d1a1618841f541e79d3a378c21885cb0132024406084d10b8e0ff424b81eb068e079c10a80a91c16342c31384b283cf0264048834703fe378c060821709722af454a81e705520c0a25cc0c31ac2010c0fe443188620ff42688673018203542db857f0b0a07ac3af84b88ce7134422b82951d3a19cc7b588fc8ce73ab447e443187fa10c42db404380861ea41a48cbd1cee2f2a0bdc4f1097e05ea336c66d05c60ba4507466d91ee0b94479466b87421a82217c29b085d18c61068edc8c33115c05d8727093a01ca300c04701863b322fbc5991115114e0a980cc839f114c015820d039d159630d8cb68a4306fc0ed81d904620ce43ec44cb8af60c4c7c8449580d62bf46e18db287c33a0c29043938b920e4a1dac0bb04e10b2e0c687fa851b0a340528e73056605d2146c4e91e6d07de19481f700bd0a2e2fc84590b52132c28d86a7120508ee04a840e826304c4143845f0c32030423685531d1504c6098803f08be030402f823b051a0ae4729855308da0f8211dc05f055e01ca098c45f018204c42e585d308da18642a98e888263117c4618d750bee180422f88c3095a17dc0a28d0f07ca006c060823b092a0f5a054c45f0182261c01e80a90aca1c2c25680750b0a0ed40988f5106fa0b2c14543b583ce07a41268408815300f44c3845f0182186453f80a9052a3d441be828b03ce07a42de8025075a041c1508d010e160a240c883b501e90a2e2fb86f1051502a622f861914fe00f42758631142e0df40c180a91f363d4230cc4fd1d3515962b2837d08be030430c846d0aa6354230cc03d14fe0a2442a86f11ea1033644f8933019a0b8449440cd8cda1a54498866b109e0e9c67582e712561b0464586bb19c2069c15f8365124e19cc2788cfb04fa02ac7b7805b15061864066466b8cda1dd4499866b036633d417085c91252035424780990ae51a961b183828d2b24cc7bb82e7125519ce64389268cdb24cc17489128cd724ac17389328c1b0da41c04173813605ca116c5f31bd10736251822c813b02743064031806207320bac40302e9198672e87d503f918fe6cb8c3289131074244421196d22cb41088b828c73272c1d089ce8c4f14441af8de08c431d2409583148a1314243a44245848a090425a8c928c1b02dc6fe860780ea28a2253c4a7144e0c6c4a9460180420a7454a45d58b2e1a52284c3a1062b142418a89450612253218ac30f062a282a2dac295123516ce2cd862718b116ae628859918a50f361e682fe8b231a944e945478896110c62b453f8e0616ac2d9453b9046))) (q (ReplayFast.packedGroup 6 0x5ae060877882cf0efc15c416586d6209a0b1c0c1087504f62d485ad05160b0200fc55b003d01c60508572803f100c00f85ba809b07143e2401f9b3a01cc00f85f9093a3a94653401f851a007c1f0804c803f007c02681750bf23da415b805f08ea169428d826509ad013609e8f70803f007c6ce804d01d605ac08382b1056e34b42db85f900e5013615e89871ee1007e06081630316060c050869900e205ac086801f009a16ba0b1c16300760aa20b1c0c102c616f411d8165033216ec0b3883082c7367400c812502ca16ec4c382bd014a058a133c45904ce1022163c447025a055c395428588a22a8c65c8687083a1b4a0f2c1d304d904261af810900bd036618b8cc4804f009c06c40ef897e2f0205ac0b503ca39a41ce8b01050a0ecc22d8766806700cc077428b80660a2a003c033000d05660198158858300cc3de416580660592151c03312a90a460198896851f00cc3bf4283806612a213ac03305a909ae01982f884cf00cc1e7426580660cea102c033040906e601981b8833300cc0cc4261826e13520a0c1411eb9096e147854301ee0ae2124c3f503462b0466d8160844f1e8406684410b2107de2bf8b3483932d6c0968ba8826304c410c41bf8aa61564204413184ca04c200ac01505461f120dbcd13044e1aaa0c6c81f13f9061e44a82e507e506160c28213040e2fd20c2cb4304122d620b6ce150d560a0a084c4fb1c2a2462074c0c1081209242c481088163085468d404781aa02ea015c3230d99009e12580270056055405980b7016a02c40618047183a2d34074877282ab08543af40e9984631dc109803d097a15ac1ae8c190e8a305a023c24b004e00ac05a803d016602dc1c981dd042a011c0f680e8808f009c1258155056605b405a81bf007a13b4015804703060ccc0a2818516b630245d48c15025a0bbc77188fe82ab05540b6c02b004e092c01e80b50166060c19981bf09da011c1c981dd042a051405882af038a03cc14c818516b6315462c8c4d088a2ea2023c18b0e7e0a641a2402b804e00f4125816d0cb207fc061802b184a2fb45a680471d9a305a015c183004e00f4125816d066606fc276839f016a062c01580b11f0e0bfc159818516b630545fb8ba90b9e30220c2c0b701360a542ed824b04aa0c541d08c0282db00ac0aac2b9004e06fc01e810b09d903a61ae83608057009c01e824b055e02c405981c5037e13b4079802b0322060c1638333016a09041e5809b06f20ff43d083ea8057009c059824b016e0d7c10f8ce308460d72013c24b052a31bc415802b1eda085c05a824b18de02c4074818b004d03a605a824b18de20ac0588345048202cc04c86108057092c637882b085a02d40588183031600ac5e88bd717aa14342218f8702da2ce45ea80b30162030c5de81b7013200a40e28b8e805703a40158b5b04b62d32074c44f08923152015c24b18de20ac216818302aa00ac074804702da2fda074c0e902a900ae12580c3005606146c08bf28057096c015824b105610b40c180c30a1a06dc0b68bec830b20ac216818302db08842be415598aa096c61140e981863c5206ec5711755023e0748155120901be12188c9048101ae13383b4806701bc5678aa7064e0ca41958acb156e398c56a80331b42393c121824115c6295421a802105562b1c160825f064e0ca419289b913760c2c186849480670cac1938e6315aa2b2c5678aa7049603740c38a55006601ac0b6814f011e185c30e861b01b61b843238185055a39bc5638ae3058212843338f3915ca0f0c56b4185959e0eac1d7416d959603740c387bb02da0ab47378d6903ed05b655381df042e09c427483d881bb03745338a3d0f7604b45538a3d008e2b2c5678327064a1c4c27482db15c5037605282ca80df01bc06e816d15c6061413485d6830b2b2c533832706520c9451e812d1ca23be419781c90da22a9c13a8ae315960c9c0c2818d04a6098452a8ee111490726193832b118e0c2446d416d81ba088c0c2818d13d211f4042816d04d6072206ec223159e03741d5847d1201037603782ad030e2a9c1938329159629545638ae319be094c17782c1017626e2037c223097601bc0c3869f01ba0acc1568acb15ca1c3c56340dd80de061c1d58acf01ba2a1a037c4bb044606140c6806f04da27a4637808502da072606685ab14cd01be5338acb00de2b1c72b81c9055e2b5c37a8ae480df088c25d8acb0f3a2b3c2268aa7064e0ca417782c101c626e4148843104de19a456d8c8f06f201bc56a45d799be02ea1d7c3af150d037606e8a548b9f04b416082ef11c90f8626e83e08b672e140648c46839b088c137406f84aa0bbc03781cc896314bc25844e78f6e139a258c4b1154516ae0a98aca8b3731ec4e44593973a09545ca457f840e2e4a2beccd51a790f6e2be83da815309a40544145828a1aa2021c2950085058e01d80a702ce061c0b144918316203a18ec1ab063906f622181bc88db07fc428424d818209321ecc325127d0e962f48490871b0e941c643d186d20b121a0c3d90d5a0f42133c29504e2010c13541c389361c82021c0430386079c06a40438682010c1338cc887371c2c6d540439e7612b437483e50682070c061836101aa08841bd839b0f9e0d74688804286832af406a41c38afe16b42d4846d08ba12b40e184e9068115fe22e8ecf1ca5) (q (ReplayFast.packedGroup 6 0xa1629880e4806326742fe803084d7039413580bb129d09ae14a89a90742359c4ce4253803e26b2127c3191a31090e26e83f90b0616e2120c9ad132e248c18c888d1a310866767886c81df0c6c0d183f5097e03bc2e08f90804f009c06a41f98ac63d4a018c4fb18da00c208fc11f19ed00ee01d803f00d506662498724811f023c1d085da820317c42f689ce81cb07e40728ba1008e07fc5aa8c2d0332311410a896717e503961de80e4808f011c0cc8c44808f2d540808ba1185a00b40fc82b318920ab40238c1d1826311c2cc84b083f3090461640479ed2261c023410196aa04b4080862b01fe03941dc8c4302ae3072080c68b16aa00a40808c49154630b2080c3bb01cb2d5462081f918920f245d08c2d00520394096839102022e820fccc410a862d54616802d03f22e841e3852d0a86086460e424197a224346cb4219989230b422889f70c122a8a0cccc2d16aa00b42418199185a08645d08d9717a208fc62482af1826038c51a8b54847f15c41424219985a111c1a78d970d162f4436782ad0566304c624852f163907e66248c2d1882039419b8b54821b16a408641f186c2206c72e41ed855a0f020dbce5f09ba16c403941a9863a3d220adc1ef0a41052646988391ede231a0a0c8171ea5002612e80088277129c3e4412383f2048a098ce811b5e070a03ece1500f9049624088ef0ace241a067c1ab019d045618c8342822319942e2410d8b5a06e2081cded0f0d03263468c94817301cc54640318212149a004c0c9089e00c465f864700121592050c22702923a04204823f1b5d024e4eb88cf05ce272a038c0710206360a038cdbd01420a5443b80b90126040c086839d022226c40558070817306a40d288cc80e3043404981031efe29bc08880b909760a546de80a110ee007c09880c110a601c417388cb11ae0b8c198857b0cf2355c08a83ed043e088409d81ed03aa075c468837b0b0d01c6429808502063dfc0888093021a007c6de8131073a02e46d08295014221dc06089d30bca0f7c40e835500e1044605c84bb052a36f405088770126040c086801f02620e7406088d513ce27444da89c70f2e06942f58f3f015615ec33c8d5707da3dfc1eb81150276277c6b78111099a13641bd8a7d0eb102860a080a1184e040c0a081250ae2308a0a0c0a102060494049810d02620e740db81410482094c76b81d50182056a0f4cc590ae231520a0cda11c8e3b5c3cc825f0ae23162092c1311b7a007c0a082e3024a1ce20dbc21903da0adc14d83ad0a450506088814082d30d7423d82ce8283024c081810d057e07fc2858c23173a104c36c866f05d604b45a64131821a040c1eb8e96821b024c081829507ae148c08681411a02385c1d681e90261050608681691b7a0a541f481030a4612ec36888850142024c00f8dfb050e023c0f483a3075a312462285710246050439d83110af62c6c6b98a1f07da3a7a0a0cdbd052a22141d184c0821b36f414a81030a46136426683d70da22214050809303fe030405e81f1011e06dc6d083551bae043412181410a16301c6058b9508261b5c346835117f9090e0fc82250483301c2b88c0a83f33b8c1738498836f340470b81b7090907c61d18c49188a15c40f88e17157a214a0f8c0bd0da236840a08c0282d336f4081852309b21b4414a88850142030427e84fb087602f40478d0107463ae46248c45180615c40a0c22502473bcc50740a18206148c0918dbd052a2214083809302060f5c6c385e30142050404783a91eaa0dec4294141803e0e8c5d0822102823074171812d1b1d028604981030141059e1d1808e82470444091415b812a3dfc2b941238126040c1108123020638c42b585690759049618b830905ce2862091c093055e075416887c5012a1d3a083c0c10aaa157421d40a185660882049c05f0126040c20240939b7a0a340f881ef01260bf408380a1017212b47b3845f00261d2c19040b98206148a050c4fd051a040c14480b9024638c425e80a10d3d048e14681911c860eb2083cdbd051a024c17e81ef03e213f40838289032202e472183ad051a040c1278e31014212f2083c1030a460a3413f81f102b6044415382ba812707bc0f880c1020e048c118810d0f9a0ad426d8299012609c2091c4fd01820a2413681911c86136a083c1ef09fa03040ec85210fc616f41448123020e0a640b386348207030424e805f02220a34081812503b205a427e81ef0fc616f429081230532059c382828882d3040c14a849d024a02ec146842f1b62127402f847503b60a5405d8d1319ca0e0a092c49d02060a34088805f08ea03043e684db1e6d040e24e8dbd051a017c23a80c105fa040c2e984fd09ee146c74b842f0812090c22d8c6e820712746de82fd051a017c23a816903f2004400c8ced02060a5c1208c6f08ae14741614103893a017c23a816903f20044676828d024a044406082d105761724081826682d3127402f8475051a05a42b485c9075a14920b4c49d051a017c0f7811102d20a2405c84bd01421d82102cf95118a0b9c4cc4169893a0a3402f81ef08ea09fc15482051d2e10fc1c1837f014201d40b4826a85531274146811100be11d406085c7096a099c0af8247002633b415d82650e490a3668382d6851704b434d40bd817a3a1c46e423b9bb618ea0cccc4504262d520bac01911f1) (ReplayFast.packedGroup 6 0xc624b803101820342018c49d06be001c05d803101820f1425d84590a8607fc0fd87f9077605941e480e5035e04347088095060e303c08f82af01e50436078820f0219047e15a835702aa015a086c0f1103222542d383fa81e703941a48951025a2062018c49d078a125c00380c1017600c457a81be81a313440df40b3914e1c3444e408b918203444d580f30e221af43198803002e02cc43581ab0f3e1e6c045898d04ae0b844c240f391821f94683892081b3021435240a587fe029444440d19182005c1738eb1132902ce0598e1f132902ce196880080a73c745ac404f802200640f785ae8087109421a84ab104d007628680e4800f3b3c027801d052a001c2ff80d506f6010c0b081f1043a0b5a021c043052a001c21580d5012202641be801d06c2167c02985d905a60b4408f8513038a03ca029c295000e10ac2cf80d501360dec027801d06c20b1468482cd00a60a5c1134053803a030c2734043809e007414a80070bfe10ac3fc80d501360dec1b0804308ba13ac74d882f051e036468480530b1a256c1668227055e1f82003c0d5003a0d8414a81e7050616b400385510182176421c8290809f00741b082951b923cec027401d803a0a5405985c90ba20b0406885530182101a068c0d1003902ce06a801d1e4204340f3401d81aa0a5422b8ecf0ff23cec04c8091035a05c415e82b7038a02cc1af8ce91ebe00742ff814482e30a54767809b085605c40218155130e378c70f8131044e0d7c1f541ad852a3b3c0d68155055e3a7470f82cd0bfe05820d6c2951d9e3cec67481ff013610ac0218de31c3e04c411387e0800f16b42ab85510b520304003413f836e27944f185ef13b6157c46981a70f8206b44e7813f07da0ffc1fb86f3019a277435f86bb0af204dc1a086af0d620f4c6b582e1137a095c4e28477070e38f4235833e8377341c066413f835a273c0db89e513c617bc4ed855f11a6047406082e105d226f44b7825706ca27144d9831f027e03340ce83f5026a1aec65086711c7a09dc6d1413f8e3634cc708813f0eed06de4f188d301820ff40d689cf05c20ba44de896f0d8a3ef421c8cf90b02138c0c0858a835b278c17388d2831b06343f541a1834212ac05d86e906c103ce07983ca83430e5c05d80c1034214141b041a1884e1fe40db842882f7117c14741619e761fe422f81458ada0a3a074c50b01761fb40b180e9074e21a2074c50b02c21fb405d894f074e213408d886f01d205141c140e98176253c426811b10de17cc0608085012e028c49a85411af603a40a2c3631ad61ac435d871081d30dc428180250a2214cc0a2829d1bce03a42ae82b882c30e9c08d816082eb2b0c33d8d6a82c70fdc7ad41618176253c0b0836310ca21340d0850b0fda0da44348865109a21bc49e8d6b0d6e1a046b1416190ca02ec4a7884d07060dfc04283fd07ee21bc39a886882b309f46f5827a81170fd4279808b02c1041e2168372815317ec29f40a7886a1ecc13a40a184be114a038c0a102ea00f414a80eb0a16148c6cf83d70a4e261c05485f903fe2af403884c919a21cf40ac8305044e2e746118c17006e122c232846706ba3062050c4fb02ea0a5407580a11b7a041c29180e508be058c15c829b0171028627c85cb02ea00f414a80eb0182029c0bd8461055e058c2d083350a6e028460f8c11173a308c60b80e7146a2d320bdc2951d66174c27e8e8d007a1cf418285cb02ea03ac2858335044e2e746118c27182e15c401b8489037505d624e875e807300b401c8b3882d72ce472c8b4e82cf3e3c1e6415989f605aa095c0110dcd047e0088174802b008400a40b188b602c2077cf6b0a95036621a815881af162412640b982ce2212018c7f91e761fd200bc0d9002e26b406b8923017203bc4d4829510da25c40458e0f006103be00b89ad01ae248c05c8971063617a444681a301de12fc29883a1036626742478cd5016e2f84303897b010a02640bd8515131e26941e883690ef60dc42d140b981ae248c00b89ad111a02e44c7811f135208642bd81350626356c54083a7010a12ec0e68674823f036406b89230172263c00b89ad04961e9c3d1850b0bfa13840d6880881b3265c06b8017111a26b412789228173035c00b888d135a248c05c824f132d02e63d187a701ae005c446824b017225ec767886d023e26a46dd817f0f4a02ec70d85291d0210ea05cc01701ae35ec120401781b2005c14289a8802f005c4b882531b920b5c7628b410ad615a412c401784a6036411689a901ae248c0d1801707da086c28c899d074204ac20884bb0d8e0bb43408ac5132d005e12980d91352035c49180170a6218f44cb855b0171005e06c822d1352035c49181a3002e1a045628dc9132d094e06b8923131e046c4b8830f01b226a43d283fd04a6265c32d867f0cee0984135899d07421302135c3fd0c6d098606b8923134a086c13085bf010a0d8c1c04253931e046c4b880d91352035c49187a50bf6039429883a10366267466a83b112f62f844d2808509e9090e1d380e481b3046c06c41ad852a21b41d18c9b1339036614a886d01ae248c4b8808b034632044ce83a31ba2322c36082430436102a06bc253050e26a414a886d01b20e8c4ce8d07132e06b41358971069619fc1c286c3134a0fbc06b40d99a0e265c1358971003e03644d642879b3a)))) (q (q (ReplayFast.packedGroup 6 0xfb40018f53102e02dc7678c851dfa24ba03dc00701aa01ec76780250ebe1f8204ac0bf0e5a269a03dcecf004a03543af800306be115401381b3012a034c2a7803900f5034e5e5820d169d01ee1a78d3500f5025604a8bd880f70fb42cb8417040a0504020c0e5052a19ac400402581aa010466b8d9d01a602dc1b08ca906b20d4c0d980070122026414a80e7011601ec3a6889d117a00940b185f30d3a22fc45b867d0ec501ee0208cd71b3a034c05b836119520d640d980910132039c07d876f004a1a7403d40fb81a63b3c1b08353000e0a54073808b0be6058c07d801712d625b41e98dd90ec503ee02080d306c20d4c003829501ce022c0b180171b9217cc08c86bf0d7a1abc37183d3134603ec4d04119833a1d8c4d340d381ce001c02081b31d9e039414a802712d101060738041008f0a5404580e5002e0e8402388ba8083001c0488099010a367414a80e701163b3c1b08359002e058c16b804105fa12f42e485d10c9a034c34b40e79b3a039c0c28ecf05fa335c31440e781ce045e61182131699039e0c281c101ce043e70f810e81cf372416b8041000e167c18780e7052e19b2087cecf052a0bf409d880100820e34069c0d3040904360ed80b111f9040e3508146808f0b9c02341018026022a079cc350b3230da033c0e5052a019a077c45b1d4d039e28082d081af0dac41740b3844e0e347308143137d01c60088d7880bf03043ab8d6f19a10106059869303e9004e2918011899a1384008851b0a3a03040cc801304ca000c15b4013893a3da4151401189c2133426c80c1002601c406b81dd00be0d84008865508fe1024077829b01e5004e1b08979099a1364060836100be11fc204840509fa195402a80e700823dfc27080ef0202004c0818247054a03ce07981688207366c02f4101809a0084040885480830d8426684d901820404081805f080a010423f80550caa13f420483390042215404080ee8207039c1b0410192f20d8206bc79103aa138424e821f099a1364060836108fe015420480d703fa0ce4638802102f1035e02a80d71bf63422079c36d06ee0a54060860d099a136402f847f0812015426e833901e606240c0810f020236ec2348479091a22ac173819a8203133426c80c100be11fc20480550672075411040f3899a1364060805f08fe102427081030f0e14e415283cb07360ab41108e3881df0d7c26684d90182017c23f805506ba1f3c0f881271ea9039e270837b00e20d7c0f5805e801f045c08c800e8047141c01140cf8aa21fe205fc3d50e5a0fc449240a78bea04044e840a181ce064a03bc44f03a101be058845b066a0ccc70f87430b92171c0c1806f055a03ac03b80eb08b60304039869f01ca06bc0c681ed071101de26986ab070501be199817f066a171c05887431c3e341c06082b900de0c1414f87370eba116c0e1820b081101be15c80b1066a1724199818105a61d0c03780b1066a1724199818105a60ae405381d50306172c3a18e1f1a0e3ac405f82ab0ff2028403b865106be03940bb83ea81431a7c09f80c109060d7c0a48959014102fe05883350b920ccc0c082d30572060c3a18e1f1a0e116c060848305421324039869f027e0d7c0a487eb014321e40508873025a01e2053c45b031e27640ee40a196c22cdc5b280a11661028e07787ec80ff03cc79d4067827e0e8431c87b10b69011e3508992806713c405583a7019d000e22c80c100060d7c019855502ca070a019c0330006011c01881e4806701fc0238003006212740ff80330182150c05183c50aaa0e241bf81c306de341c03b8067036a0bc44974067835e03c40868251097e019a051ceb100fd01de03b8f5080ff00cc001849d01ca22541f982e71031011e1e2804680fb074c03540478776000c1af803101821164023838906fe10d429a853900ea05c43ff837507ce028c0c4818b1ce201fa001c3bb06be029c019845902d60f14419846f031e3db4238813d06fe0e240408171028a028c0b0837f018238541b4818d00fa02fc2488585000505160b583c5027a0e24053835f06fe05c4673883308e2116468d814482e305b425b413d9eda030409e84730dd105ae060849302d604f423983990a3a1334133416b8aaa124c05384591a260f141bf416186ea0d3407281870fd9029e2aa80c1014e04f423984cf1ee503be40c82e91129029e05382af01de3db41368c6f12c903be05382af08b20f2401980c1033203ba0a2c3c507120dfc03b83c900661f6c2d7894f049612e40a28201045e167442b8576828b022c03d80e907ea06d2077c48304da31bc21b814902d604b44a440a788b20f141c4837f00ee0eec1e480c1056a00f40538409033203bc16b833302fe06040c185c2814f3db4257805f0bba1f143294047892e1d6a019cecf052a0d7c22c80a71ed60f14419818f1a363db40a2800703f20dfc2388ce3013202442d78375077638ac1e480470302064401982b4808f0dd467182951bc217842e382f3008e33d416c40a781aa0f2414a845906be00c424b816101623ab4048855b078a15541bf81f908120dbc53c86231c3e17fc0dc87af014d05866f18e9d1d5a024414a82171bc20acc15785751c3e0b343c981f9011e03920a2c3c5023f001c1c440cb834a032a079cf6b027903460558dd4819702ac06540bb8c5e03fa04ac20d16b9) (q (ReplayFast.packedGroup 6 0xe2c0188b3917962f340168ccd192a012420d8cb4808700441c44039878e01441c4403186f201441258039038e00c4447403981ca001422781c7000602340e586430dba1f846cb8825082a30ca00ec0e5038e010c286863e801300c401c801d013e004c0e38003011a0884045800501ca0024029401d802600140e38b87000608445c18221003a022a01cc1c70f1900c60e383c7077a00c401c805b1426014202dc1c7000a112c1a78e590d16097424f86cf0baa2dfa018c1c7000a150c6188c2f0b2e14b4018400596b601c406782b300b600140f4405b80e2033c02d80f918b2001462a8c3515561a2c367878b1c8103e606782b300e1033e0028f01019e2f5a02dc2ad182900160728c35005a120c038800306be316461d84510092016c1a781ff0d0a1a3c06d861d01f203ac1568f69170a16cc60a824b032e14bc002851e81f3120c2a4805a80e3004c5ad80f900e2084c1038c5501622fda038cba916b604b40148c3500e21a3c30a806300160cdc62c800318aa309416383c518a103e65eb80f918aa2ea409c86470d1a01c207ccb5b175204b40018c591c5e01241af8c3a819f365c61a4071986a2ea401b835118b2000c62a878b069d016e62a8049186a00b40018c5908a202bc73b834f0d1e19240e481cf17ae03ac2d940139eee0394009807100b501ce1e2882280db2f5c5e4859917b101a61bc8c0080b7050c1d1810280b3000c15e404384420234080400f89e202ac19181ab1b9a010c07c882d1ede01cc35d86c700b2016c6708cfb04fa128c034800f00da033c37e400f8a8a182c541800f0c9d033e05581350266056202fc1d900bd029e28580a681073d640b34019803204aa03fc0f9035101ce1d38fab0df1017e08987da80870e9c7d640318f522f2c61b8b4f0a9a19140e7401182f201fc23980110ff2033c68380730086117c0ea84eb1e6a12ac1c0805102a204ec02f8107076e0f2c0188360808701cc03f80cf1a0e004407284730086050407881ff07ea0bea039c011078a01ca021c0110ff23cec021835f12f2087c22f83e503aa3a6c0b981471a92020c0c3866103160a642958380819f033c008810b02ca0392085c0cf0022039408782e702c1033e03f80110bfe11cc3fc8f3b019e047c22f81d502f605cc041856d031606440858c7f077601ca08fc011008625e403f40cf8022010c2ff807f08e617640bd897880ff11cc0b48011019e01fc22e81791e76047c0c4813d06fa0f241dd808d0a76048c1a4828b12a104f60088f3b027906264c3813c82f3156c0b4407f802201fc4194169802201ca021c179008605a20c3cf4d02760882084c5071d8d013600182208077061c5d34013802612740844021807613fc010804c830f2054072410d97e2018a060c0c10219001e003887280bf001c02f40a3800e028a021c0c1008502e600380b882f3001c0d040e9800e03a20bbc00706cd05ce060818c82e30304299416b800e0d1a028c00700a103ae00380ea82d3001c0fd4165800e0fca041c0c1010501ce003807282c3001c40c4151800e13220a4c0070f7d051e060881e828b001c43b4143800e11a2078c00701e1050600383fa827b03043fb413b800e3d42098c0070e6d049e0038788824703041f1411f81823d3a08cc0c10b79043e003889481f7001c26240ef8182103a073c007108d035e003885c81ab001c42f40d3800e2182063c0071099030e003887e817f001c41c40bd800e21f205bc00710e902d600388628167001c41f40a9800e21c204ec0071101026e003884a8133001c41b4091800e20ea047c007107901ee003884880cf001c4374047800e20d2020c007110d009e0038898804b001c4204023908a001e6ce8e1f004600940038ec500ce009c02340078046001c01280c10ad2296c0208023004a387c02380c7004d010605b818c804b001c0118e1f01ca0a54790808f01aa0b141bc8fbc804701ec0208023004a387c0608ecf0da2026404d821501aa378c04e8bfb1bfa04c404880bc813700940ff87e08133387c0728007052a1cca048c225024501ee0208067800e01ec060802500ce075c231407b804a030424d8067804a167c72180d70eb101060118041008f011c6f180d5004a02d470f80c11d9e019c04c80910ae6001c612807b042a0b247c38c6e80f72d3401281ff17da180460b404787ba0092020ce1f01ca0a5404740239c3e3b3c0728295044e0104011808f1a12137a011c0251c3e3b3c113804701661764162815100460a5c3558300808f009470f8ecf071a04ec1738295072a089c76d80c10ba2174c2c782c5091a0d8c20686bb0d62129406a8f4d013215cc0a140419c3e3b3c0208f530bb2174c0594041804a387c767822701ca0a541b08003011e137c10a8682804f3b3c07282950a110096767802501de3b3c012835f004e05b404d8003000e115403d8046804f026c003802703660102023c0d501ca030c3da85cd1e32094401c834f00920de434286310d222f0c73d8bce80830104023409b9d9e0bf414a8ecf027e039404d80a912d20ba42da40a98742275a03dc00700f6009400183ed0b7605cc087409b804a33d42e5822880f70fb403d8ecf01ca02fc08f8007004a0a544b485b5013603341bf80030122034c05482e90da9034e767807b01ca02fc14a804112d102fe012835f000e) (ReplayFast.packedGroup 6 0xb600b8d07122a03540d5808b074e01444bb825712ea0b8445a402981562b4c477805d006500762788ce10dca1bb2005c08b005a0ba416f80ce801300e4004803104420234045800b01c900261e3801100520044018808d17aa0074004402b81ca03c41d38142804b0314305812901be011200fc01f024e008e01f80250056008c0258047005e026c008817501b21cd201fc03f0056008c02583f1008d00fe00080bf0086010404d804b0292039c00080bf008635ec04884f1064600ac011807b04ae00fc04740438096011c0d180b3005e026c000804b008e0c4c05f80110056008c073803b044601444ea83db0d460bdc1d08400805f000408d80be8057010c008802b02c603d2015c02f0236026c073804b008e052402880b30b1e0534182822315821aec67086c307ea179c04884f10d96023c02981d300f6158401580550b2a143c241822080ab00bc08d809b0096011c56086bb19c2039c0a480510166163c0a6830504461b2c047805303a607fc025804707ea0fdc4e0405381ce0244278809903c209e2028cac10d7a1b8c31986bb0ce20fd42bd831305ea04bc12d8cfe805f00bc08d809a805f00bc38080f4805f012c0238115004a012c0238ac10d7a18cc35d867107ea05241398d7b016609242658675025e0bd45548657005e038c316404b8002029405f4043800202fa020c5851d8500fe2b083a4807b13c433186eb04fa145c0ef8483043d00ee021826e806f033c047803311b100b603882dd01c1007e03d82dd0081005600081008017004402b400180220004001800b0029000600082bd002a092c028401580021e32005c24b0059000600f8361003e002c00080eb00aa11fc008869f049600fc15683830eba10fc04086ab02e2020c1818513020a20142e88014805303ac1c4401f80620006008803b006e00f4002824b0002000c3af815500de07fc072805300522e7400f8592805304b4014810d0c1e1854301864b0d1e32546148bef00960cf415f838b0171014e072824b169a09545a3801f81f605b400f80fe800300dc01e80050496014c12a800103fe210c2a3806100c62d645a785f716b9018e125812d042630cc60380fb029e1caa030cb3504262e9a000c001006d014e01b8117000100ee01b824b06be00b201bc0050076018401b8053025a00a40318b8316ee110c07288670a1a1ad40de868f063602ea031c005006e014c12f8c230886001401b853d00ca219a030cb9d04be2d9a029c91f022d00ee002835f0fce219c226803700a60d3c347861501620d7c5f880e5007604b42108197040e2dba029cb7b04be306201dc0b106be07dc03c8bf100c100de596825f1699007601b801c805b00dc0168360806f07fc0008220805b0074046818501d6210c02a847f195219540af8dfb06b90076008800501ca0004045850d003a2f52005c18502050006008800501d6003408180e50076022c080836100aa11fc0298001169e2e7c014812d005a30dc2b8890b0dae1b646848c830c2619bc03182eb00160afc07e8109029e061a016cb4f01d62e7c096803d001a0abc60b825517fa04c403a801f1a0e091408c823d11350006002800d00760404029844301d600b401b8aab0d1e1a1c3178605082603740968001015d00de59a8b5d006e08fa016c443001a040407582af005a2d3459a8b4b006e3e0c071848b037a1a1420e831118e900b62a18443155600b4342868f037a036c1dd8107173a2e6c5d183110141041e0968f2301760c6c60f405381d62d646198ba7089a1ad4096868f1846095405d8c07029e04c201dc00501d60394029803b0a1a04b4619844d015e002c6c98c571e460eec625410381ca087c0458103130e03ac0028053007614340968c331c5a2fd2081c21f0116039400880050a1a30cc2268b591706052c5fa40c181160e9c063401380260302037c01300dd028e00980a28117004c0454101802604fa07fc01302ed02c600980b081f3004c23640f580260582078c013100103be0098f6c81cf004c07340ed80262852070c013121d033e00988ec813f004c45640278026009a04bc013145901ce009890880e3004c50340698026257a02dcc570b32308a02bc50d0009010e006826c8037000c039400d8236074c00d800d04d2001413180eb0496015c5d585990085015e00d800d04d20014131824b00ae016c6058c37006e266c64a86850d220de40728c3f0742190202dc013049609a4131801b001a015c002859900b62ff425183790cce039461586db02fa03c202dc269000a006c00685990496098c02b8419094612840344057800a015c20f84a317fa302c60280370e0d015e11c800500ae30dc22680370dfd015e002844b083230c45a78157098e1b7c641812d01fd0036134800504c603ac1258b9d184e2fec2518c17001a08e420c400d97f603ac5ce83ed182e2b240428b4d025a112c35a83370e561a14006800b01be038464b822b0dee02ac0cf823a8037098c02d803d055e025c00d80ef0599006e131809705ae00f415780eb06660cd40bf81810306172c072805b0036012602487d08037004c00d816b00ae06141ad883280b7004c05880ec80930eec07a4043973e2e54226859a8073004401c4031802200c401cc0eb078e0e22018c01306be0f1c00880e5000a00e4021824b000616ec11c80f106fe))) (q (ReplayFast.packedGroup 5 0xccc00a801902fe060400d81db03b200141578555052600840244005803601040e9800f022e00cc01e802d1d6211cc00284b90b32016c1098b5c8037010401e8033003611cc04686b908c6009400740419da200aa00bc21f002d002e139800a806b09cc01a402d82b600b201fc43d005900f6090802c80671d0c0164031873a00b2013c36500590096261802c804307cc016401b84fe00b200cc23300590056118802c801b0694006401180120162006c16f01a1002e0158015001a00b4007802701c2025c08e800b04ae03b400880a500d100460558323006204d4305861f01a2032c0428032801b03940108019002a008c07a85ef002200c400780a502c6027c03983f10ec604dc35e8633005600cc042800d02ba006c07b82bc80430ba40074019801e00641d382e900450066018802d09e2003c2438c7c802f0614007c02b1a0e00f40078017007e00b200bc02b004a005c008803b066a1d0c00c8231050217240ad84bd00421f6a00bc03d002e003c0158d07122d0096007802b000206ea007c041007a053c021804513220c7c09a80470082010c033808b008a264409a83a70be600043d587ad007a004401580250df602140078973005a00ec13880170e860b840ad8988804b0104021802500ce00044b9808b002200ac01e8153149e00b401d801700be08c41708989066a00642e484bc804b01040218045132204d418f814f007a011c0208043008a264409a831f0116019c1d385f30f561eb401e81a719ee356c1c786bb010e02240128b4c808f022c03383a70be6004404a8163133e02b459189a2808b01040218067000225cc04587ab0f5a00ac6bd807f0059010e01e81a70056022c021804500a202d412b80d305c2005a022c043008a03a404540458002035a021c24301150106758802a807f022c06387710eda0304007403d8116090c011403380660044051803900d6095c0ec83350076080c2e480811cc6013c25e4039874e002a019c03303a6000401bc3a7020100ce00081ff032a2c64344402f874e3d24361803c805b00bc01b8033005a00242724037806600b40e9804c806707fc019403585d20b7c01b403380563ac40168033005600bc008803b000a00d419a83330b8e05fc0c08183007209c401f8e6300220e0a01fc1d903b608dc11a83031d020a7415782930866084c02d4039801a00e4532845901f100e6000806d1cb203cc3ef4035813a01744714033806600bc0088b4d0072002459a8153165a003459c8005000200d403b864701922d3a01cc02d11420ba449d40339a0e00aa018c1ab034e008a017c0010202090c054402d805600440168f3112f9) (q (ReplayFast.packedGroup 3 0x2c0ce857b08ee1aec2b786c880130004004400780020052002c0050055000e0018006802b000c080401380060332008c00301ad003e00180c2801b000c05e400b800602da004c0e5000600da002c0050906000c00086d1028a0404053802f164200fc2778092800b000c0008101014e0514368802f0061000e00280030012004400284e5057a03bc058800f1d620ccc01981e30302002c0098015096600e40064015803e003a008c01103a600aa008c011000b0024239803b000a06c403e4005802e00147c08360801b179c0068209040e00d400e8028801b13c4191865f001a09f42ca8125022100160208033007a) (ReplayFast.packedGroup 1 0x40048023001a000c17480108007001400380010012000c01384f10646008c00685f31a0e3ac412b8013001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21828 : (runProg 6 (evenMask 217) (s21828,get4 s21828 0) p21828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h48 h68 h88 h90 h92 h94 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s21828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4504,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z972 28),Z5607,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u106 Z2393 106),(R (R Z7403 u24 24) u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3317⟩,⟨⟨(R u65 Z239 65),Z4812,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,Z6172,Z1168,Z1168⟩,Z2645,Z3619⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z5011 u76 76),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1495 u94 94),(R Z6532 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u127 Z2847 127),Z3873⟩,⟨⟨(R u79 Z743 79),Z5236,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R Z6955 u24 24) u88 88),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,(R u127 Z3152 127),Z4158⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4648,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),Z5746,(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨(R u49 Z2524 49),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨(R u102 Z291 102),(R Z4906 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1271 90),Z6226,(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u49 Z2706 49),Z3690⟩,⟨⟨(R u15 Z531 15),Z5070,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6670,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2907 u88 88),(R Z3976 u76 76)⟩,⟨⟨(R u15 Z761 15),(R Z5298 u107 107),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u48 Z2038 48),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3199,Z4244⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4740 u76 76),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1070,(R Z5980 u68 68),Z1070,Z1070⟩,⟨(R u113 Z2540 113),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3489⟩,⟨⟨(R u79 Z346 79),(R Z4934 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 Z1343 28),Z6328,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R Z2774 u38 38),Z3761⟩,⟨⟨(R u79 Z647 79),Z5126,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6764 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2961,Z4032⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5352,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2169 106),Z7186,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u63 Z3238 63),Z4301⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4771,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1100 u24 24),Z6108,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u113 Z2576 113),(R Z7703 u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3538⟩,⟨⟨(R u1 Z411 1),(R (R Z4964 u76 76) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u28 Z1404 28),(R (R Z6392 u24 24) u88 88),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u102 Z2795 102),Z3817⟩,⟨⟨Z695,Z5191,Z695,Z695⟩,⟨(R (R u100 (R (R Z1867 u68 68) u98 98) 100) u104 104),(R (R (R Z6832 u68 68) u94 94) u104 104),(R (R u100 (R (R Z1867 u68 68) u98 98) 100) u104 104),(R (R u100 (R (R Z1867 u68 68) u98 98) 100) u104 104)⟩,(R u63 Z3025 63),(R (R Z4098 u76 76) u107 107)⟩,⟨⟨Z922,Z5411,Z922,Z922⟩,⟨Z2339,(R Z7256 u98 98),Z2339,Z2339⟩,(R u127 Z3263 127),(R Z4364 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4532 u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u28 Z979 28),(R Z5652 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R (R Z7409 u24 24) u88 88),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,Z3324⟩,⟨⟨Z258,Z4838,Z258,Z258⟩,⟨(R Z1179 u88 88),(R (R Z6180 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2668 u36 36),Z3635⟩,⟨⟨(R u106 Z492 106),(R Z5048 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1502,(R Z6556 u98 98),Z1502,Z1502⟩,Z2855,Z3879⟩,⟨⟨(R u79 Z747 79),Z5246,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R Z6982 u94 94) u98 98),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,(R u127 Z3163 127),Z4180⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4700,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1037,(R Z5835 u124 124),Z1037,Z1037⟩,⟨(R u113 Z2528 113),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3413⟩,⟨⟨Z300,(R Z4913 u76 76),Z300,Z300⟩,⟨Z1280,(R (R Z6240 u24 24) u88 88),Z1280,Z1280⟩,(R u113 Z2731 113),Z3703⟩,⟨⟨Z567,Z5075,Z567,Z567⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6712,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2911 u88 88) u104 104),Z3986⟩,⟨⟨(R u15 Z766 15),(R Z5310 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7093 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3208,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4749 u76 76) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,(R Z5996 u68 68),Z1075,Z1075⟩,⟨(R u49 Z2545 49),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨Z366,(R Z4939 u76 76),Z366,Z366⟩,⟨Z1382,(R (R (R Z6357 u24 24) u88 88) u94 94),Z1382,Z1382⟩,(R Z2779 u38 38),Z3765⟩,⟨⟨(R u79 Z658 79),(R Z5136 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6790 u68 68),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R (R Z2988 u26 26) u42 42),Z4048⟩,⟨⟨(R Z885 u26 26),Z5362,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3249 127),Z4318⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4779,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1121,(R (R Z6116 u24 24) u88 88),Z1121,Z1121⟩,⟨(R u49 Z2598 49),(R Z7719 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3557⟩,⟨⟨(R u65 Z434 65),(R Z4983 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1414 28),(R Z6408 u94 94),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u102 Z2799 102),Z3830⟩,⟨⟨Z712,Z5200,Z712,Z712⟩,⟨(R u102 Z1899 102),(R (R Z6903 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3057 127),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨Z950,Z5432,Z950,Z950⟩,⟨Z2345,(R (R Z7293 u24 24) u88 88),Z2345,Z2345⟩,(R u63 (R u48 Z3267 48) 63),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4552,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,Z5662,Z986,Z986⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,Z3352⟩,⟨⟨(R u102 Z277 102),(R Z4857 u124 124),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1256 u26 26),(R Z6194 u98 98),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R Z2673 u36 36),Z3642⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R (R Z5056 u76 76) u124 124),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1509,(R Z6568 u98 98),Z1509,Z1509⟩,(R Z2881 u24 24),Z3886⟩,⟨⟨(R u79 Z751 79),Z5257,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,Z7049,Z1990,Z1990⟩,Z3175,Z4208⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4728,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1052,(R Z5868 u124 124),Z1052,Z1052⟩,⟨(R u113 Z2532 113),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3434⟩,⟨⟨(R u79 Z328 79),(R Z4920 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1324 90),Z6272,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2739 113),Z3733⟩,⟨⟨Z618,Z5085,Z618,Z618⟩,⟨(R Z1630 u24 24),(R (R Z6724 u68 68) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2932 49),Z4000⟩,⟨⟨(R u79 Z787 79),Z5316,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2115 106),(R Z7120 u94 94),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3220,Z4256⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1083,Z6034,Z1083,Z1083⟩,⟨(R u49 Z2549 49),(R (R Z7562 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3506⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4947 u76 76),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1390 u92 92),(R (R (R Z6364 u24 24) u88 88) u98 98),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u102 Z2787 102),Z3793⟩,⟨⟨Z677,Z5145,Z677,Z677⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z6797 u24 24) u68 68) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u106 Z2997 106),(R Z4058 u76 76)⟩,⟨⟨(R Z889 u26 26),(R Z5371 u124 124),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R (R Z7208 u24 24) u88 88) u104 104),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u127 Z3253 127),Z4326⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4784,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z6130 u98 98),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R u113 Z2622 113),Z3589⟩,⟨⟨(R u65 Z449 65),(R Z4990 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1464,Z6436,Z1464,Z1464⟩,(R u63 Z2815 63),Z3845⟩,⟨⟨(R Z720 u94 94),(R Z5206 u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u102 Z1906 102),(R Z6921 u94 94),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u28 Z3086 28),Z4123⟩,⟨⟨Z961,(R Z5486 u124 124),Z961,Z961⟩,⟨(R u48 Z2352 48),(R (R Z7311 u24 24) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u63 Z3271 63),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4638,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5707 u124 124),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u49 Z2512 49),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3375⟩,⟨⟨(R u102 Z286 102),(R Z4901 u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1264 90),(R Z6208 u104 104),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u100 Z2685 100),Z3665⟩,⟨⟨(R u15 Z517 15),Z5061,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1516,Z6616,Z1516,Z1516⟩,(R Z2885 u24 24),Z3930⟩,⟨⟨(R u79 Z757 79),Z5267,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2025 u104 104),Z7078,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3195,Z4236⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4735 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1059,(R Z5968 u68 68),Z1059,Z1059⟩,⟨(R u113 Z2536 113),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3460⟩,⟨⟨(R u79 Z340 79),(R Z4926 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R Z6296 u24 24) u88 88),(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,Z2750,Z3756⟩,⟨⟨(R u15 Z630 15),Z5099,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1659,(R (R (R Z6750 u24 24) u68 68) u88 88),Z1659,Z1659⟩,(R u113 Z2947 113),Z4008⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5340,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z7148,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R Z3227 u94 94),Z4272⟩⟩,⟨⟨⟨Z146,(R Z4766 u124 124),Z146,Z146⟩,⟨Z1093,(R Z6062 u98 98),Z1093,Z1093⟩,⟨(R u113 Z2569 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3525⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4953 u76 76),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u28 Z1400 28),(R (R Z6380 u24 24) u88 88),(R u28 Z1400 28),(R u28 Z1400 28)⟩,(R u102 Z2791 102),Z3800⟩,⟨⟨Z691,(R Z5170 u124 124),Z691,Z691⟩,⟨(R u100 Z1798 100),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u90 Z3009 90),(R Z4072 u76 76)⟩,⟨⟨(R u90 Z907 90),Z5396,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z2318 u47 47),(R (R Z7214 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3257 127),Z4352⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4791,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R Z6144 u104 104),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u113 Z2633 113),Z3614⟩,⟨⟨Z460,(R Z5001 u76 76),Z460,Z460⟩,⟨Z1490,(R Z6500 u94 94),Z1490,Z1490⟩,(R u127 Z2837 127),Z3860⟩,⟨⟨(R u15 Z732 15),Z5211,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1959 102),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u63 Z3127 63),Z4132⟩,⟨⟨Z966,Z5597,Z966,Z966⟩,⟨(R u102 Z2382 102),(R (R Z7346 u94 94) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3292 127),Z4484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4508 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R Z5630 u124 124),Z973,Z973⟩,⟨(R u102 Z2394 102),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3318⟩,⟨⟨Z244,Z4826,Z244,Z244⟩,⟨Z1171,Z6174,Z1171,Z1171⟩,Z2647,Z3620⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5033 u76 76),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1496 u94 94),(R Z6536 u98 98),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u127 Z2849 127),Z3874⟩,⟨⟨(R u79 Z744 79),Z5239,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R Z6956 u24 24) u88 88),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,(R u127 Z3153 127),Z4160⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4684 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5750 u124 124),Z1023,Z1023⟩,⟨(R u113 Z2525 113),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3397⟩,⟨⟨(R u102 Z292 102),(R Z4908 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1273,Z6228,Z1273,Z1273⟩,(R u49 Z2707 49),Z3691⟩,⟨⟨(R u79 Z550 79),(R Z5071 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6672,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2908 u88 88) u104 104),Z3978⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5302 u107 107),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u48 Z2039 48),(R (R Z7089 u24 24) u88 88),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3200,(R Z4245 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4743 u76 76),Z88,Z88⟩,⟨Z1071,(R (R Z5988 u68 68) u94 94),Z1071,Z1071⟩,⟨(R u49 Z2542 49),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨Z353,(R (R Z4935 u76 76) u124 124),Z353,Z353⟩,⟨Z1355,Z6336,Z1355,Z1355⟩,(R Z2776 u38 38),Z3762⟩,⟨⟨(R u79 Z648 79),Z5127,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2965,Z4038⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5355,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2172 106),(R (R Z7188 u24 24) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3245 63),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4772,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1108,Z6110,Z1108,Z1108⟩,⟨(R Z2593 u98 98),(R Z7708 u94 94),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3542⟩,⟨⟨(R u1 Z414 1),(R Z4965 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1411 28),(R (R Z6394 u24 24) u88 88),(R u28 Z1411 28),(R u28 Z1411 28)⟩,(R u102 Z2796 102),Z3823⟩,⟨⟨Z702,(R Z5192 u124 124),Z702,Z702⟩,⟨Z1871,(R (R Z6844 u68 68) u98 98),Z1871,Z1871⟩,(R u63 Z3031 63),(R (R Z4100 u76 76) u107 107)⟩,⟨⟨Z941,(R Z5415 u124 124),Z941,Z941⟩,⟨Z2342,(R Z7274 u104 104),Z2342,Z2342⟩,Z3264,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4536,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,Z5655,Z980,Z980⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R (R Z7410 u24 24) u88 88),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,Z3325⟩,⟨⟨Z261,Z4848,Z261,Z261⟩,⟨(R Z1180 u88 88),Z6184,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R Z2670 u36 36),Z3637⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R (R Z5049 u76 76) u124 124),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1503,(R Z6562 u98 98),Z1503,Z1503⟩,Z2859,Z3880⟩,⟨⟨(R u79 Z748 79),Z5247,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R Z6989 u94 94),Z1977,Z1977⟩,(R u127 Z3164 127),(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4704 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z5836,Z1046,Z1046⟩,⟨(R u113 Z2529 113),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3417⟩,⟨⟨(R u15 Z308 15),(R Z4916 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,Z6244,Z1287,Z1287⟩,(R u113 Z2732 113),Z3716⟩,⟨⟨(R u28 Z568 28),Z5077,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6715 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2912,Z3990⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5311,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2095,(R (R Z7094 u24 24) u88 88),Z2095,Z2095⟩,Z3211,Z4249⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4750 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1076,(R Z6008 u68 68),Z1076,Z1076⟩,⟨(R u49 Z2546 49),(R (R Z7554 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R Z374 u24 24),(R Z4940 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1383,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1383,Z1383⟩,Z2781,Z3769⟩,⟨⟨(R u79 Z659 79),Z5137,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z6793 u24 24) u68 68) u88 88),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R (R Z2989 u26 26) u42 42),(R Z4052 u76 76)⟩,⟨⟨(R Z886 u26 26),Z5365,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R (R Z7205 u24 24) u88 88) u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,(R u127 Z3250 127),Z4320⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4781,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6120,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u49 Z2606 49),(R (R Z7750 u98 98) u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3559⟩,⟨⟨(R u65 Z437 65),(R (R Z4985 u76 76) u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 (R Z1418 u26 26) 28),(R Z6412 u98 98),(R u28 (R Z1418 u26 26) 28),(R u28 (R Z1418 u26 26) 28)⟩,Z2801,Z3831⟩,⟨⟨Z715,(R Z5202 u107 107),Z715,Z715⟩,⟨(R u102 Z1900 102),(R Z6906 u94 94),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3062 127),(R Z4120 u76 76)⟩,⟨⟨Z951,(R Z5441 u124 124),Z951,Z951⟩,⟨Z2347,Z7304,Z2347,Z2347⟩,(R u63 Z3268 63),Z4438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4630,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z990 28),Z5701,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u49 Z2509 49),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3357⟩,⟨⟨Z281,Z4858,Z281,Z281⟩,⟨(R Z1259 u26 26),(R Z6196 u98 98),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u100 Z2679 100),Z3644⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z5057,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1510,Z6580,Z1510,Z1510⟩,(R Z2882 u24 24),(R Z3898 u76 76)⟩,⟨⟨(R u79 Z753 79),Z5260,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2001 u47 47),(R (R Z7054 u24 24) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3177,Z4210⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4732 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,(R Z5960 u68 68),Z1053,Z1053⟩,⟨(R u113 Z2533 113),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3452⟩,⟨⟨(R u79 Z331 79),(R Z4921 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1334 90),Z6280,(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u113 Z2743 113),Z3735⟩,⟨⟨(R u15 Z619 15),(R Z5086 u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z6728 u68 68),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,(R u113 Z2940 113),Z4002⟩,⟨⟨(R u79 Z792 79),Z5324,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 Z2116 106),(R Z7122 u94 94),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3224,Z4264⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4757,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1084,Z6042,Z1084,Z1084⟩,⟨(R u49 Z2550 49),(R (R Z7563 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3517⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4949 u76 76),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1392 u92 92),(R (R Z6368 u24 24) u88 88),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2788,Z3794⟩,⟨⟨Z688,(R Z5146 u124 124),Z688,Z688⟩,⟨Z1765,(R (R (R Z6798 u24 24) u68 68) u88 88),Z1765,Z1765⟩,(R u90 Z2998 90),(R Z4060 u76 76)⟩,⟨⟨(R u90 Z901 90),Z5372,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7211 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u127 Z3254 127),Z4328⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4786,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,(R Z6132 u98 98),Z1129,Z1129⟩,(R u113 Z2623 113),Z3595⟩,⟨⟨(R u65 Z452 65),(R Z4991 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1465,Z6448,Z1465,Z1465⟩,(R u63 Z2824 63),Z3847⟩,⟨⟨(R Z721 u94 94),Z5207,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1913,Z6929,Z1913,Z1913⟩,(R Z3092 u44 44),Z4124⟩,⟨⟨Z962,Z5587,Z962,Z962⟩,⟨Z2358,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2358,Z2358⟩,(R u63 (R u48 Z3272 48) 63),(R Z4464 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4640,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1019 u68 68) u88 88),Z5729,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u49 Z2514 49),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3378⟩,⟨⟨(R u102 Z288 102),Z4902,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1265 90),Z6212,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u100 Z2689 100),Z3680⟩,⟨⟨(R u15 Z518 15),Z5062,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1520,Z6628,Z1520,Z1520⟩,Z2886,(R Z3950 u107 107)⟩,⟨⟨Z758,Z5289,Z758,Z758⟩,⟨(R Z2027 u104 104),(R (R Z7082 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3196,Z4241⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4736 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1063,(R Z5970 u68 68),Z1063,Z1063⟩,⟨(R u113 Z2537 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3462⟩,⟨⟨(R u79 Z341 79),(R Z4929 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z6310 u98 98),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,Z2753,Z3758⟩,⟨⟨(R u15 Z634 15),(R Z5100 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6753 u68 68) u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2953 113),Z4018⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5341,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z7159,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R Z3228 u94 94),Z4284⟩⟩,⟨⟨⟨Z152,Z4767,Z152,Z152⟩,⟨Z1094,Z6094,Z1094,Z1094⟩,⟨(R u113 Z2571 113),(R (R Z7581 u94 94) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3527⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4954 u76 76),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u28 Z1401 28),(R (R Z6386 u24 24) u88 88),(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2792,Z3810⟩,⟨⟨Z692,Z5184,Z692,Z692⟩,⟨(R u100 Z1801 100),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u106 (R u90 Z3010 90) 106),(R Z4076 u76 76)⟩,⟨⟨(R u90 Z908 90),(R Z5405 u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2319 u47 47),(R (R Z7241 u94 94) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3258 127),Z4358⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4796,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),Z6148,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2634 113),Z3615⟩,⟨⟨Z470,(R Z5004 u76 76),Z470,Z470⟩,⟨Z1491,(R Z6512 u94 94),Z1491,Z1491⟩,(R u127 Z2840 127),Z3861⟩,⟨⟨(R u15 Z738 15),(R Z5220 u124 124),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1960 102),(R (R Z6950 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u63 Z3128 63),Z4140⟩,⟨⟨Z967,Z5600,Z967,Z967⟩,⟨Z2384,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2384,Z2384⟩,(R u127 Z3294 127),(R Z4492 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4512,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,Z5646,Z974,Z974⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7407 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨Z247,Z4827,Z247,Z247⟩,⟨(R Z1176 u88 88),Z6176,(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2652,Z3632⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z5034 u76 76) u124 124),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1497 u94 94),(R (R Z6544 u98 98) u104 104),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u127 Z2850 127),Z3875⟩,⟨⟨(R u79 Z745 79),Z5244,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6957 u24 24) u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u127 Z3154 127),(R Z4168 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4688 u107 107) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,Z5751,Z1025,Z1025⟩,⟨(R u113 Z2526 113),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3399⟩,⟨⟨(R u102 Z293 102),(R Z4909 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1274,Z6232,Z1274,Z1274⟩,(R u49 Z2719 49),Z3697⟩,⟨⟨(R u79 Z555 79),Z5072,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6696,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z2909 u88 88) u104 104),Z3980⟩,⟨⟨(R u15 Z763 15),(R Z5305 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2040,(R (R Z7091 u24 24) u88 88),Z2040,Z2040⟩,Z3201,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4746 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1072,(R (R Z5990 u68 68) u98 98),Z1072,Z1072⟩,⟨(R u49 Z2543 49),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩,⟨⟨Z354,(R Z4936 u76 76),Z354,Z354⟩,⟨Z1356,Z6348,Z1356,Z1356⟩,(R Z2777 u38 38),Z3763⟩,⟨⟨(R u79 Z656 79),Z5130,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6777 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2976,Z4040⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5360,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z7195 u104 104),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u63 (R Z3247 u47 47) 63),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4773,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1109,Z6112,Z1109,Z1109⟩,⟨Z2594,(R Z7710 u94 94),Z2594,Z2594⟩,Z3543⟩,⟨⟨(R u1 Z415 1),(R Z4979 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u28 Z1412 28),(R (R Z6398 u24 24) u88 88),(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2797,Z3826⟩,⟨⟨Z706,Z5195,Z706,Z706⟩,⟨(R Z1894 u38 38),(R (R Z6867 u68 68) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3036 63),(R Z4104 u76 76)⟩,⟨⟨Z948,Z5416,Z948,Z948⟩,⟨Z2343,Z7288,Z2343,Z2343⟩,(R u63 Z3265 63),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4544,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z984 28),Z5660,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z7437 u94 94) u104 104),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,Z3328⟩,⟨⟨(R Z270 u38 38),Z4851,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1181,(R Z6190 u94 94),Z1181,Z1181⟩,(R Z2671 u36 36),Z3639⟩,⟨⟨(R u90 Z502 90),(R Z5050 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1504,(R Z6564 u98 98),Z1504,Z1504⟩,Z2871,Z3881⟩,⟨⟨(R u79 Z749 79),Z5255,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1978,(R (R Z6994 u98 98) u104 104),Z1978,Z1978⟩,(R u127 Z3165 127),Z4188⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1048,(R (R Z5860 u107 107) u124 124),Z1048,Z1048⟩,⟨(R u113 Z2530 113),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3418⟩,⟨⟨(R u15 Z309 15),(R Z4918 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1322 90),(R Z6252 u94 94),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u113 Z2733 113),Z3718⟩,⟨⟨(R u28 Z579 28),Z5080,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1606,(R (R (R Z6717 u24 24) u68 68) u88 88),Z1606,Z1606⟩,(R u49 Z2920 49),Z3992⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5312 u124 124),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2096,Z7103,Z2096,Z2096⟩,Z3214,Z4251⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4751,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1081,(R Z6028 u68 68),Z1081,Z1081⟩,⟨(R u49 Z2547 49),(R (R Z7555 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3501⟩,⟨⟨(R Z377 u24 24),(R Z4941 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1388 u92 92),(R (R (R Z6360 u24 24) u88 88) u94 94),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u102 Z2782 102),Z3773⟩,⟨⟨(R u79 Z660 79),Z5140,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R (R Z2990 u26 26) u42 42),(R Z4054 u76 76)⟩,⟨⟨Z887,Z5368,Z887,Z887⟩,⟨Z2203,(R (R Z7206 u24 24) u88 88),Z2203,Z2203⟩,(R u127 Z3251 127),Z4322⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4782 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z6125 u94 94),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u49 Z2610 49),(R Z7768 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3561⟩,⟨⟨(R u65 Z440 65),(R Z4988 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z6416,Z1447,Z1447⟩,Z2806,Z3832⟩,⟨⟨(R Z718 u94 94),Z5203,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u102 Z1901 102),(R Z6910 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R (R Z3068 u107 107) u124 124),Z4121⟩,⟨⟨Z952,Z5456,Z952,Z952⟩,⟨Z2348,(R (R (R Z7309 u24 24) u88 88) u94 94),Z2348,Z2348⟩,(R u63 Z3269 63),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,(R Z5705 u124 124),Z1000,Z1000⟩,⟨(R u49 Z2510 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3359⟩,⟨⟨(R u102 Z282 102),(R Z4881 u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1260 u26 26),Z6200,(R Z1260 u26 26),(R Z1260 u26 26)⟩,Z2680,Z3661⟩,⟨⟨Z512,Z5058,Z512,Z512⟩,⟨Z1514,Z6588,Z1514,Z1514⟩,(R Z2883 u24 24),Z3902⟩,⟨⟨(R u79 Z754 79),Z5265,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2002 u47 47),(R (R Z7068 u24 24) u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3186,Z4212⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4733 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1057,(R Z5962 u68 68),Z1057,Z1057⟩,⟨(R u113 Z2534 113),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3456⟩,⟨⟨(R u79 Z334 79),(R Z4922 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z6292,(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,(R u113 Z2744 113),Z3739⟩,⟨⟨(R u15 Z621 15),Z5087,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z6734 u24 24) u68 68) u88 88),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,(R u113 Z2943 113),Z4004⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5325 u124 124),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u106 Z2119 106),(R Z7124 u94 94),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R Z3225 u94 94),Z4266⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1085,(R (R Z6046 u24 24) u88 88),Z1085,Z1085⟩,⟨(R u49 Z2551 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3521⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z4950 u76 76) u124 124),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1393,(R (R Z6370 u24 24) u88 88),Z1393,Z1393⟩,(R u102 Z2789 102),Z3797⟩,⟨⟨Z689,Z5147,Z689,Z689⟩,⟨(R Z1788 u36 36),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u106 (R u90 Z3001 90) 106),(R Z4062 u76 76)⟩,⟨⟨(R u90 Z904 90),Z5394,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2295,(R (R Z7212 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3255 127),(R Z4348 u107 107)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4787,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,Z6136,Z1141,Z1141⟩,(R u113 Z2624 113),Z3596⟩,⟨⟨Z455,(R Z4999 u76 76),Z455,Z455⟩,⟨Z1470,(R (R Z6494 u94 94) u98 98),Z1470,Z1470⟩,(R u63 Z2826 63),Z3848⟩,⟨⟨(R Z722 u94 94),Z5209,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1923,(R (R Z6932 u24 24) u88 88),Z1923,Z1923⟩,Z3124,Z4126⟩,⟨⟨Z963,Z5595,Z963,Z963⟩,⟨(R u48 Z2364 48),(R (R Z7317 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u63 Z3273 63),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4644 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1020 u68 68) u92 92),(R Z5730 u124 124),(R (R Z1020 u68 68) u92 92),(R (R Z1020 u68 68) u92 92)⟩,⟨(R u49 Z2515 49),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3380⟩,⟨⟨(R u102 Z289 102),(R Z4904 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u90 Z1267 90),Z6218,(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u100 Z2692 100),Z3684⟩,⟨⟨(R u15 Z519 15),Z5065,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6660,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2896,Z3954⟩,⟨⟨(R u15 Z759 15),(R Z5290 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2028 u104 104),(R (R (R Z7084 u24 24) u88 88) u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3197,Z4242⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4738 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1064,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1064,Z1064⟩,⟨(R u113 Z2538 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3465⟩,⟨⟨(R u79 Z343 79),(R (R Z4931 u76 76) u107 107),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),(R Z6312 u98 98),(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,Z2764,Z3759⟩,⟨⟨(R u79 Z645 79),Z5116,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6760 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2956 113),Z4020⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5349,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z7174 u24 24) u88 88),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R Z3229 u94 94),(R Z4292 u107 107)⟩⟩,⟨⟨⟨Z158,Z4768,Z158,Z158⟩,⟨Z1095,Z6102,Z1095,Z1095⟩,⟨(R u113 Z2572 113),(R (R (R Z7690 u94 94) u98 98) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3531⟩,⟨⟨Z406,(R Z4955 u76 76),Z406,Z406⟩,⟨(R u28 Z1402 28),(R (R Z6388 u24 24) u88 88),(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u102 Z2793 102),Z3813⟩,⟨⟨Z693,(R Z5185 u124 124),Z693,Z693⟩,⟨(R Z1817 u107 107),(R (R (R Z6805 u24 24) u68 68) u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u106 (R u90 Z3011 90) 106),(R Z4080 u76 76)⟩,⟨⟨Z913,Z5409,Z913,Z913⟩,⟨Z2329,(R Z7244 u94 94),Z2329,Z2329⟩,(R u127 Z3260 127),Z4360⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4797 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z6164,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2635 113),Z3617⟩,⟨⟨(R Z480 u26 26),(R Z5009 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1492,(R Z6520 u94 94),Z1492,Z1492⟩,(R u127 Z2841 127),Z3866⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5221,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u102 Z1970 102),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u63 Z3140 63),Z4144⟩,⟨⟨Z969,Z5605,Z969,Z969⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,(R u127 Z3299 127),Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z978 28),(R Z5650 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7408 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3323⟩,⟨⟨Z249,(R Z4836 u124 124),Z249,Z249⟩,⟨(R Z1177 u88 88),(R (R Z6178 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2665,Z3633⟩,⟨⟨(R u90 Z491 90),(R (R (R Z5045 u76 76) u107 107) u124 124),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1499,(R Z6548 u98 98),Z1499,Z1499⟩,(R u127 Z2852 127),Z3878⟩,⟨⟨(R u79 Z746 79),(R Z5245 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R Z6958 u24 24) u88 88),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,(R u127 Z3162 127),Z4172⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4692 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1026,(R Z5752 u124 124),Z1026,Z1026⟩,⟨(R u113 Z2527 113),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3412⟩,⟨⟨Z294,(R Z4910 u76 76),Z294,Z294⟩,⟨Z1277,(R (R Z6238 u24 24) u88 88),Z1277,Z1277⟩,(R u113 Z2727 113),Z3701⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z5073,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6700,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2910 u88 88) u104 104),Z3984⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5306,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u48 Z2050 48),(R (R Z7092 u24 24) u88 88),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3203,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4748 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1074,(R (R Z5992 u68 68) u98 98),Z1074,Z1074⟩,⟨(R u49 Z2544 49),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩,⟨⟨Z357,(R Z4937 u76 76),Z357,Z357⟩,⟨Z1381,(R (R Z6350 u24 24) u88 88),Z1381,Z1381⟩,(R Z2778 u38 38),Z3764⟩,⟨⟨(R u79 Z657 79),Z5135,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2986 u42 42),(R Z4044 u124 124)⟩,⟨⟨Z864,(R Z5361 u124 124),Z864,Z864⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7198,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u127 Z3248 127),Z4312⟩⟩,⟨⟨⟨Z194,Z4776,Z194,Z194⟩,⟨Z1112,(R (R Z6114 u24 24) u88 88),Z1112,Z1112⟩,⟨(R u49 Z2597 49),(R (R Z7716 u94 94) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3553⟩,⟨⟨(R u1 Z426 1),(R Z4980 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u28 Z1413 28),(R (R Z6400 u24 24) u88 88),(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R u102 Z2798 102),Z3829⟩,⟨⟨Z708,Z5197,Z708,Z708⟩,⟨(R Z1896 u38 38),(R (R Z6887 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3037 63),(R Z4112 u76 76)⟩,⟨⟨Z949,(R Z5417 u124 124),Z949,Z949⟩,⟨Z2344,Z7292,Z2344,Z2344⟩,(R u63 Z3266 63),Z4424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4548 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z985 28),(R Z5661 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z7484,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3351⟩,⟨⟨(R Z272 u38 38),Z4856,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1235,(R Z6192 u94 94),Z1235,Z1235⟩,(R Z2672 u36 36),Z3641⟩,⟨⟨(R u106 Z503 106),(R (R Z5054 u76 76) u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1508,(R Z6566 u98 98),Z1508,Z1508⟩,Z2880,Z3885⟩,⟨⟨(R u79 Z750 79),(R Z5256 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1989,(R (R Z7039 u24 24) u88 88),Z1989,Z1989⟩,(R u127 Z3166 127),Z4192⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4724 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,Z5867,Z1051,Z1051⟩,⟨(R u113 Z2531 113),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3420⟩,⟨⟨(R u15 Z320 15),(R (R Z4919 u76 76) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1323 90),(R Z6256 u98 98),(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u113 Z2738 113),Z3719⟩,⟨⟨(R Z587 u44 44),Z5083,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u28 Z1618 28),(R (R Z6720 u68 68) u94 94),(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R u49 Z2921 49),Z3998⟩,⟨⟨(R u79 Z786 79),Z5315,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2108 u42 42),(R Z7119 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3217,Z4254⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4752,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1082,Z6032,Z1082,Z1082⟩,⟨(R u49 Z2548 49),(R (R Z7561 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3505⟩,⟨⟨(R Z378 u24 24),(R Z4944 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1389 u92 92),(R (R (R Z6362 u24 24) u88 88) u98 98),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2783,Z3774⟩,⟨⟨Z671,Z5143,Z671,Z671⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R (R Z2991 u26 26) u42 42),(R Z4056 u76 76)⟩,⟨⟨(R Z888 u26 26),Z5370,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2204,(R (R Z7207 u24 24) u88 88),Z2204,Z2204⟩,(R u127 Z3252 127),Z4324⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4783,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z6128 u94 94),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u113 Z2621 113),Z3587⟩,⟨⟨(R u65 Z446 65),(R (R Z4989 u76 76) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z6428,Z1452,Z1452⟩,(R u63 Z2814 63),Z3842⟩,⟨⟨Z719,Z5205,Z719,Z719⟩,⟨(R u102 Z1905 102),(R (R Z6918 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u28 Z3075 28),Z4122⟩,⟨⟨Z960,(R Z5462 u124 124),Z960,Z960⟩,⟨(R u48 Z2351 48),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u63 (R u48 Z3270 48) 63),(R Z4448 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z5706,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨(R u49 Z2511 49),(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3372⟩,⟨⟨(R u102 Z283 102),Z4882,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u90 Z1262 90),Z6202,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u100 Z2683 100),Z3663⟩,⟨⟨(R u15 Z513 15),Z5060,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1515,Z6600,Z1515,Z1515⟩,(R Z2884 u24 24),Z3914⟩,⟨⟨(R u79 Z755 79),(R Z5266 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2024 u104 104),(R Z7071 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3194,Z4224⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4734 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,(R Z5964 u68 68),Z1058,Z1058⟩,⟨(R u113 Z2535 113),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3458⟩,⟨⟨(R u79 Z335 79),(R Z4924 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R Z6294 u24 24) u88 88),(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,(R u113 Z2745 113),Z3741⟩,⟨⟨(R u15 Z622 15),Z5094,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z6741 u68 68) u104 104),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u113 Z2946 113),Z4006⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5326,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2135 u107 107),(R Z7133 u98 98),(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R Z3226 u94 94),Z4268⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4765,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1086,(R (R Z6048 u24 24) u88 88),Z1086,Z1086⟩,⟨(R u113 Z2568 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3524⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4951 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u28 Z1399 28),(R (R Z6378 u24 24) u88 88),(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2790,Z3799⟩,⟨⟨Z690,Z5169,Z690,Z690⟩,⟨(R u100 Z1797 100),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u106 Z3008 106),(R Z4064 u76 76)⟩,⟨⟨(R u90 Z905 90),(R Z5395 u124 124),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2300,(R (R Z7213 u24 24) u88 88),Z2300,Z2300⟩,(R u127 Z3256 127),Z4350⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4788,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,Z6140,Z1145,Z1145⟩,(R u113 Z2632 113),Z3613⟩,⟨⟨Z459,(R (R Z5000 u76 76) u124 124),Z459,Z459⟩,⟨Z1471,(R (R Z6496 u94 94) u98 98),Z1471,Z1471⟩,(R u127 Z2834 127),Z3854⟩,⟨⟨(R Z723 u94 94),Z5210,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u102 Z1958 102),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u63 Z3125 63),Z4130⟩,⟨⟨Z965,(R Z5596 u124 124),Z965,Z965⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z7318 u24 24) u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,(R u63 (R u48 Z3274 48) 63),Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4646,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R Z5745 u124 124),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨(R u49 Z2518 49),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3392⟩,⟨⟨Z290,(R Z4905 u76 76),Z290,Z290⟩,⟨(R u90 Z1268 90),Z6220,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R Z2695 u124 124),Z3686⟩,⟨⟨(R u15 Z524 15),Z5068,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6668,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2906 u104 104),(R Z3966 u124 124)⟩,⟨⟨(R u15 Z760 15),Z5291,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2029,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2029,Z2029⟩,Z3198,Z4243⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4739 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1069,(R (R (R Z5976 u24 24) u68 68) u88 88),Z1069,Z1069⟩,⟨(R u113 Z2539 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3467⟩,⟨⟨(R u79 Z344 79),(R Z4932 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z6326,Z1341,Z1341⟩,Z2768,Z3760⟩,⟨⟨(R u79 Z646 79),(R Z5125 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6762 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2958 113),(R Z4028 u107 107)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5350 u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u106 Z2168 106),Z7184,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 Z3234 63),Z4296⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4769,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1096,Z6104,Z1096,Z1096⟩,⟨(R u113 Z2574 113),(R (R Z7693 u94 94) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3536⟩,⟨⟨(R u1 Z408 1),(R Z4958 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 Z1403 28),(R (R Z6390 u24 24) u88 88),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2794,Z3816⟩,⟨⟨Z694,(R Z5190 u124 124),Z694,Z694⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u63 Z3024 63),(R Z4092 u76 76)⟩,⟨⟨Z917,(R Z5410 u124 124),Z917,Z917⟩,⟨Z2338,(R Z7255 u98 98),Z2338,Z2338⟩,(R u127 Z3261 127),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4798,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,Z6168,Z1167,Z1167⟩,(R u113 Z2636 113),Z3618⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z5010 u76 76) u124 124),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1494 u94 94),(R Z6528 u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u127 Z2846 127),Z3868⟩,⟨⟨(R u79 Z742 79),Z5235,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R Z6953 u24 24) u88 88),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,(R u127 Z3151 127),Z4148⟩,⟨⟨Z970,(R Z5606 u124 124),Z970,Z970⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z7402 u24 24) u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,(R (R Z3316 u112 112) u124 124),Z4502⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21828 ok21828)
