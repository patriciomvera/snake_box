import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s34545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 882808887232200764) (lf 57349)) (node (lf 417827) (lf 7527172385566955733016) (lf 417827) (lf 417827)) (node (lf 13490512009) (lf 107758515421220) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 9002893888271801679880) (lf 7315742763) (lf 7315742763))) (node (node (lf 900803497552822404) (lf 3293515) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384971407) (lf 7527172400960118521908) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174915785) (lf 1004403883919212594) (lf 16174915785) (lf 16174915785)) (node (lf 16846315731) (lf 9002893894868871446548) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182728842672787832836) (lf 3506545) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 138555109113976) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 1004411581708681284) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 107759387836452) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550643867) (lf 14362632278) (lf 12550643867) (lf 12550643867)) (node (lf 8389107741) (lf 105012488011784) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 134155384815708) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 8560172049193664806954) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335431) (lf 3391789) (lf 103361341521980) (lf 1335431)) (node (lf 15503581351) (lf 100066027552796) (lf 15503581351) (lf 15503581351)) (node (lf 50033081278475) (lf 127558314950692) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584194637) (lf 846758097832935444) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758603403) (lf 3293523) (lf 13758603403) (lf 13758603403)) (node (lf 133603213631667) (lf 9150503894947532996662) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134419) (lf 1099000916571226162) (lf 14430134419) (lf 14430134419)) (node (lf 16712114419) (lf 801731996492808228) (lf 16712114419) (lf 16712114419))) (node (node (lf 12147990677) (lf 3219847) (lf 12147990677) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 8043744298613848326220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1099000917779185732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 127550597431332) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164998020239958036) (lf 927851485340483656) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564847) (lf 1004393986301149204) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 8559955857719852957704) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 828760195219259442) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 1044943972181180486) (lf 13221568645)) (node (lf 127555698213000) (lf 9298122869240100470812) (lf 127555698213000) (lf 127555698213000)) (node (lf 1679437) (lf 1004413778718703654) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 7231889370199221420052) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3277149) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412517) (lf 113263120072776) (lf 64324987412517) (lf 64324987412517)) (node (lf 47834326425623) (lf 1044940129259290680) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147507) (lf 93465736462372) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642887) (lf 1597456) (lf 14429642887) (lf 14429642887)) (node (lf 1116994424628740248) (lf 9298276029010826690656) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1826911) (lf 1098987168514957382) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 8560136018197622521894) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 516111) (lf 14362001424) (lf 516111) (lf 516111)) (node (lf 15369609413) (lf 1004411578487455764) (lf 15369609413) (lf 15369609413)) (node (lf 15638257831) (lf 6936723444023752441864) (lf 15638257831) (lf 15638257831)) (node (lf 3383707) (lf 1098976173398655026) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13355835527) (lf 13355835527)) (node (lf 7315365925) (lf 136351119769646) (lf 7315365925) (lf 7315365925)) (node (lf 12322848423038629232654) (lf 882810541734133802) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974505) (lf 8560117993903508357140) (lf 1974505) (lf 1974505))) (node (node (lf 5570453523) (lf 3342691) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025331) (lf 131955220676686) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761433) (lf 945859282216828988) (lf 1761433) (lf 1761433)) (node (lf 66528440393833) (lf 101161244229668) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88520954912905) (lf 12215148598) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260044443) (lf 747672311309844488) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843361) (lf 1044950575089516626) (lf 1843361) (lf 1843361)) (node (lf 1007735) (lf 9002812842170206535722) (lf 1007735) (lf 1007735))) (node (node (lf 1826959) (lf 98966247473176) (lf 1826959) (lf 1826959)) (node (lf 7896134315035445444742) (lf 122605479493652) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860028488) (lf 7305739390291907379208) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326229) (lf 891813887463702584) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548869) (lf 3227941) (lf 891816086486958140) (lf 548869)) (node (lf 6778429477) (lf 8043708241229526974488) (lf 6778429477) (lf 6778429477)) (node (lf 15638012101) (lf 122608834625572) (lf 15638012101) (lf 15638012101)) (node (lf 16040943819) (lf 8560199052099731406856) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885902347) (lf 3457357) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 9298059832039456702516) (lf 1466419) (lf 1466419)) (node (lf 131955221430472) (lf 882803389875388466) (lf 131955221430472) (lf 131955221430472)) (node (lf 2007157) (lf 909808494763917332) (lf 2007157) (lf 2007157))) (node (node (lf 10182836931263069331460) (lf 3277173) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717107957927) (lf 7896134315027861192776) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 945863680263340100) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854497302812360888) (lf 108858899480612) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 15033172003) (lf 12550627467) (lf 12550627467)) (node (lf 139100905971869) (lf 1044909887320743944) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990891) (lf 1099005865245966440) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 909820590465564714) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3408175) (lf 1098981670956924988) (lf 1597579)) (node (lf 127005338427527) (lf 112160655638556) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233316286277107722) (lf 14966161444) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211051) (lf 81370034765844) (lf 7584211051) (lf 7584211051))) (node (node (lf 13691338884) (lf 3473751) (lf 13691338884) (lf 13691338884)) (node (lf 8929043885775664726162) (lf 109963645616186) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728709) (lf 882806688410271800) (lf 1728709) (lf 1728709)) (node (lf 16443662517) (lf 1044926379994693668) (lf 16443662517) (lf 16443662517))) (node (node (lf 1677910035) (lf 3506557) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136281) (lf 9150666036628746534988) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605901) (lf 945864786217418822) (lf 68725718605901) (lf 68725718605901)) (node (lf 9298289549712696230074) (lf 7231889380094826070054) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805813397) (lf 783712100156669968) (lf 10805813397) (lf 10805813397)) (node (lf 680003) (lf 801722103908155412) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 765686706262540296) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 8560136024794692288562) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 1098987168515063878) (lf 1006706695)) (node (lf 90068884532267569981440010) (lf 9298167905236374257692) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59929625468997) (lf 122606687322150) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 9002776801278559600660) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3375457) (lf 13892968591) (lf 13892968591)) (node (lf 64325524332597) (lf 131954818023496) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038389123694614) (lf 101162318291000) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896951) (lf 882803388063301668) (lf 7986896951) (lf 7986896951))) (node (node (lf 13745439023113) (lf 10200834072) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665770) (lf 12818571300) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 111063492952138) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 882796793678037030) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319063) (lf 16643981328) (lf 1319063) (lf 1319063)) (node (lf 56630687948871) (lf 945860935041040404) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 7231889363602151653384) (lf 16577781927) (lf 16577781927)) (node (lf 3293449) (lf 7231970454783723536440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 164933992415268) (lf 100067638165556) (lf 164933992415268) (lf 164933992415268)) (node (lf 16040714443) (lf 1004411579963850794) (lf 16040714443) (lf 16040714443)) (node (lf 7852679219) (lf 7305757411287486660628) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 3309929) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 131955757547606) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868569) (lf 103360469106748) (lf 16711868569) (lf 16711868569)) (node (lf 113643749955258445950943288) (lf 882808885621522468) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416393365) (lf 13422362659) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 1004400582565707784) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 115455969452114) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 828755796099006506) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830097) (lf 9297969744653746339864) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 105014500835364) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 9002839845076273135624) (lf 15638257865) (lf 15638257865)) (node (lf 3490073) (lf 909828285973217336) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 8560199080687033729084) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 9298140881439586730008) (lf 56628540203047) (lf 56628540203047)) (node (lf 1908937) (lf 115461539381284) (lf 1908937) (lf 1908937)) (node (lf 15772246187) (lf 74774039199752) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269899) (lf 3440975) (lf 1269899) (lf 1269899)) (node (lf 92484965266054652776169490) (lf 109963377180726) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728595) (lf 945860937054306354) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 945837292856688660) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537312403) (lf 3375481) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 9150566955237920948296) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825607806998102042) (lf 1044942878508122180) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255332443) (lf 111057922768932) (lf 8255332443) (lf 8255332443))) (node (node (lf 1286173) (lf 16107044899) (lf 1286173) (lf 1286173)) (node (lf 138551150198940) (lf 122604674187272) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 134148204101727) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 1044928579018391594) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 8560199085085080240196) (lf 1409359877)) (node (lf 1908903) (lf 131951865233436) (lf 1908903) (lf 1908903)) (node (lf 129207314784459) (lf 860280998456541222) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449731119) (lf 6789149498030877360148) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 33538930286643) (lf 123157785346106) (lf 33538930286643) (lf 33538930286643)) (node (lf 16443400341) (lf 1004411580903374904) (lf 16443400341) (lf 16443400341)) (node (lf 136905641205941) (lf 828755793682972708) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838921751) (lf 3408255) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 8265123247394833252438) (lf 12416639157) (lf 12416639157)) (node (lf 53332555702301) (lf 122608834805830) (lf 53332555702301) (lf 53332555702301)) (node (lf 70926889558125) (lf 6936777503711955402790) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 846764701413228692) (lf 11677319184) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1728707) (lf 1004403881905946644) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 882780298319003656) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 8560172053591711318066) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3440955) (lf 1044946171472969802) (lf 2617368583)) (node (lf 837765199679471754) (lf 98967723868206) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495254456089550916) (lf 91266713640998) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 1657386792662171752) (lf 7305712375291212873748) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 149535729000462) (lf 3490145) (lf 149535729000462) (lf 149535729000462)) (node (lf 33538661720085) (lf 117661435084876) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430036119) (lf 1099000916973879352) (lf 14430036119) (lf 14430036119)) (node (lf 16712130743) (lf 1044932977064558628) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598996) (lf 10940022812) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399648923) (lf 127558314950719) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 1044957722653294666) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975676) (lf 8560199068592405823526) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269911) (lf 1135030259721961488) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 81370236551188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 6789203534629336137736) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 9002857885863061717048) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133315338245) (lf 3293511) (lf 40133315338245) (lf 40133315338245)) (node (lf 11142328850567594852366) (lf 112162266251316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 122606955757610) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 8560136008302017871892) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 3309933) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571348) (lf 131956025983066) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 2040009) (lf 105015977803836) (lf 2040009) (lf 2040009)) (node (lf 13872528070710125199416) (lf 103360267517988) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6789122479188201341064) (lf 13690830883) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33539064504349) (lf 882810539452432392) (lf 33539064504349) (lf 33539064504349)) (node (lf 843811) (lf 127556167467100) (lf 843811) (lf 843811)) (node (lf 2105567) (lf 7231970447087142141994) (lf 2105567) (lf 2105567))) (node (node (lf 6509830161) (lf 112160387203096) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 122606955348004) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 7748479262460251439112) (lf 15638241481) (lf 15638241481)) (node (lf 3391773) (lf 1044936275599786040) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 8560235109484052758588) (lf 1335429)) (node (lf 10847144912192639614982) (lf 9298275989428408090648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50033081294923) (lf 6376095780) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792478797) (lf 747678904554389524) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624270987) (lf 3162451) (lf 13624270987) (lf 13624270987)) (node (lf 100617462112403) (lf 123157516910646) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470404365078690807826) (lf 1044940128856637490) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724918087124272316468) (lf 1044916484659019796) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537345173) (lf 3473785) (lf 10537345173) (lf 10537345173)) (node (lf 7010591510958326464662) (lf 9298167929425630068808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868874) (lf 107759388057668) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599019) (lf 115455969345572) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478020867438799962132) (lf 16644333688) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516151) (lf 105013292859412) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 6789068426640514777096) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 9003056036550084984874) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 9003056050843736145988) (lf 4630683653)) (node (lf 1515657) (lf 8043681221830785957916) (lf 1515657) (lf 1515657)) (node (lf 8043708269824413548682) (lf 1004406082137194534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 9002758786880050085908) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3539291) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834789) (lf 8043681238323460374586) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443285653) (lf 945857083193573432) (lf 16443285653) (lf 16443285653)) (node (lf 16980549813) (lf 909820588183601188) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429659287) (lf 89620666875920) (lf 14429659287) (lf 14429659287)) (node (lf 16711622839) (lf 9150593986731289870426) (lf 16711622839) (lf 16711622839)) (node (lf 12839366271999406604316) (lf 108864469827654) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727329366077) (lf 828753598149492774) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778273) (lf 12482723856) (lf 778273) (lf 778273)) (node (lf 97926681079912863791333380) (lf 882786897200971796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1044909887320260616) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 9002902918560800620594) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 1098993765584830546) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 113261375242286) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679557) (lf 860288695306485802) (lf 1679557) (lf 1679557)) (node (lf 16175194345) (lf 6936804515414115024916) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812111379) (lf 3195235) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 136353133035596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 891817742196850748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 882806686598234148) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 13087653934) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001394393243) (lf 1004384089891045384) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450695200) (lf 1098989367538212938) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056891) (lf 1098969576329019430) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 8264843990133075312664) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 1044957719029415956) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044900) (lf 8560090965708674318344) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178773) (lf 882806688208945208) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205143287027277828) (lf 3162443) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16040452267) (lf 123157382692916) (lf 16040452267) (lf 16040452267)) (node (lf 15101190345) (lf 93465736896554) (lf 15101190345) (lf 15101190345)) (node (lf 16443662547) (lf 7453367392674450538516) (lf 16443662547) (lf 16443662547))) (node (node (lf 29138736029715) (lf 3408241) (lf 29138736029715) (lf 29138736029715)) (node (lf 1098981675520925844) (lf 136354475212896) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 15101141145) (lf 1098981670956818492) (lf 15101141145) (lf 15101141145)) (node (lf 16712130745) (lf 891820483057057828) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107389979) (lf 13825064995) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 1004411577682149384) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 7248535644) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 9002857878166480322602) (lf 2056415) (lf 2056415))) (node (node (lf 123156108116120) (lf 123155503644696) (lf 123156108116120) (lf 123156108116120)) (node (lf 128106595147973) (lf 122607894986788) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 9002857859474782650376) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522845) (lf 1098979471933669432) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 8560172059089269456956) (lf 90117)) (node (lf 1368227) (lf 7600959361861928157208) (lf 1368227) (lf 1368227)) (node (lf 15638012103) (lf 122608700391460) (lf 15638012103) (lf 15638012103)) (node (lf 7449960491) (lf 891787499184635912) (lf 7449960491) (lf 7449960491))) (node (node (lf 1138699) (lf 3342667) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 7896107282434980642868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079629) (lf 860290894866645042) (lf 16175079629) (lf 16175079629)) (node (lf 16846315699) (lf 8560181044298291658772) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182836931263069331474) (lf 3539313) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 93696104730989123407855638) (lf 8043699260418551283784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 909834883244310596) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018089) (lf 1098986069003108388) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698127515) (lf 14362894422) (lf 14698127515) (lf 14698127515)) (node (lf 103916399665309) (lf 74773166784520) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925351) (lf 127556167499880) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 882798992701292586) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597575) (lf 3457325) (lf 1098981670956793916) (lf 1597575)) (node (lf 12282290311) (lf 102265050841116) (lf 12282290311) (lf 12282290311)) (node (lf 99740291233317385855918146) (lf 7248273444) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389501005) (lf 882786895388770324) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758603397) (lf 3342675) (lf 13758603397) (lf 13758603397)) (node (lf 133603213598867) (lf 8043708257722201391158) (lf 133603213598867) (lf 133603213598867)) (node (lf 16309248211) (lf 860290895269298232) (lf 16309248211) (lf 16309248211)) (node (lf 136905641320629) (lf 846767993437601828) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925125) (lf 3391869) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 8265123241897275113548) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 909835989198389318) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250203) (lf 1099005860212703268) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361557) (lf 1008916278633300040) (lf 10537361557) (lf 10537361557)) (node (lf 565315) (lf 860280997248581652) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 666607518889443336) (lf 6778560549) (lf 6778560549)) (node (lf 1157563659344281824) (lf 9002839868166017318962) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1220741) (lf 3424567) (lf 108858899660870) (lf 1220741)) (node (lf 1400875) (lf 9150566931048665137180) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 945847187588923430) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 765693306687799316) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3293533) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 117661166649416) (lf 64324987412501) (lf 64324987412501)) (node (lf 12617996332616565440534) (lf 1044936275599810616) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147495) (lf 1098971775351734308) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429905047) (lf 109962102112272) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 9298276037806919712880) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1099000917913403462) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 846767996659007526) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778255) (lf 14630469648) (lf 778255) (lf 778255)) (node (lf 8412634141899923931268) (lf 909832138022010900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 747672312182259720) (lf 16040911047) (lf 16040911047)) (node (lf 3178761) (lf 1044932977333436466) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 11208417415) (lf 11208417415)) (node (lf 164930771042340) (lf 138550143057966) (lf 164930771042340) (lf 164930771042340)) (node (lf 12322920488879339945998) (lf 882798991828877354) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2105585) (lf 828743702544842772) (lf 2105585) (lf 2105585))) (node (node (lf 10134659219) (lf 3178857) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 136353267253326) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101255881) (lf 1004418178241675324) (lf 15101255881) (lf 15101255881)) (node (lf 70926621122665) (lf 1044936275599491108) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 101715631349909) (lf 13087719478) (lf 101715631349909) (lf 101715631349909)) (node (lf 7010609527555859234970) (lf 1004393985495842824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17248821409) (lf 1044950569250971730) (lf 17248821409) (lf 17248821409)) (node (lf 1007727) (lf 6936804527508742930474) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627507527822) (lf 7379508360984463310872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 1098983322371915796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145191) (lf 828737104401334280) (lf 16175145191) (lf 16175145191)) (node (lf 3375385) (lf 8560181064089500958776) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 90119) (lf 3260709) (lf 8560181066288524214332) (lf 90119)) (node (lf 10773348927598900822020) (lf 8265069170114444247064) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495625) (lf 111063492804644) (lf 13490495625) (lf 13490495625)) (node (lf 16040943787) (lf 909801898767892488) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033385995) (lf 3490125) (lf 5033385995) (lf 5033385995)) (node (lf 32439284441139) (lf 8043708256622689763380) (lf 32439284441139) (lf 32439284441139)) (node (lf 131956429406412) (lf 1004410480989077554) (lf 131956429406412) (lf 131956429406412)) (node (lf 68727597867123) (lf 8560199058696801173524) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321931657363) (lf 3309941) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957911) (lf 8043708267617806041160) (lf 101717107957911) (lf 101717107957911)) (node (lf 104575551798932480008470554) (lf 1004418178778546244) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056315) (lf 1098987168514752548) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 15033720928) (lf 14698111115) (lf 14698111115)) (node (lf 103916332548252) (lf 1044957718224109576) (lf 103916332548252) (lf 103916332548252)) (node (lf 1925315) (lf 1099005860212703327) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 945849386410852394) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597587) (lf 3457327) (lf 891820484533469252) (lf 1597587)) (node (lf 8486322024707295297670) (lf 113260167282716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 134153237332004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 1044916484390027284) (lf 7584211047) (lf 7584211047))) (node (node (lf 13691486346) (lf 3490135) (lf 13691486346) (lf 13691486346)) (node (lf 8929061900174174208146) (lf 112162668904506) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2007251) (lf 1004410481391730744) (lf 2007251) (lf 2007251)) (node (lf 139104933028069) (lf 91266713174052) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1677910023) (lf 3539325) (lf 1677910023) (lf 1677910023)) (node (lf 66524279119897) (lf 9298276018015710412876) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398229021) (lf 945864779774967878) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 7305676356389798494246) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638229) (lf 837755296490422288) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 1004400583371014164) (lf 1614019) (lf 1614019)) (node (lf 134155989721284) (lf 801715503818375176) (lf 134155989721284) (lf 134155989721284)) (node (lf 3219847) (lf 846774593728774194) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3277113) (lf 8560235117180634153034) (lf 1543577607)) (node (lf 102816082649227) (lf 9298239962830412316700) (lf 102816082649227) (lf 102816082649227)) (node (lf 1495245658989871172) (lf 1044926379995160614) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 62129856946281) (lf 6789203541226405904404) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927837190347636870) (lf 3408225) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339638464533) (lf 136352864600136) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134471) (lf 122607895412792) (lf 14430134471) (lf 14430134471)) (node (lf 7986667575) (lf 891810587452260388) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 10939990040) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665754) (lf 122606687084582) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 111057050501194) (lf 1843423) (lf 1843423)) (node (lf 141304224719037) (lf 9002893904764476096550) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319055) (lf 16912449552) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 945837291984273428) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 7305676339897124077576) (lf 15503777959) (lf 15503777959)) (node (lf 3326217) (lf 846777891189915704) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 9297978767246163886132) (lf 1433647) (lf 1433647)) (node (lf 13893197967) (lf 945860936517435434) (lf 13893197967) (lf 13893197967)) (node (lf 7986896979) (lf 7453331363877431509012) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013723795) (lf 3342697) (lf 12013723795) (lf 12013723795)) (node (lf 134702859493557) (lf 136353804124246) (lf 134702859493557) (lf 134702859493557)) (node (lf 1843401) (lf 122608163717180) (lf 1843401) (lf 1843401)) (node (lf 13872528070710259515448) (lf 891816085010481188) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805780617) (lf 13423108168) (lf 10805780617) (lf 10805780617)) (node (lf 9224227823600260169882) (lf 860288693024784392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 1098993770618060882) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 8560118005998136262698) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 100065759117336) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 91265840758820) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145189) (lf 7231970428395444469768) (lf 16175145189) (lf 16175145189)) (node (lf 3522841) (lf 8560199078488010473528) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 909830486070214716) (lf 1106053)) (node (lf 10846928735012479320070) (lf 9150593950447406153752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646729) (lf 115455096930340) (lf 1646729) (lf 1646729)) (node (lf 1126030764498567338) (lf 1044909887589253128) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1400971) (lf 3457359) (lf 1400971) (lf 1400971)) (node (lf 92487031301390908245950482) (lf 112162400469046) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618214931) (lf 1004418177570586674) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 9002956945263654748180) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12147925139) (lf 3408249) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 9298140907827865796680) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 1044942872669577284) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 1098989367538040868) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237069845) (lf 16107462768) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150149788) (lf 1098983321566609416) (lf 138551150149788) (lf 138551150149788)) (node (lf 7852597349) (lf 134155384815724) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 93465736871978) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3195187) (lf 1044942872669552708) (lf 2483101701)) (node (lf 12416508041) (lf 136349911810076) (lf 12416508041) (lf 12416508041)) (node (lf 120410282221707) (lf 1004396186532397094) (lf 120410282221707) (lf 120410282221707)) (node (lf 110620845065368920025317422) (lf 6936723450620822208532) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140973579) (lf 3440987) (lf 1140973579) (lf 1140973579)) (node (lf 31339638579237) (lf 131953878499386) (lf 31339638579237) (lf 31339638579237)) (node (lf 2007237) (lf 909828286174543928) (lf 2007237) (lf 2007237)) (node (lf 16712114357) (lf 846770192460890148) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (node (lf 101717107974297) (lf 9298167937122211463254) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725987057693) (lf 1044943978019749958) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558109) (lf 7231925408891845099558) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 270363) (lf 12080021520) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 860290892853379092) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 891787497707962376) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 882803390747803698) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3473723) (lf 9003056054142271029322) (lf 4764852231)) (node (lf 1053944579064422562) (lf 100067235512366) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13758980293) (lf 122606687453222) (lf 13758980293) (lf 13758980293)) (node (lf 1657395039200723052) (lf 8560090972305744085012) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784712) (lf 3514795) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299813) (lf 119860458373196) (lf 64325524299813) (lf 64325524299813)) (node (lf 16577650839) (lf 882810542942093372) (lf 16577650839) (lf 16577650839)) (node (lf 16577880279) (lf 97863783039012) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345598984) (lf 13087506460) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393267) (lf 127556167467103) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 111063493083210) (lf 1843297) (lf 1843297)) (node (lf 140754468946108) (lf 945847188461338662) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1269903) (lf 1135043453861691408) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 122605479362580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 6936777487219280986120) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457297) (lf 7305793459875714990136) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 113261777895476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893214409) (lf 1044940128319766570) (lf 13893214409) (lf 13893214409)) (node (lf 7718199347) (lf 846758101054357524) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 3211631) (lf 14161436819) (lf 14161436819)) (node (lf 1098981675520925874) (lf 136354072559706) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1646745) (lf 103361341546556) (lf 1646745) (lf 1646745)) (node (lf 16712130805) (lf 1044938474622779428) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269787) (lf 13691543628) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 882780300131205128) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 127550328922204) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 7305757423382114566186) (lf 2105535) (lf 2105535))) (node (node (lf 10805813401) (lf 113259898847256) (lf 10805813401) (lf 10805813401)) (node (lf 1477237857281687560) (lf 105015306240036) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16712081641) (lf 846751502910849032) (lf 16712081641) (lf 16712081641)) (node (lf 3440925) (lf 101162318266424) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 945859283089244220) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 95667980976156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 14966030372) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194661) (lf 765693303332306964) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 3195219) (lf 11476885643) (lf 11476885643)) (node (lf 133602945179827) (lf 131953610063926) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470512451469747699730) (lf 1044957721042681906) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936101522781798452) (lf 9003056024455457079316) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 99516071190661) (lf 3506553) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 9298239987019668127816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 122608700719172) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599003) (lf 127550328897572) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164982626875818004) (lf 16644595832) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516143) (lf 81370236092436) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 6936642379230459625480) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 6936804531906789441586) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 1098986069003436100) (lf 4630814725)) (node (lf 1908921) (lf 8265042150715703230492) (lf 1908921) (lf 1908921)) (node (lf 8634004080183119200394) (lf 882796792805621798) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194287) (lf 6567806583544469602324) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723147) (lf 3178845) (lf 5301723147) (lf 5301723147)) (node (lf 33538661834773) (lf 9298140900131284402234) (lf 33538661834773) (lf 33538661834773)) (node (lf 134154513055892) (lf 1004418177973239864) (lf 134154513055892) (lf 134154513055892)) (node (lf 16443547829) (lf 945849385739436068) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159251) (lf 286736) (lf 12282159251) (lf 12282159251)) (node (lf 12416622745) (lf 9298239996915272777818) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 108858899685446) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329235005) (lf 7231970444888118886438) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221207) (lf 13422362640) (lf 221207) (lf 221207)) (node (lf 11953940559313576148996) (lf 1004410478975811604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 74774038741000) (lf 16040927463) (lf 16040927463)) (node (lf 3416479) (lf 8560199075189475590194) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 127550597431388) (lf 11208302727)) (node (lf 4093992997) (lf 117659421818926) (lf 4093992997) (lf 4093992997)) (node (lf 1695823) (lf 1004403883382341674) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 7231952420594004721684) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422724115) (lf 3228003) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 138552156323916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1843415) (lf 1004411581171810364) (lf 1843415) (lf 1843415)) (node (lf 16577650871) (lf 891813885987192868) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 12080021539) (lf 10268893333) (lf 10268893333)) (node (lf 102816351084699) (lf 105012487553032) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 115461539463250) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 6789203553321033809962) (lf 1056887) (lf 1056887))) (node (node (lf 1564823) (lf 9150287705672744402968) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 81371108728852) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040712) (lf 9002812823478508863496) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195157) (lf 8560172056890246201400) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10268778631) (lf 3195211) (lf 10268778631) (lf 10268778631)) (node (lf 11745419407) (lf 131953475846196) (lf 11745419407) (lf 11745419407)) (node (lf 16174932169) (lf 1098983323848310826) (lf 16174932169) (lf 16174932169)) (node (lf 16443662515) (lf 882786896999645204) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (node (lf 16711950489) (lf 1099000917242314812) (lf 16711950489) (lf 16711950489)) (node (lf 17249018101) (lf 909834881834975268) (lf 17249018101) (lf 17249018101))) (node (node (lf 85232590957988797898440714) (lf 13825761358) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094074909) (lf 909832137216704520) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 14966161500) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 7305793452179133595690) (lf 2056383) (lf 2056383))) (node (node (lf 303139) (lf 131951596797976) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 105015977410596) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 882780299929878536) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 7305793462074738245692) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 882808888305942588) (lf 155653)) (node (lf 1400995) (lf 8855337958876459368472) (lf 1400995) (lf 1400995)) (node (lf 13490512009) (lf 108864469516324) (lf 13490512009) (lf 13490512009)) (node (lf 8255266859) (lf 891787500258377736) (lf 8255266859) (lf 8255266859))) (node (node (lf 2885804043) (lf 3375437) (lf 2885804043) (lf 2885804043)) (node (lf 1974447) (lf 8043681235024925491252) (lf 1974447) (lf 1974447)) (node (lf 16175079625) (lf 1004406082942500914) (lf 16175079625) (lf 16175079625)) (node (lf 16309182643) (lf 891794097328144404) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836929063844724740) (lf 3178869) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407757334) (lf 8855355999663247949896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278171) (lf 1004413780731969604) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249018041) (lf 108857825738788) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550627475) (lf 14631067738) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021045) (lf 122604674056200) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990887) (lf 127550597431391) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 8560181056392919564330) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3522861) (lf 1044938474891575356) (lf 1204363)) (node (lf 15503646887) (lf 9297996768450533867548) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 12818677796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623630630988) (lf 891794094777729044) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10470113412) (lf 3359063) (lf 10470113412) (lf 10470113412)) (node (lf 6863008549520194945170) (lf 8855401025763917086774) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 1004406083345154104) (lf 14698569875) (lf 14698569875)) (node (lf 16980549875) (lf 882796790993436708) (lf 16980549875) (lf 16980549875))) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 9150566957436944203852) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 909835982755938374) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 134148204101668) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 1008919577168183374) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 1004396185324437524) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 9002677715489687502856) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 7231970451485188653106) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3473719) (lf 1044943972449714246) (lf 1613957)) (node (lf 3959808043) (lf 9298140883638609985564) (lf 3959808043) (lf 3959808043)) (node (lf 59928551710789) (lf 1004418176765280294) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040714415) (lf 8560054943508725055508) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3342685) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286629) (lf 119860189937736) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248672278) (lf 1044957721445335096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 828760191729549348) (lf 8121147479) (lf 8121147479))) (node (node (lf 7896026202252887867526) (lf 113260637044752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064487979) (lf 122605479125012) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 945866985240674378) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 9002857875967457067046) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 15033171984) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 909808494965243924) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 6789167505832317108232) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 9003056040948131495986) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 13355901063) (lf 13355901063)) (node (lf 164933992267812) (lf 7600959373956556062766) (lf 164933992267812) (lf 164933992267812)) (node (lf 12322920488879339913230) (lf 1004410480452206634) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 9002839851673342902292) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 3211625) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460787) (lf 138552290541646) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711950551) (lf 103360267542588) (lf 16711950551) (lf 16711950551)) (node (lf 66528306077753) (lf 101162317971492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805780629) (lf 12483584058) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 860280996443275272) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 1044957723190165586) (lf 843877) (lf 843877)) (node (lf 974959) (lf 7231952432688632627242) (lf 974959) (lf 974959))) (node (node (lf 1318945) (lf 8043591147639215128600) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 1099000914557960212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 8560117987306438590472) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408153) (lf 891813888537444408) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 7748542341442337062972) (lf 155655)) (node (lf 1368103) (lf 8265123213309972791320) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 111057050353700) (lf 15638012101) (lf 15638012101)) (node (lf 16846250187) (lf 945830695786921992) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3359055) (lf 5033517067) (lf 5033517067)) (node (lf 63225610018867) (lf 9298239976024551850036) (lf 63225610018867) (lf 63225610018867)) (node (lf 131956429406408) (lf 891817741525762098) (lf 131956429406408) (lf 131956429406408)) (node (lf 66528306159669) (lf 909808495837659156) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 99516071190675) (lf 3342709) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669491) (lf 8855401035659521736776) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 107758515617860) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 111056849027108) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 15033172035) (lf 14698373275) (lf 14698373275)) (node (lf 138551150198964) (lf 105012488142856) (lf 138551150198964) (lf 138551150198964)) (node (lf 8929278100447367282850) (lf 1099005867393450088) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 8560235099588448108586) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 891820485607211076) (lf 7158066364012550996100)) (node (lf 1515687) (lf 119857237147676) (lf 1515687) (lf 1515687)) (node (lf 120410416455883) (lf 134148203995172) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211023) (lf 81371108507668) (lf 7584211023) (lf 7584211023))) (node (node (lf 112160656146564) (lf 3539287) (lf 112160656146564) (lf 112160656146564)) (node (lf 8929061901273685835922) (lf 113262180548666) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728661) (lf 891817741928415288) (lf 1728661) (lf 1728661)) (node (lf 16980582645) (lf 1098969576328445988) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691192343) (lf 3359103) (lf 3691192343) (lf 3691192343)) (node (lf 1405154423445291032) (lf 8265105228598277226574) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 68725718605853) (lf 1004418178912763974) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 8560054953404329705510) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12684894365) (lf 10469212176) (lf 12684894365) (lf 12684894365)) (node (lf 1630403) (lf 860288693830090772) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 828737101985251336) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 9002857882564526833714) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 1044946171204436042) (lf 2617319431)) (node (lf 129205167055019) (lf 9298275991627431346204) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495254455082893380) (lf 1044957720237375526) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 70926084186217) (lf 6936777493816350752788) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971784712) (lf 3440993) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325255864357) (lf 138551887888456) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134423) (lf 1098983324787834936) (lf 14430134423) (lf 14430134423)) (node (lf 16712130803) (lf 909824986230177828) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 10201096216) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 122608834625599) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 122609103241290) (lf 1827035) (lf 1827035)) (node (lf 140754468946164) (lf 891803991859052582) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1564833) (lf 1080973869248479248) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 1004418175557320724) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 8560054936911655288840) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 8560136028093227171896) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3227975) (lf 13745036271623) (lf 13745036271623)) (node (lf 25841409253391) (lf 102266661453876) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040714439) (lf 945849386612178986) (lf 16040714439) (lf 16040714439)) (node (lf 7986896947) (lf 7748479269057321205780) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 3178861) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 138552827412566) (lf 134702591025301) (lf 134702591025301)) (node (lf 2040033) (lf 1044940129527726140) (lf 2040033) (lf 2040033)) (node (lf 13872496543863466164280) (lf 909830483788398628) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416458905) (lf 13422362691) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 828737104602660872) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1098993765584724050) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 828755797172748330) (lf 2105591) (lf 2105591))) (node (node (lf 2214797329) (lf 102264782405656) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 122606686879780) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 7305757404690416893960) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244315) (lf 909828287046959160) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 9002920938456868274236) (lf 1138821)) (node (lf 10847144912193109418018) (lf 9298167903037351002136) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15638012041) (lf 122609640030244) (lf 15638012041) (lf 15638012041)) (node (lf 62129722712141) (lf 9003056017858387312648) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1663115) (lf 3490127) (lf 1663115) (lf 1663115)) (node (lf 92487031319405306755432466) (lf 113261912113206) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63228026183699) (lf 105015306584114) (lf 63228026183699) (lf 63228026183699)) (node (lf 112434676557187077582389300) (lf 81371108966420) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 86321931657349) (lf 3424633) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418983) (lf 8855446071655795523656) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 1044957722250641476) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 115454895603748) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129505521685) (lf 16107044931) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564735) (lf 1098953083654496264) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 666607514057605128) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 1098971775352143914) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3227955) (lf 107759388033092) (lf 4630585349)) (node (lf 15637880999) (lf 138548935098396) (lf 15637880999) (lf 15637880999)) (node (lf 129207314800843) (lf 1004400584578973734) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 7231871355800711905300) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973575) (lf 3473755) (lf 1140973575) (lf 1140973575)) (node (lf 31339638579221) (lf 136351925076026) (lf 31339638579221) (lf 31339638579221)) (node (lf 1613973) (lf 1004413779926663224) (lf 1613973) (lf 1613973)) (node (lf 16980549861) (lf 882798990016725028) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893319) (lf 3506559) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297269) (lf 9150666042126304673878) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718491165) (lf 1044943972181205062) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889492573) (lf 801732000385220646) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 270359) (lf 1135006070465789968) (lf 270359) (lf 270359)) (node (lf 11953940561512800755778) (lf 1004406080929234964) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274535) (lf 909801896485879816) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 9002893911361545863218) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 115455969427538) (lf 4765048839)) (node (lf 1053937981793255562) (lf 109962840309806) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1679563) (lf 1099000915765919782) (lf 1679563) (lf 1679563)) (node (lf 1657395039200723048) (lf 801722104780570644) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 149535729000456) (lf 3539297) (lf 149535729000456) (lf 149535729000456)) (node (lf 64325524299797) (lf 123158993305676) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211661586583) (lf 882808887433527356) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 1098976173398310948) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345582600) (lf 1008895937198424092) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399583387) (lf 860268901815189512) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337444088922204) (lf 111057922941002) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139105000128700) (lf 91266713616422) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1564827) (lf 85772107743256) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 1044940126843371540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 7231925392399170682888) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490065) (lf 7453367412465659838520) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205138888510980100) (lf 3375433) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 117659824472116) (lf 11745452199) (lf 11745452199)) (node (lf 15101190349) (lf 1044957720505810986) (lf 15101190349) (lf 15101190349)) (node (lf 16577896691) (lf 9002857866071852417044) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 138553095848026) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2039961) (lf 122608163848252) (lf 2039961) (lf 2039961)) (node (lf 136905775554745) (lf 103361341259812) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959660571) (lf 13690830915) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 1004410478170505224) (lf 4094124061) (lf 4094124061)) (node (lf 942115) (lf 127558314950748) (lf 942115) (lf 942115)) (node (lf 2056439) (lf 846770194608521258) (lf 2056439) (lf 2056439))) (node (node (lf 15100813469) (lf 117657945423896) (lf 15100813469) (lf 15100813469)) (node (lf 13490512069) (lf 122607492284452) (lf 13490512069) (lf 13490512069)) (node (lf 16175145161) (lf 8560136001704948105224) (lf 16175145161) (lf 16175145161)) (node (lf 3473693) (lf 1098979471933538360) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 9002956967253887303740) (lf 1138823)) (node (lf 12282355879) (lf 7379481341585722294300) (lf 12282355879) (lf 12282355879)) (node (lf 50032947060747) (lf 127556167467044) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930637) (lf 801722100888141844) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 3227987) (lf 13624369291) (lf 13624369291)) (node (lf 133603213615283) (lf 136351656640566) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470512453668770955282) (lf 105015306715186) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250566708) (lf 1098959680724369428) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147957909) (lf 3539321) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651925142) (lf 9298276015816687157320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 1098986074036666436) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980598971) (lf 7248511012) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280084) (lf 16912769148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 122605478903828) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 7231790284410349322248) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 7231952437086679138354) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1122437) (lf 3424565) (lf 909835982554611782) (lf 1122437)) (node (lf 1908873) (lf 9298059818845317169180) (lf 1908873) (lf 1908873)) (node (lf 8634058123378647646346) (lf 1004410480183771174) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 6789167512429386874900) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723143) (lf 3195229) (lf 5301723143) (lf 5301723143)) (node (lf 64325524299827) (lf 9298167921729048674362) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 105015709237304) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 93464662720548) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429642899) (lf 1335312) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 9298276025712291807322) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788972978204) (lf 122608834936902) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68726792364093) (lf 7305757421183091310630) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221199) (lf 13690830864) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 891817739512496148) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 1098953083654012936) (lf 16577798375) (lf 16577798375)) (node (lf 3449251) (lf 9002920932959310135346) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 134148204101724) (lf 13355786375)) (node (lf 7315218469) (lf 119858445107246) (lf 7315218469) (lf 7315218469)) (node (lf 61028197556295) (lf 860290894329774122) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974511) (lf 7305739396888977145876) (lf 1974511) (lf 1974511))) (node (node (lf 5570207763) (lf 3260771) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447603) (lf 117661569302606) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761481) (lf 1004413780195098684) (lf 1761481) (lf 1761481)) (node (lf 9150697582724241866934) (lf 909828284765110308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893321) (lf 12080930868) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109995) (lf 74773166325768) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585337444088922144) (lf 115455097012306) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056879) (lf 6936777505910978658346) (lf 1056879) (lf 1056879))) (node (node (lf 1826967) (lf 9297861658262689251352) (lf 1826967) (lf 1826967)) (node (lf 118211393151111) (lf 105013293449236) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196222757368004680) (lf 6936804508817045258248) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277077) (lf 882806689282687032) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10268778629) (lf 3244363) (lf 10268778629) (lf 10268778629)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (node (lf 16175079631) (lf 1098971775352168490) (lf 16175079631) (lf 16175079631)) (node (lf 16577880275) (lf 8560172037099036901396) (lf 16577880275) (lf 16577880275))) (node (node (lf 29138736029701) (lf 3457393) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339772796967) (lf 136355548954736) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711753881) (lf 891820491177246788) (lf 16711753881) (lf 16711753881)) (node (lf 141303956283577) (lf 107758314094628) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361555) (lf 13825065027) (lf 10537361555) (lf 10537361555)) (node (lf 8389107765) (lf 945860934235734024) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 134153237332060) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 7453367404769078444074) (lf 2023663) (lf 2023663))) (node (node (lf 319523) (lf 136349643374616) (lf 319523) (lf 319523)) (node (lf 1646791) (lf 122608163455012) (lf 1646791) (lf 1646791)) (node (lf 7449976939) (lf 8560172030501967134728) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 7453367414664683094076) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 9002893916859104002108) (lf 286725)) (node (lf 1466531) (lf 8043699234030272217112) (lf 1466531) (lf 1466531)) (node (lf 1646789) (lf 108858027065380) (lf 1646789) (lf 1646789)) (node (lf 7181262891) (lf 9002902895471056437256) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033287691) (lf 3391821) (lf 5033287691) (lf 5033287691)) (node (lf 1966254) (lf 8265042163909842763828) (lf 1966254) (lf 1966254)) (node (lf 123159128408264) (lf 882810542271004722) (lf 123159128408264) (lf 123159128408264)) (node (lf 9224480056519836713138) (lf 9002902902068126203924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836931262867980292) (lf 3195253) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730988573316399126) (lf 9298077857433082495048) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 67626206978123) (lf 945863686705791044) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712016057) (lf 1044943972181000228) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698111123) (lf 14631329882) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021021) (lf 1044940126038065160) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 127558314983528) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 8560199070791429079082) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3359023) (lf 9003056046445689634876) (lf 1335435)) (node (lf 15503515783) (lf 109961632350236) (lf 15503515783) (lf 15503515783)) (node (lf 99740291179273090748661770) (lf 7248535588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 909808493555646484) (lf 1957999) (lf 1957999))) (node (node (lf 112160656146564) (lf 3424599) (lf 112160656146564) (lf 112160656146564)) (node (lf 8929061901273753084066) (lf 9150666024534118629430) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8929206034056095482002) (lf 882810542673657912) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576181) (lf 891803990382395428) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 9298140910026889052236) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 1004413780866187334) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 6936741474914936373286) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861595) (lf 10200743952) (lf 12684861595) (lf 12684861595)) (node (lf 614467) (lf 860285395295158292) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 747672307484622856) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 846774592655032370) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3506487) (lf 9003056051943247773766) (lf 1105927)) (node (lf 3154468875) (lf 9150593952646429409308) (lf 3154468875) (lf 3154468875)) (node (lf 59929625469003) (lf 91265841201190) (lf 59929625469003) (lf 59929625469003)) (node (lf 8855513644349823500462) (lf 765693307761541140) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3318163) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286613) (lf 123158724870216) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248573974) (lf 105015709368376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 846774590507466788) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 123156241842192) (lf 1253401) (lf 1253401)) (node (lf 94902964506261946789871642) (lf 14965792804) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 945866978798223434) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 882796792604295206) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319067) (lf 16107044880) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 1004413777510744084) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 6936741458422261956616) (lf 16577781959) (lf 16577781959)) (node (lf 3260681) (lf 1098976173398786098) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 164933992415274) (lf 6863008549512073887796) (lf 164933992415274) (lf 164933992415274)) (node (lf 13893198023) (lf 891817740988891178) (lf 13893198023) (lf 13893198023)) (node (lf 7852679251) (lf 7231970434992514236436) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 3260777) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 123159664394326) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101255833) (lf 105015977672764) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515496) (lf 1098979471933243428) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268876937) (lf 13087752250) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150620029082) (lf 860285394489851912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 115461539594322) (lf 876645) (lf 876645)) (node (lf 909407) (lf 7305739408983605051434) (lf 909407) (lf 909407))) (node (node (lf 2214830105) (lf 8264952076524132401176) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 91263693275172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 828737105475076104) (lf 16712016103) (lf 16712016103)) (node (lf 3424537) (lf 9002902921859335503928) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 909830484996472892) (lf 155659)) (node (lf 30239724199943) (lf 9150566928849641881624) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490495625) (lf 122609103093796) (lf 13490495625) (lf 13490495625)) (node (lf 16846250155) (lf 1044909887320719368) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171595) (lf 3408207) (lf 1171595) (lf 1171595)) (node (lf 32439284424723) (lf 102266795671606) (lf 32439284424723) (lf 32439284424723)) (node (lf 131956429390024) (lf 1004411580500721714) (lf 131956429390024) (lf 131956429390024)) (node (lf 68727597867109) (lf 9002920916466635718676) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268876947) (lf 3252619) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 8265123239698251857992) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 122608700588100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 1044946171204288548) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 15033983072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135011022429913244) (lf 74774039224328) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876069) (lf 134153237332076) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 945849387484594218) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3522863) (lf 9002902928456405270596) (lf 1089541)) (node (lf 1368201) (lf 123155772080156) (lf 1368201) (lf 1368201)) (node (lf 113813212455051) (lf 134155384815652) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584210991) (lf 1098959680723779604) (lf 7584210991) (lf 7584210991))) (node (node (lf 13691486340) (lf 3359067) (lf 13691486340) (lf 13691486340)) (node (lf 1482805) (lf 117660227125306) (lf 1482805) (lf 1482805)) (node (lf 14161584277) (lf 891813887665029176) (lf 14161584277) (lf 14161584277)) (node (lf 16712114405) (lf 801734195516096548) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 11511308765289750364184) (lf 8265123242996786741326) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725987057741) (lf 108858027245638) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727732084829) (lf 765703203366191142) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12684861589) (lf 1080949679992307728) (lf 12684861589) (lf 12684861589)) (node (lf 1663171) (lf 828743701672427540) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 846751500763168776) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 7305793456577180106802) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 111057922916426) (lf 4764803079)) (node (lf 129204361715851) (lf 6862999539014284247086) (lf 129204361715851) (lf 129204361715851)) (node (lf 1495254456089550922) (lf 105014501408806) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 13577380161132323242088) (lf 7231925398996240449556) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 149534722342920) (lf 3473761) (lf 149534722342920) (lf 149534722342920)) (node (lf 64325255864341) (lf 113263388508236) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650887) (lf 1098979471933562936) (lf 16577650887) (lf 16577650887)) (node (lf 16712130791) (lf 97862709297188) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330320810210796666888) (lf 13087473688) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399648939) (lf 14966030399) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 1044946177043005514) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975676) (lf 891803992932794406) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1826977) (lf 1008926169741606928) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 105013293318164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 765686710691774472) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 846777892263657528) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13745036271621) (lf 3260743) (lf 13745036271621) (lf 13745036271621)) (node (lf 61026049777679) (lf 109963242962996) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893165199) (lf 105014769713194) (lf 13893165199) (lf 13893165199)) (node (lf 8255332435) (lf 846758099980615700) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013756563) (lf 3244397) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460757) (lf 123159932829786) (lf 134702859460757) (lf 134702859460757)) (node (lf 1843353) (lf 1044957721713770556) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259417144) (lf 945859281344233508) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416393353) (lf 13423370312) (lf 12416393353) (lf 12416393353)) (node (lf 4094124085) (lf 1004403881100640264) (lf 4094124085) (lf 4094124085)) (node (lf 843843) (lf 1099000918718709842) (lf 843843) (lf 843843)) (node (lf 2105583) (lf 9002839863767970807850) (lf 2105583) (lf 2105583))) (node (node (lf 6509830169) (lf 109961363914776) (lf 6509830169) (lf 6509830169)) (node (lf 57729259986953) (lf 105014769303588) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016101) (lf 7453331357280361742344) (lf 16712016101) (lf 16712016101)) (node (lf 3375389) (lf 945857084065988664) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 945859282015502396) (lf 1204357)) (node (lf 10847144907794593103878) (lf 9150666008041444212760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 12818546724) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 1098953083654602760) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476787339) (lf 3539279) (lf 11476787339) (lf 11476787339)) (node (lf 102816619602099) (lf 119858981978166) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470512453668972421186) (lf 122607492628530) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681396) (lf 1098959680724238356) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 9150593976835685220424) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407790235) (lf 107764958199876) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 1044950569250865188) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 16107724912) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 1099000913752653832) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 6567707497755597504520) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 1044928579286925354) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483200005) (lf 3309875) (lf 1044942872938086468) (lf 2483200005)) (node (lf 15637733513) (lf 7600959364060951412764) (lf 15637733513) (lf 15637733513)) (node (lf 8634058124478226456770) (lf 1004403883113906214) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194343) (lf 747678909252026388) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3490139) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864371) (lf 138550948364346) (lf 64325255864371) (lf 64325255864371)) (node (lf 2007189) (lf 945860937456959544) (lf 2007189) (lf 2007189)) (node (lf 139104664461493) (lf 891806189405683748) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282175639) (lf 3539327) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 9298239994716249522262) (lf 12416639129) (lf 12416639129)) (node (lf 12839492374438441861196) (lf 1044957722384859206) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727329366109) (lf 9002812839971183280166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 12214255632) (lf 270351) (lf 270351)) (node (lf 11953832472922519257092) (lf 882810540257738772) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449927719) (lf 74772964999176) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 8560181060790966075442) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 1044950569519480914) (lf 9597689991)) (node (lf 1053944578863022218) (lf 112161863598126) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13758980293) (lf 860285396771553322) (lf 13758980293) (lf 13758980293)) (node (lf 1657395039200706664) (lf 9002812830075578630164) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1204243) (lf 3162467) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 131955086458956) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 1004410481660166204) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 846777889042399268) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122774184073) (lf 11678277678) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393259) (lf 666607518017028104) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585320401457348640) (lf 122609103372362) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 140754468896956) (lf 1044926380263669798) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1826971) (lf 8043483061248158040088) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 1044916484390510612) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 7305712368694143107080) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522833) (lf 7748515317645549535288) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740205143286557491204) (lf 3457353) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452175) (lf 119858847760436) (lf 11745452175) (lf 11745452175)) (node (lf 16174932173) (lf 105014769844266) (lf 16174932173) (lf 16174932173)) (node (lf 16846332147) (lf 7305793440084505690132) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574676) (lf 131956428636256) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711950537) (lf 1098983325056270396) (lf 16711950537) (lf 16711950537)) (node (lf 16712130793) (lf 1098981670956531748) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107144219) (lf 13691805772) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 891817738707189768) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 12818677852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 8560136020396645777450) (lf 2056431) (lf 2056431))) (node (node (lf 15100813465) (lf 119856968712216) (lf 15100813465) (lf 15100813465)) (node (lf 13490512069) (lf 105015708942372) (lf 13490512069) (lf 13490512069)) (node (lf 16712016073) (lf 846751503984590856) (lf 16712016073) (lf 16712016073)) (node (lf 3490077) (lf 1044936275868319800) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1044938474623041596) (lf 1204359)) (node (lf 11745419399) (lf 98966515908636) (lf 11745419399) (lf 11745419399)) (node (lf 58829979639883) (lf 127550328922148) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389533805) (lf 828743699055018004) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624500363) (lf 3277139) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 138550679928886) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698602707) (lf 1098983324385181746) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 765703198936973348) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312389) (lf 3187075) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 8043708269816829296716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331803290) (lf 1098986069003329604) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846315739) (lf 134148203970596) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164998020239958042) (lf 16913031292) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564855) (lf 747678908379611156) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 7305577260705321746440) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 8560118010396182773810) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 945864780647383110) (lf 10000343173)) (node (lf 15637880969) (lf 9298086840443081441308) (lf 15637880969) (lf 15637880969)) (node (lf 8634058124478159274122) (lf 1004411579695415334) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 6936741465019331723284) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3244381) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 112163608428616) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003847) (lf 122607895281720) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 1044928579017981988) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 548880) (lf 12282159239) (lf 12282159239)) (node (lf 16711622809) (lf 9298240000213807661152) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441746460) (lf 1098987173548294214) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 114852675792889672658419804) (lf 7453331373773036159014) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 13825064976) (lf 188431) (lf 188431)) (node (lf 13758963909) (lf 891794096455729172) (lf 13758963909) (lf 13758963909)) (node (lf 15638257863) (lf 6272640657369000624136) (lf 15638257863) (lf 15638257863)) (node (lf 3482023) (lf 945853785531105330) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 1099005860212736104) (lf 11208351879)) (node (lf 7315365931) (lf 123156980039726) (lf 7315365931) (lf 7315365931)) (node (lf 43435743043599) (lf 1004406082405629994) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952553) (lf 828743701471100948) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570224147) (lf 3309923) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740181) (lf 123159127523406) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040023) (lf 945860937725395004) (lf 2040023) (lf 2040023)) (node (lf 2039929) (lf 945857082320945188) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 13087703092) (lf 12416393367) (lf 12416393367)) (node (lf 138001260109979) (lf 122604673597448) (lf 138001260109979) (lf 138001260109979)) (node (lf 2105569) (lf 122609640112210) (lf 2105569) (lf 2105569)) (node (lf 1056863) (lf 8560090984400371990570) (lf 1056863) (lf 1056863))) (node (node (lf 1564815) (lf 95667712540696) (lf 1564815) (lf 1564815)) (node (lf 8486466157489772093634) (lf 81371108990996) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860044872) (lf 7231952413996934955016) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3293461) (lf 9002893914660080746552) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13490135177) (lf 3260747) (lf 13490135177) (lf 13490135177)) (node (lf 16040452239) (lf 138550545711156) (lf 16040452239) (lf 16040452239)) (node (lf 15101173961) (lf 860288695843356722) (lf 15101173961) (lf 15101173961)) (node (lf 16577880243) (lf 882786898073387028) (lf 16577880243) (lf 16577880243))) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772698647) (lf 138554572243056) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867253129368) (lf 891820484734795844) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114409) (lf 1044942872669356068) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361547) (lf 13826023502) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 945830694914506760) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 134148203995228) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 882798991627550762) (lf 2023647) (lf 2023647))) (node (node (lf 352291) (lf 138548666662936) (lf 352291) (lf 352291)) (node (lf 15638012103) (lf 107764957872164) (lf 15638012103) (lf 15638012103)) (node (lf 7315742795) (lf 882780301003620360) (lf 7315742795) (lf 7315742795)) (node (lf 3473695) (lf 7748515319844572790844) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p34545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78a000c06f000201c40198459006200bc05780a9012202546148e2d1e2212e40d784af02323c9477a857f1e3a3c6428d873b0a062842038c03500663c02004c889102100060e080b700e201bc05c80b1000200243aa88d908b216440198031005e02a404980950f7e389c8478e190eae38942d9881d10d221ac3d387ab11c621ec2ed86210f751d5e0498e1b003a11641d583f50b960f943ab825f1c411d5e04a8e2701222e745cc81ad1c52078c223813914011d5600084b500111c4e2a8864508e10c0612f8ebc85df3ae412f8eec801300d40198031005e00240018c0317fe388c849844108aa0c0477e85ff084e21e443d88810f4e1eac3da88e3120a204c435881f11ca20747528ef904060eb403385cb20da0bbc0d181a90142205a000c033006200bc000871305b638aa389c001006600bc22c80af015206bc04982db0d2b3bcc12f8ebe8aff1d543b58756800f01940164001806a00cc77f8a370afe424c2208033006a115418087bb10f61eac40988790f4e241477e8eff0cc200c4711800700020834846821704263be42b2856d0b5a0bec1ff85f904761b7c76c82fd1d9241ac7818a1d0e6e1a5412182c90e2606bc774506b840e0b9c835457f806600d477f857f146f08c4752457f806a00cc77f85810afe15ec849844108aa0c043dd887b0f56204c0188e2317fe300c01780070002083484682131df20bec1ff8a1d0486024c12b8713030206a40f1907901c6019483e8144943b00d401980311c462ffc75a825f1dd206bc50e8a370c8a0a0a849c035006600c4711802f015e02a40d7809321233ba412f8eb48f77002400187baa11f164400480030b6a239440888130f4e1eac471887b0bb618842134817a0fa078a3dcc7b9102d42360048007000216e410b83d121132054438c8c710e1421e49788f6a10b247c43c4f7d8f4e21a2472c007000216d410b4889923e238a40cc8ff111107060e084591ef91efe30085ff1d71181648f8818838300d40198f01006600d40e08191016e01c405c8031005e00240018f7d088211541808efd0bfe109c43c88810f4e1ed44718905103e0bbe3df8f0311ca00d401980311c4600bc00380031dd21814177824906860e2a3dfc5910e6e0294302802504be1efc372908921093df60c8802f015d239612f860491b300bc22c80ae913f04e40f1483d8c0217fc7be48338f62227a40ec0090002206e2d983d08f831eac47247bf8bba15b434941c183821efa16dc5a705b51efe0c88035006600bc05784591d4a08c477f47bd8f5621aa0e0c191006a00cc01781c10c091eee2ff84268e2700d4019802f0c0b02bc052809308b23ad22b3c87d121e2272288c813124220ca204c92110250b6e1d5840908b20f0a0e0c0b700e2070c0e081bd036e00d4018800700020b6c3de85b5042e204440987a70f5622ec471881b1136236438985670ae6180430186050c0e176c2ee87910ca623dc47c88fd0f821eec3df88af125a1fc444388cf0ed206640cd844d0d8a0e0441e855d0a2214da389c0b7038206f40db803300620024003800304920dd40cc87ef0fea1f043df884d10460d2c13487130b2215da3dec191016e02e401a8033005e0024003800300021ef410b88130f5621ec05780a5088202541808607084d1ef60c880b7017200d4019802f0012001c001856b103a0dd4124881f0f6a22043de481d8b6e15ac2b282db032206f40db8033006206643f787f10fea1f043dd87bf109a23e4411881d04d1420e3da8880903b02dc05c81c1037a00d4019802f0012001c00180af014a110404a8301084e21e444087a70f6a23b440f824906961d6438786550c490b6e16d80b7000e000440e821710261eac84383452105422e3c886eaa10f20cc40d8007000a000c14a85730491420e40e80090172000405b8007042e204c3d5887b032206f40db8035006600c4017800303321fd43df882304d218043de481d85b602dc0de81b7006600c440e9083068a09a40cc882311fe1fd2841c0b7032202e401a8033006200bc003800104be420c43d87ab1026084c17e80af014a009484384592113388c76c82e91dd1421e22c90859c463b640b48124a10715ac8414835923e204240ec56d0ad6001c0028003052a092441a890f10390b6e0de81b7006600c41bd81990fea1efc41182690c020b6c00080b7000e084c40987ab10f602e40c89083806a00cc017800900061ef60578441084e1ef241ec009000a126a3dec0af014a0254180c4591df50b6e019837b006206f40db81990fea1efc41182690c021fcc3de883d0fe21eec47c87ef0f8224b405b80070006000418082fd051a0a2c16d82490b32206440d87a70f5623b44828813042e16d42db9083210a189432a87910d2542160e181c10e621cb43b45083832200bc22080aea103035483fc8cf0fa723fc3e9507d827a0504016507b827e04ec0165079826a04cc01650778e36060c28e5075816e034a839c623089d41c616f80e7055141be837832b064e27aa837ca9d064a27f2836c3e508e60f9a835c0e70cf60aa2834c17f030610f2833c5930dca1a4a832c3090681418e832906320ce3bdc1598faca0cb419416482b1058a3b52833c2b7059a3b1a831d06320cb419415e82d31d89419677382b91f45418e76b8f9b05823f42830c05f00c6078a1dbc3a3076d) (ReplayFast.packedGroup 6 0x109a183c399060d0d261cb8348841707ec105429584020a521dcc3a30771126e1d4849a879f0e941e743d1874a0f421eac3a507a9125e1d4849689330ea424c450b8a8a142a287c5450a1d118e2a484628ff7216c3fd485790b6215a424c85b109120be42d882e904b216c41247eb90b61faa3ebc85b0fad071646981c48fef234c3fb488b91a6222a44ac8d31129216646988b68fab234c3ea47e991a61fa2008c8590021203e42c880e8f9721643e5483990b220e23d9c8c70f65230e46388c29143231c45048fd91fe23f2449c8ff112521de47f8876905723fc415482391fe208a453c917114d23d64928922916324944584887924a221a427c925109d2086492882091b724bc46d47b7925e1eda457c92f115d229649788a4911b24bc446484d925e213241fc92f107d23ce47a8908918323d4460484b91ea212a0bdc90f02f522fe48788be90fb243c43e4633924218ca401c91f10051e9648f87a49133247c44c4769926e1da2470c9310ed1237e49a876891bb24cc3b448db925a1da2319c8f30c6515de46e857691af236c2bb480391ae15da400c8e10aed1ffe46f8576838b20040e247fd8ffe07123fdc80303891fb63fe81c48f6f1fec0e2417b8fda05ea008c7b700211ece3d980108f5f1ebc00847ad8f5a00423d4c7a900211e963d28010868f0e5c1a3434b872e0d2a1a6c397069914362a2850c898b151c26244c98a8e1322261c5470985131e2a384c688c3152423044658a921192212c3a7084910a61d3842888470e9c211449d875212722acc5430ab115562a185548aaf150c2ab511f840a447a409c54d102543f61ce90fca26707c42ad4229818a08a2867c3af219d435634290d4a17f0ebc85f49078746241a85dc3972175431e1d790c6a15b0e94856486b875621aa3aac0450ea907061ce81c085070e8414144718aa211c2128c20504a10956102825484a7081412943c387560f0a28cc54d0a3110fe1d7843e88730ebc21c4437875e10da838c20720e10c6e1cf831a863f0e7c18f4321873e0c821b5c39d06d50d961ce836486c70e741b1422b840608aa12bc20504ad0a9610382a48553081c15444a78762129a1f2c3ad07c913662a784d886330e7c18c431d873e0c72156c20705590a9e10382a68557081c1554259840a09621f3c3ad07cd0f8e1d683e287bf0eb41ef43e1875a0f8221dc3af087510f61d7843c8a431534290451d8a9a147228dc54d0a35147e2a6851ea0d30ebc8345119875a446287ac20521e942ce10390b2946f0e7c51b42db808a0b6a898c5a50d7944be0a8912d919a1f9e48b87e6a25700e41dd512981ba4432893c5850d7922ae46988aa9087245c42151258d320eec891c7df1215448606d910ca23f09dc04b8254a23b197c485511b8b921704384511980ce172c1f35117818a030401643bb87460eea3fcc85b0ff115762a1855ca22b18dc31a858ca2270e7c09b8318a223233448ac9171229443e3b687750e9944361d18039020a43ac1dd50ffa1fe28ca885c04310210d9e1ce8366a213071c0e88170a20f073c0ee8170a20b44040f981d10361440e2e485c50f0d0a4e1008292a20307cc0b850ff86ea2ad287ec71d06cd42de3cc90b68f93231c3e450fb875a100c2df83e2a1f302dc1394369873a0da287bc39d0e3a0da287ac611013e095a879c78b0d221d0a878c5950bb943be321863f0b1943b61f8859507752196837886514d20ca453e4865a0de27821dec59b07791f7e46388648cbf231c3ef465b8cbe196c3c350eb90ce1f8642c87e0a1d3160c2c28728a1cf15ec2be872884531dec3bb8229050543963c6870d0c3a14a43a2865321c7248c49288f8a1c318bc30f86528ab7150c3ca855aa1bf181440250dd815e1e5c3c350db875a15442a783e6a1b30a0c04c80c9087520c648f8830a1af435c2d0859d2075435e78085991e05435607984a686070e6418150d38f8a217a868c0350771433e04a8438a19b153c83e802d02fa078a413c92f104d432e2a1855b0336432646587f1924a1fc2843d087111902be38c87170b1902ae0558015015d431e04a843aa18b06f406850c38e361d4a860c1770a1d42fe04a843c91a3234c46850bd808601c401650bb8e2a05e41a550b9873a1c9485bc6350f0d42d62a6839d0e4e1e1a859c68501e60aa2858c2c301b6041a857c597041542b62dc805507a542ae03a90a9900e1f1649087c4a14f21741dd50a58e3a1e1a851c7990e9942867be885c876b0e8c1da509f8e6e1a6a84ec03d0151426e1d183bca133051c0825097888202a284ac0a5034606a40f1509380b2015c009906d211f0d540f1508d90c223be48788eea0db06b40524eb985a61ce434d47b18f62242434d4a378db6050c18e4a1d8122287243cc879123e217250ec01d002a023c0408a0182c2055c0f149078b3e00e41de48e581ba041a46cc1eb038a15643fd892f119122261d4866701ba1272440c10710f7202c3eec8f50fb921ae02283c290d304bc3628153103f1bbc40ec7e911a6246a40bc83f125e2442409c71b0a39204604980a48f7710442fc87b58dee1c0c3c347a7875e1e9a3d5c7ab02c604923d5c07103c6056409247a78c22027c21d47578b261f143e487ab0f6a241c47486990ada17723aac3ab08b2101c1e141c18e4a0d92072c09304ea0952038c0e501c6)) (q (ReplayFast.packedGroup 6 0x3cc34282aca53f01041e1529d8e560e42206c5a7081a21aa54dcafd06522a6a94dc3a1253319841435297905e1da294ac39d07424a3a949c1af071530c633d82a697d330c45f45291873e05a4627c701068130c61ce83a1189e0974618928f81260942946c10510f6231a945c6df06814a261f785b3250f013c1e95285806e4a0e082928190f6082a93fc3eb0b6643c2921c03b248549f6265840313cf16fc1f249e593ce279429289e8a4f7082c93cc69924ef23cc4055275a0fe4722939c62f0ca549c61cb870f11b549be5378373155149b60f889be8cff1a0c33f47458e1e1d12935c6a50d6a43ba934c6c50dcd46f605f91bca4cf47b439f520d83e202e4906855ca4cb02e445488a511262324232875d2391498e01985a1059a42a603b90a904154986026803500ee434c1db400783c648c4003525f825e1e4c92ec1ef02a21f9c466855ca4b70634393851ca1b31e3c86c52598db20c8292bc78f0a4a156292ac1f123bd494e1df84ba860b1b2c0988304a4a30e0412291aca49f14cc0cf524d825e1b14262524b90862142495c5351255492642788e0a48f203c400524585121a2417b52438b460eea495c3791255490683d802d05320c7291fc62d0ca542f60498205217948f60f581770a4e452a91dc329025a1b1c1825239828613624eec52513b948de38690eca46b07bc0a952338d8a1baa918c0f101da078a266c4cd097548be3c9912d83de44b2916c39d0302078a915c18106d148a60c184310a3d474603991d0a44f087414151fb826247ea912c24522e547ce8f983b8a1ef0e1c87b5223830243f28bac433031a45d41b451d783a6447c1b451cd8f1a475a858c8db23991fde0f487d50fee42c2910c0b9235f07a48d7921fa0fe03428edc79503e2476a8e7d1cf01a148760f8918f01a5472e01e80a482ab07a407d807323960552909d213030e0a9290dc04d043148660398152a42742cc90982a6a42f183c12b521583d646ba8bbc70d0e8906868bb81a0a4271a0c28e5211807e0202907c13b06314836231920b9126233a904c17d02220e340d85207851642ea902c0e7054943662ac90d90e85480e25384baa40307b48ed50ed8f1e43b28ffc3b1075e146a8fec1810361424e09a81330146424a8fdc6cb060510ce219818b0a3d47e600f81248fcb1f940cc51f78f1a07a48c151a3a34622423fcc7f9033d24ae0ba870f1256067a89ec61f227947d602180a4a3e717748f8c7c110bd47be01f90c1005947b686c8558a3d7171c1f2515d8e3645728f4c7f1033d45d612a82510c2245d28f3c12f0aba130c8f2c8a71199478e8d98462a3c341fc8d848b19162232a8efc0b901a147768ca83baa3b718b48ecc0b9214d475e30e91b4a3ab2294464855ca3a705f40bf802ca3a304b40a9431383c60c4c14151cf8fa61ff2447c8b1111d473647b8652a397466406950f7830243da8e4c1f10ab9471e0be81110361471643c83baa3871db43ba8752a3831e6c8db46d38da61e1a8dfc419237b18c4231467f8cfe1e1a8ddc63104e146e62ee87c1100d46de38e8752a36b02dc31790a6a36744dc06851b1816e03428d7c5330f1e15628d6c1750e1e0d3244fc54f113d46ae38d916890ef21dc46751a9822a042c01651a7848a0d328d2c8dd2347229c26351a180e6034a8cfc71b233b060c8ae5141a282194a8cdc1f100e644b62ae912d02a546663f387d0a32f082c8cac80f10cd464e039919181aa463e83f855ca31b209c3e6518b83b205c28c4c7150832143a8c3d07b063d461605f8464a307187c85351818a66454a8bfc7270a41454e0f5913322a6233c0de87d301a145f61e386cb0262131a8bdc137063945463169150a2f3010c05351778fe61f9c0a85175831a147a495c7450ff31fe4495517382f21c541a651718d4a1d328b7c137063d45b6216851aa2d704bc0a951698306147a8b3c62d08c545962e583e4a2c71c34287515d885a147a8a9c1eb22a544f63c6915d2265248e38789230c5e091447b8827109a44f41385161885a457e0c687270a3d195e3f588b88ca3195c3ae8650a2bb232c46788f511fa456e3a287630ca545661228270a2af23442ae51558d6a1d328a9d1332192067a8a8c0b908c5453e3e980d2a29b0254056514b833e45268648558a28f188432951458e36147a8a1c62d078e11923f2c7f10fc9450689c855ca27f0f1c1f9513d837a0d3289dc55922732344480509fa13e034a89bc88d0f9944d631882728feb1f4c3fa50f99066218a876c55921c31d1486cc8f51195434683f80d2a1971f7c3ff50c591b62322840c1f121021562860c05700b2078a85bc7b30ffd42c6862819ea15f071446f50a781a2194c84fc7d7120542562cf9124a1270284016506d8172034a75cc12f11b124de42b88d4926b03cc34282aa9267167c85349318086425246cc54311b124be00e9092925b07ac8654925875e4362491c78d21c124862cc909e923f168475c4917806a43b2487c719216d24261cd90f8877b0e8c1de48ff87464342469c5452181206e1d2881a918f07ec85748b7807a41b242dc0392161039610280e4852308041484271873609c2124c1ff049110ae1d3842a879b0e941e643d3874a0f4a182c399060908660fe8218842b07f410a421783fa085a109c1fd0425086e0fe821a84e70e6c1394427874e) (q (ReplayFast.packedGroup 6 0xe741cf92a3055a19ec6b552e781b603745f992a318214b96166820aa5c700d41dd90d300e94ade43887fea51721741dd51e38f6221ba865c11d02e134e601a886710be1f2c3e08077065243c25bbc3eb07e22dda63bc39d073e0e8412992b704a1077e63b81df1a47348c2cb859517fd348e68885a31839077e63b81df17d133f644988a8998f318412d8cd2993308bc5f44c8d873a0e7c07382ac990f00fc0b38413010131fe0979233103b20740a84b7b809e01da5b5cb930dca2daa5a4c037029a42a2336c5890d7918660a3928a83bf077c30c82af262a19b45a48c1d058232625a4c2af262a4af45bd8c05184a2fcc3348b4896f70abc98a82c1059a08b463f466d97fe0b04643461983be4af430c8cfd1a222ffc2d9822f16e20fbc019820b100e1f042ee86e5045a329a30cc1df257a186433492e3191a301469c8b7b07e219b49728d23101a11143ef88fe96f74af469c930926162dec30092eb18cd32369718c8d184a00ec9798b8d0466331c10586e5100e35c63e0927e991b4b8c33491e3169308bc5ad8b490b6608041d1839525d2302c9758bef0c024bfc3ff461983be186460e8d830076082c40687df1ae20ef230cc3a3257a432c6028c8d1a7207ec01d92a31a52199c1058805101a202c3ef88f3122e0ef434d93070c32200a865c3eb2592432c61292d780763362865d2a307d616cc1d1839d073e0e848f18c110cce4b5c11585830b0a0ab401280e704b22e645f7803903fe180486583baa5af0fac1d1839d073e0e84023801d003e016c1568b5b0b12245c12c885d17de07fc96b51e380760fac66cd1dd0415077e95e839d073e077c9739305258e0abc9648cd9003e016c156867b1a3a34fc5c98c2b1b1e00d48f1820a99b34b1c15792c919b24c4298bc04f029a01da66cc39d073e0e841158585055a039c06b82af262e30ac5cc82e1221a2fdc0a68cd8a62f00ec8ee88c6a5934af46438c8d17e6327401d9317118d4b1e1ce83a1262a2fcc64e92c90b0609749635317a3c62d9e1178b66a5930e741cf83a10456007412e92c8a62b0e741cf83a1054e0a942c2801f04554c4e1ce839f1a3a30c46435311873a0e7c68e8bff1a2e321c130867b054e0b946695305a57a4c1467e83ef261d4c1695e92ef87d60fc498252e7873a0e7c60e8d891b06326433d82a705ca098467641df83be3444971cc1d1b0608bc5c392bd1a660fb401d92e31a9e111447f8867101e08b410582b319814b8e97592e69ae311246b841df83be4b8c977530f845e2dc2971d2e3261b08bc5c652e3a6124b8c5bdc22f16f54b8e975822f25c54c2e01d83a3260e08041ce8801101e231c159825d260643d462c823316c94c2620b9302a60f4af41cf83a10b5a16cc115805b16ed4c0e3bd839d0f0a0e7c1d093030b06184c115801d04a14c161178b76a6070e741d0825d04a608bc5b252ef83be33661178b5a83bf4af41ce81df19fa301469c803b07e219b469184450772219c40788c7055e0afc15c8bbd25263362336d2bd25d64bba0efc39503be2ffc5a48c2525d219b460552e9806a16cc1f7804f074a080422285ff07722174433885f1efa200c3e592e88cdb00d45a485b307de013c1d28201072a4bac5f7860125fe23a43ff85db0bba19cc338866d0f22192c46f88ab26020ee442e88671efa1f2c1e9924d00ed4c062248c16a5ff00d41f792fb8fbe0eea8f1c03507de20343ef88ff088a478a0efc5b307de4af43c281df00664bcc68b92fb04ba201c63087c125d6176c238864925fb122c2758488a5f70e7446382af057e0ae45db929319a54bce97c83ef25e623fa97cc5b307de4bde1d0885f0f82176c97ac649050d4bce01985b307de013c1d2891710ba219c42f8f7d0f961f0440d807700ea176c2ee81ed01721e44310862d214d478e2d983ef009e201440688071efa1f243e0881b00ee01d42ed81ed0172192c8f152f1873a231c15782bf05722f749498cf0a5d70e741d08611013e0962974c7c110360f4c33986710cda01dc2ed85dd0c5a49343c888ab11bd4b9601982c1118d4b5e2d983a525d531de5f492bd25ae163c2d385a907420e7c2bc822b00b60e742bd801d04b215f400f82ad25ca011c9748c77180a34e4977c25d18cd4ba660e8d8325cf09746394c77873a0e8412c92e917de31ec62b8c7700664b9c1608c6f118e49de93b8920a5d316cc1d281ff25d230ac6128bf325ce12d430088031732305c48282c312414ba61f7803325d24bb612e8d8ea5d307fc2d983a525ce4ba416088c7100a4bae7be88031036181c300845b0876354a974d2e703fe327425a8601174e325440182d7120a2482973c6690cce12a464852e5971a2d6c971c25d16c94b861188be8a5bf004c1e152d98c0e109a550d2d915414b76402820aa5b7160c21d5157a2ae211a96cc32915b14b5e022840707854b5624d92d3906621ba8dcc5972372231a968c033118d4b3e2d092cd8582082a965c7bd0f514b261288c56a58f094c62b528d81b60afc94652c58b423622961c8a110194b063bd81d5257f12a428e52bd873e0e8495dc5cb00ce08aa95cc0370596053494652b78b06007411552b581024ace00e80a6a563203c10552af88ce1e9a1e6c5b307994ab626592ab80ba0f92954c08d0c0e10a2953c19125394a96529832913bd4a8e1ce839f2543) (ReplayFast.packedGroup 6 0x4a8c1ce839f240a2eda280c7df0a021104483450191421f7c24e89070a02111485f8c0a96a705345a94b71906a085a5a9c3f12219247e1ca8bff10d3166c612441b820e065c60b4395872a168c2ce8d16872b106c5b888692546247c5be8d61177a0b5c06e8b530076082c1ca880d0cbe1f7c0828107120e0eec0a3814d032211041f48ccd170d2ef69518d6101ba00ec1ce839f1b1219ec5de82ad19822f2400b801f0416203432f87df020a0eec0a3814d07d202045c34d07802e00940544b7d80764a8c11d8d0705ae082c406865f0fbe241c1dd844107d233b40c888e5021232dc0a3814d16fa00f40408d11803a02a2683c03b195a2f24105880d0cbe1f7c083909b032233b622080aa999b00f495a4bc9873a0e7c15782cb054e19ec666491f97aa247c5d6c23b1759247e9518bc9007633b45d982c50416202c4798d0717c6199c48f8bdc9a0f2ecc162839d073e19ec1568025002e00ec1058d071a2211040534d11839a07540d84d07901a1f7c84d4ced873a0e7c676867b05ca0a9a676c32300762f8c9838cd3841620343ef909b198f2f742248bce995b035c9744ca78d124a8c25d4c618a8e126a5f4c5bf16d50e5616b8394977b0e741cf867b05c20a9a434c41b253634421cac20b0cce03741d481df03fa0e54402880d1016226432f88f30936127447281050d321a6c362812f0e1a14b40bb81e70f161bbc434891b009a21640e287a5010e143a5b8c41b073a0e7c64692050b120b8c5b88cd31726096c6304b71873e0e7490282af00762dc4486d2b112192dc61cf839d240a0b8c646906b16e22ef45f4823d19d92fa6332891f047a360a5dec23d1b112e4e1ce83a104a52dc61cf839d240a0abc646866520d62dc401d820b101a1f7c84d86991b1e11246be4b778c3a429a5b8c39f073a4814157803b041620343ef82df191a15f42c283bb07d21b7c0ef820d04822dae33085f88c2b013403b441b8512077c0fe839d073e16d45b883a30076106c8358c8d240a199415782df118e2014406880b100e20d440187df11e61f0430a8b6b009a0fc410c8b77042d185630a83ba96d72e4c5b586988c2b0fac5f486150dca2ef4656461583be16d430a85d897d334fc5dec05d190d185684d86990c2a363a32bc6e50d31106e5b8841b00760e8c0ef85b5073e195c5aa804d07e2245c42e886710be20d43e5880f0f82086403b88c721e20c9c0a382af0dbe0d045d6465780760e741cf803d0cae2f8c33d82ad054e009415788c7101a1f7c84b909a8caf4a8c5e4803b03be16d41ce839f0cce2e341579307054a007c32b92f70775195e01e83e90cad2e3601e803b118e203440587df11e60eec34c83e907d61b945de8bad00ba195e0b7808088372dc401d83a303be16d495181fd073a0e7c5f488c7100a2034405865f0fbe23cc5c68907122e0eec1f483eb08362df4694803d00ba02040a3816f020a32dc06b86e5055a199434c441b9132037433388e5020a200c24d849d0d321a6c0f3812f08361c3429588d30dca195c0a94c99802e007c0404b8d8076231c40687df0cbe2e3494a92a3073a0e7c6358c7b01ba19ec083909b19320ab25c6c03b118e20343ef865f171a35ac06b8107213632660c8844118cd2e3640687df0cbe077c2da839d073e0374083909b032211045c682ad18cf005c01280a6971b199433d8b8c97d34a8c1ce839f055e2ede153867b09752e361d181df03fa201440186011b1d2dc6144839d073e2dc4157920526260b5c5db4b71a546341c1d481df0b6a07f41ce839f07422dc41529205054e00945db86650b1200dc12c88c718c2201440186011a2d2dc65b888c7006e2edc94a82e3198d2dc61d0880d1016201c32f88f30f822fa45b892f51a2e4a8c68381df0b6a0e741cf85db0bb20fa45c68d1d05ce19ec5db82ad006e007c06e803d213202025f4cd1703be16d403588070f82202c4798be90bb2192463b4be98b9e077c1068b8d1a3a0b841204b8da546341c3728667194e0b7448f8cd296ef201c3e0880d0f9201d403b85dd016e07b409683290d8e03441818b6790861f420efcbe9193249fc2cb81df00664bfc5b39315055e231c40687df1a664c725b3d2ff16ee326493f859717d24b2415792c683bf2fa41cf83a116ce2e340ef8c8d0b0a08ac02d92e083bf326401b803b03be11645db4b8d98ce2fa45b39315055e326493f88c7101a1f7c2cb81df08824af45c6930e96cf2ddc5b38be898ef0e841434b77a5fe2dda633cc9903be2fa422b930326192e3697783b896ef2fa41179319263a2fa463b8c9924fe165c0ef8441257a2ddc1dc8c6716cb2d9412e8b8c98cf219c4078be918ee4c6464c927f0b2e4af497c8c6704ba4bc298ecbe918ee326498dcc6104ba345a98ccbe9045e4b8664c80330076077c22c8b70a4ff4b846c18c9925c22fa412e927ea5ff11640ef527f98ee31ca699cc990066077c2208d330771326664c927f03be4bfc98c527fa4fe077c98cc45917fd4c462d985daa617016c643527fa5c230742ca81df08822fa495e822f16ee0ee442f87c110ce1f2c1168c0516b62fdc93f8b7b0dca053461584b7173134ce9708be9257a0fc41f68d32a61303740825307859a0b5c5d65305841646541dc41df97d208c40ef52ff807600d45ad52f395220ca456552eb8dfe17e2974c0dd1ad7)))) (q (q (ReplayFast.packedGroup 6 0x2f63ae8558817702ec05e87a4a14b0d3c1c65099a50203fa84bc54f0a9a345a6d5c34f0715285688e869a94230e246d54a0d863a0c7c14d82250b19275e4eb8a15141a14cc5084a158a4e14b450a4dab824206c26cbcd291aa1362605f91ba9afb1ae43a64d6b9a2e12ea6b0c2cd184134fe2028cc09a6700ec6104d298a9a15448674d23a272195268ec7152492481a669c8670f96334c5bd40e981d2129a280c66901b60eec42e886710c620c43f085009a2f0ec486a4ce785ae082a66fc2fb0681334e42f87c110ce1f2c42e8f7d0b662e1c02785db240201d2663c1ed23b1330602e83e0997b1c9c0c68368996f0de44f64cad8ce21c3c14a49dd80ce45924ecc38521f9275e4eb89dd13b1329e3cc90a4993b0cdc18f4c958b2a121c24684410c9232461da8c6fa3e2176a62bc53d0a721ccc8964c058686095a5ffc055042d2fce5f982c1058636525f9cd9705ae36aa5f7c5bf07c52f562c48256977b22643ec4bb7a5a6125a5d9c71b0a312eb6308843c8a23144414a4ba782da057c0f14ba38b6a013410b4b8d869e0aaa5c3c5b307de013c1e84b558bfe109a55dc5b52435299e4518a4f8fc2041248fc6db247121a62bd857908ce0f8c204c01d08750e3e87c909a84b31024403420f906e0e545ad838f04b2247c10782b9057e2eca107c91f0b4600ec1078bb30416036c402880d1132197c3ef8107213612ac66f8b5519cd083e48f85a30076077c1cf820b100a203444c865f0fbe426c107886905fa293c06d8107020a051c6278b86949f00ec2d18cd2841f00ec2d1820b101a1f7c84d865f100a203c48f8cc70d7220c41d183a101b6041c0cb84ab1ab619cc14a8293068a0de4637820f14c5247e2d1803b174e320c168820b101a197c5338bb684b30bdc12c8a4f123e320a533c1971929293e2d1803b149e2f8c67b80db0416203432f8107032e35f2527c1df073a0e7c3348abb17664a545d18a4f068a2f5453382fd17592aee33485a30076077c1cf80db1576082c402880d101620c432f88f30526041434c82fd028e1b7c1a08ca29577036c33485a30076082c402880d101620c432f850191e60a5442d83790d350e3e5ad8837072a2aec280825905ea168c01d8b99101a197c3ef909b0ef60e743b98cc70e9a0e3c0c8810701b632542248c9c8a034a545c685a300762e6440687df2136331c01d8b99101a197c94a839d0a022edc0c8841b07152ede08380dd095632425ccc5a30076082a280c0db0b4600ec0ef8805101a20c444c865f0fbe041c84d8b8705fa14041494b87895632dc65e8b558a560842280c67301b6077c2808291095609146354abb906e2d6c1ca929515762e8c12e8bdc95772d5412c9295170e2aec9768c7a9577036c55d425984b22e9c16b8c9e96ab4a545aa8b8d971a2f7415f8c9c971b2e3412e8ba2971b0afc12e8c5696ab168c01d820b101a197c3ef909b198e2d5406d8b8798ae097464e4b5585d60e741cf8107020a06440a38b5496b720dc94a931a96ab0e3c3568340957719a455d451190622012280c501100a082c2b485650526144410a4501906a20c42804abb806e168455d820a957b0bac6274abb873a2034405865f11e6041c953869a949f168c01d91970b460e8c48b8b8d16a9096616082bf17c5084607086730939083e0ef81fd073a0e84108820f10021e942fd808304b1247e12d929518ad20de1ca8bf317fe20dc5fb891f170e2aec5cc8bfb0576036c5ff83a303be0e741cf83a1252a2fbc1a28a4f14ce084411d82391a4630745ad83f1122e443442f81470f820d0436f85dc95770e545ff8837123e2e1c5fb8bf3176e2fec15e92911855289655d8abd0a4e28925dbc91f17f60e545f98bff106e2e1c94a8bef068a0e745364b8797e62ef45cc8bb717ee0bb4615859f055e2fec60283450cd20a544188905170d2ef65f981cd03aa03dc17b81b1177920e614a883910012ef65fd929517de0d1435c839d14460e741c08ab6923f0e545f98bff106e2fdc1ce891f177a4a4c5cc4bbd923e32b44858ca7185619a41618bbc994f00e406d839d073e0e2c653819110ce1f840808147189d32b601c87df194f305c6128bc988920ef248fc39d055e0ba41758b991856036c01c8669177a242c32f81070322247c1c84bbd982e2484612491f8ef61dcc3a6405183fa0214028801090d30e7c534483790d220da450c503093920de5f9891f1732329c5de84b718562f24334814703be0bf41cf80e1052620dc41888a1120a127434d86990dbe21940908a210a5a305a653c39d055e0ac49498bfa980b03845e4c4ad18212ef65cc81df05fa0e7c534839f023a27aa48fcbf301b600e415a891f020a1f74431909b2602309248fc03903be0bf40a68b5b007a247c0ef804700ba30142dc823d183a0fac1dd821916fb1ee4433491f88262ef2280c2150ada0a4a20dc6b907210e561ce839f072a247c5ff8b7d055e140461582e70cf60b945cc82ad195a005c0128b9917f6425c20d4bbd828e05340408b5a883700e484d88670fc2106a5dbd29517dd14061ca8bff123e2df42808c8d194d14062808c2497271e943ec4b878d361cec60b45018b122e4c5f7850125ce2e1a280c58917262fbc2808b8797320b8c12f8bfa8a0316249518c110cce0abc280890b170e1a6a280c6670a012e1e39b8c1696fb) (ReplayFast.packedGroup 6 0x165c1d387ff0fbe124c5dd803b088a0ee216cc053168a2e9416c4bc78a9a154404a843e974b17fc3008bc722ca2e925a2cb3f16890b6616c84ab17990b665ce805305b22d162598bba85b30b6441dd1d9178d19ae04980a885b307ec2cb8ba1075200ec22283b910ba200c3398bab0cd619bc42f87c110ce203c3448b450a9615042a8820b0bb643c412e82610c92192c3268ba5176a236c470834f1076213c24682d9069213cc19589ec9b2f153c2a686670cd22f3468b8baa9b1b06bc1c94d8785520daa59dcb3b149535d60708673107135968f890f09ac331a488c8c3297831cdc3494b598cce1a6259fcb5907d62f0259dcb3b0a4e2cfa6a8c287045a0a0a6a1c0e7024934e61f888fe9a6f0fc469c4d3385d20e4a68ac5b50b6633be5f69119181133162a5854f082632b60b784fe892b1e9424a880296b3153c2a883e907e20f8402e8b589937124425d4ba18a9e15442da85b3174244645e04c758f7a2e1a610c54f0aa216d42d98c412232349a5ecc54f0aa234fa551c59515452e2e1f8807696a302e490e4b338a9e15442da85b30a1330f488c8d0084db0e9c10880e104d9141e2848507215d2c9e2a7855118aa44646a140e98a9e15340744aa387e21772545c54f0aa216d42d98c49223234c245cc795228115d6278848c8423140c10842e78cf6039c17382aa80b70c24835405380a615342a884ab1aca35d42ba805b0a062cca2bac053096e2f64900854b0a9e051c2ba83e909fe1c04662814d171622ce01e808080b7014c25b8bd92402152c2a781470aea0fa427f8701198a05345c586b3117207743bf854d0aa2017402d8d37063e0f1c5518325151515d60298d75095635948ec8d510a0647646a88b271a2a014c25b8bd9007235d445983b710ba22648429201117204bc2558d6501ba0e8c5a8854b0a82153424e85730aea19ac61080bb0852022c63a8d37098e0ff44568b0f03de1fea63ac053095635945938d15096e2f6401c8d7511660edc42e889901ba12742ba83a310ce22e461083cb002219bc2b4857324022d442a0808b1b0e1f8e43088ef10c623043f185390a6e079c39a845c8fc707bc3f1845c9843014c2558d65164e345425b8bd9007235d445983b710ba226406e849d0ae642142a68551163e108c22a8d50917315342a888b9166746ec6a84a15922a237245ccb271a2a014c25b8bd91aea12ac6b280dd0a0612640018d8691672c9c68a84410886365a3f1c7950f1e18923d7c0550b720f42361c667142a2392029c053088215342a890cf1aa2361c2238d7480a7014c68a849388b2152c2a88407090d09b641987ae80a734cc459805301ee12441d984ba8437444437740539b1a22cc333859f2136218c479805311721a6a029cc9b1b1a22cc3338c210b3e426c43188c110ba226441a8f7d074648045a887790ee2152c2a7854106561a446ba85030a0a35448b28c75043614fc0f380530e9a2cca029c1ff025e1b1424981510fc622943db84c7010a014c3d2421ba402497c2a5854f2402051c36f84ff07d21e4c0f78b510a82154424d800d01be05443f187e90f6e246c37786c30d8e0f4c69b9119189a09b410d4c9b9b1a22cc333859f2136218c4798693117335d439b8d86916730846c6859f2136218c479885d1062219c9008b510a9e15042a68d650762435464d8051095a2f62028c6690fc2167c1d182c310b6036c34d869903ce05dc6568295052614b42868379025a22cc45c884310ae1fec91d8051235930866c6859f2136218c47988670fc2217441883a324022d442a7854d184235941d890d5193608043348d75095a2f64161885b01b61a640f3819305262cc4299869a9663152c2a785410a9a15445988b2f0262493405d87ed914e1fb2610cc211ae9315e09781ef0f1e44bc2ac4c21a40236342cf909b10c6199c42e8899092e127406e8bd901ae04bc4608867101e051c677806b007e30841578d61024a064462b4cef8b3e426c433880f19de30861058c2099df2e2c2cf909b10ba2264333849d01ba2f6406b9201092e04bc43188c10a9615346b092a30e661cec3488cef254e13c459c8533035e290a953c2af17b248040a3854b0a9e15342a8925d0a722c3c0c883ed024a34dc00983e0a5472304479859f0a6e497c34952938dbe13fa900d1d91aa2361c2ff8b271a2a11146ba92011aca140c00192931b1a199c24e800f000a10a443c83bca52748046b28d7523b235442818b271a2a361c001821119364a4c5ec82e725463082001c4450bfe2274419887d10c610a400183bca5474a4c5ec8b271a2a35d49008d6523b235442818d87088a17fc01d83bd10ba421444c84290422023464d8c750cf6039c155834f04c233ba949cb271a2a35d49008d6523b235442818d87088a17fc01c80dd077a2174433908511321f842148211020204140468c9b0322065c1578c751b5633ba900cd8723b235445938d15088a153c2a683b121aa326c2568bd90072036c90083bca523017486d4b27895235942598d8d23b235446c387790ee215346ba874d088e140c39b8459164d4a062ff84470a06108a93fc7b110c54926205929ea47316242534a4f949e219a900c8670fc2041415f8c20a3b315342a891bb88aa433a8b2c54d0aa2130604f8611087d117e33d82aa88bb130425f845f08ba42ba88ec01d0149)) (q (ReplayFast.packedGroup 6 0x174e0128017014915c601d8bec881f00c498b405b80b6103a2b7c2d519b1014642d9125221a1a6c1498193032a01442998b30881f153c2a88cee80b7173c2b882d900b612b4696405b8b9e15c416c87ed237600cc2cb81fb00960ea402d8b270cce174c61f856f1006201410582d3081e1614897456f8bf62f1c2b78d268ba7153c2a891190ba51d5e2fd85ff178e310202dc3a90ae2173c16c805b0972142202dc5710b9e0b643f691bb0066165c2a78551122e219c407820b0ba6446402d8d3d151609740d7910b18d1174e2e7857105b2010c629825d04c230cc54581af102114262a785510a1115c62b887ed23762ccc95c85d3045a30da2b8c0dd01b61d5c69686850ae1174e61f83ad0fda46ec01985970416201c3e0880b11e620343ef854b0a9e4ae49418c37028e2d341f484ff0dbe1c0459385d30d312d36025854b0a9e0eec2ee8c3d0dbe0fdc27f4b33855e0b5c16882cb057e2c9c61b85710cf62a2c1168c53187e09746198093069e095c1558583003e436a545c54f0aa230e2456c59705964ae40068b488fdb2f64951405b85720b142b8805b186d1d5e2a7854d01ae03742538d2c8dc706bc8fa45d38a9e153433386691a5a43542b8456f8c0e03946344505806e339a207c2c1059a15c461b830920e103e6418820110060a542fd8c048097173c2d685b50b66012c8dd929101f20b642078c370dc612dc593440fa522323a07cc5b50b66012c8dd840f187e2f841658233186d012e20782af0b6616d42d685cf198a1fb4593804b05b22f840b4804305820b4c2b880e7024a06bc8548cda809716cc2da87ed164e174c59983f1006a103c5a685b10aca15b42a082c30776217443388990fc21f2c2b890971a5a03e406e849b020212740bb804a81f316d42d987ed164e103c1618571212e34b42e98b3307e200d42b283bb10ba22642b680f9093a052c2d985b50ba62ccc3f68b27081e03e42b78b4d029215042d8856d07e200d42b283bb10ba22641618571212e34b424d84c7115a1fec2828a8a8ae3153c2a887568adf0fc401a8565077621742b7857100921e9405992e28fdb16cc2da85d316660fc401a8b4d0b6215942b6856f0ae2153c2a08551096e2e8425583bb151634b442e80dd1132126c24e85030a0a30848b287ed0296052426388ad0ff601243d280851ac11fb62da85b3095634b4545856d096e2e8406e85d316660fc401a85650776217444c849d0a0a126c43387cb0fc22d342d885410202012e03c807703d2012c02487ed098d33162d985b50b9e30dc3718b27167e16cc2da8c37081e0b2c5f046e3881e0b345f045d38b9e33142d985b50ba612cc59345d3881e0b5c5f0440f8b6616d42d685cf081e174c599927b187e08cc8dd86e3198b12d416c46e38b6616d46628b270ba62ccc5a685b10b5e15942b6854100622f841058805101a202c44c865f11e61b8c2548d2c8dc7037424d8105093a1a6434d812f0dc61c348d2527b8a9e15441fb83de99b3065c39d86c2998b174c2598b328ba7336401c8565081e16cc2da85d3164e1c0466283bb10ce203c9584cc58b6616d420783f1198a46ea2e9ccd90072174c5f0525f80720eec42e883101b60a4c91d910c969b153c2a88b4d22322d2a2e9c5650ba533662d985b50aca173c16c8be1096e00ec59385d399b215942b685d324f5480635683928fb71f143ed51ad806e0412647c233187d30e666d911918712d8e4308b5391de18923abcc8f223230d2207c5b50b6630dc5b19097081e46ec3ab80311a5a03745a94d2d8a9e154462291191a591d5e3ab91078b9e2cfa3abc5b50b6630dc3b8877f0b9e2c9c38486e514fa1d5c16c811d23591d5e2da85b3186e2c9c37287710efe173c384840f2376152c2a780f70062053488384ff16a60fa4006875700ed103e2da85b3186e15942b687710a96153c3bf85cf24be2e8490092a7256a2c9c38486e509fe0fa4207912516654ad65b190970b662f64696925f1742480406e85650ada12cc59992b5100a203444c865f0fbe1274083909b0a562a2a95ad2010aca4ac61058be0a54f2d8c84b85b317b234b492f8ba1240203742da8c370aca152c2a88147020a1f7432f886312164a9c59384b316660eec84d83e90882121a953c5650ada195a92fc16723592d8e92f8ba116c6480601b8be096c72d8c5f04b53829a16cc2da85650ada2d4c0828b330cbe12cc4858657164d2d8e92f8ba10b6a16cc61b85650b5a153c2a8820b101a1f24953911917b22d8c0a69200a54f16d42d98c3724be2e8464780db254e4ae48dd52a78b6a16cc951c22f187d497e0ee877f063a16d42d985650b5a2f848d6814702ce46ec019820b101a1f249008c3f09e6497c1f884931665497e2a5855100ee011c1158285091948062a7855107be436c1f4804700ed46ee2a7855116f244645b151ad896e173c5f085b50b6630dc2b2856d0ee2152c2a7877f164e1c2437284ff096a0fa4599803b224944be16c82cd186e42a41168c3ea153010c2a785512232436c61c801d035e029261bc54f0aa232c488c8c369b2f20d43e14cdf906a337c10a4d15809a1774004821697c3153c2a88d149777024c12a4ba5835e34ca5a2c54f0aa2330259fc4b705b120ee02690a885b32f8441d805305b22cfc2498bba85b32e740fd8ba505b22f946cb80531742) (q (ReplayFast.packedGroup 6 0xb0c16b8ed0a5e34bc45ff51a3a34611929a8c33105f14d3e097934aa69b04b469e47c58f8a1ea28abc79322ad4d2e1e393498d8a131a9a3c8f51225455e0f79156a68b1e542ae4ecb991e38aa649cc931d951f960f387e502a14d0e0df8464a2af455c91d534187121d42518c37b14614cfe1f883ef1df14cf62d991b8a67700ec84d533980e2051299bcbbb1f2d4cd622c85aaa6671b1c19486eea6631aec2d5532f81de078a7fac73d0e723fd2996c49f09fd4cae2dc83d4a65311141de51d188aa4742993c8e3106a2ffa12ccbff04b2082a992c143063d4c8e709903707da4112990c3870ea52ffe2dc8bfea62703bc989531f9d0a0fbc74c53078e0e4c1a3fcc1770ff245da288c6690a212fce5f98da5057e376a98ec34f05e94c6e24f925a833b06ec0ce5319a1e247c41da5317936e0c9c4d94b8d85ca2e3297ccf211b760fc47804f0b8586386a765cf0b1c4a0b0c765512581224be2869c05909b13bee3c9821a9c2b187c56d4e078c3e18845834dbd831a0daa40fcefb1e223c042218f1c80f3434c03c47e98d8e207c89247ad8b6a2e8c00485da82f72fcc6de40fd9c0e38541f58e0081b31a443c580b90a9207b4375891b12221fa444a81c524e2236c0a8815308c60364045870d01f603f4036817b0f594c5603284d107c94c4e1a882aa80eb1f0c03a530f8f161a44375530d8d8e04b485753078e0216aa981c793260307bc2ae511d80264472976ced925da36b297fcf211e120fac78052f9834e029297bc44511fd4ae602192b8a5e3205443890aca5a73c849698dbaa4f7005493d52ef9b7a0fb4785513f878e44fc2638875914a21d2976c3ed1db54ba63b7877d0d6217bc384487790ee1572973c0311b614b861aa8256a5a70fbc78452c9878e131a963c0e705514a0e038812492334a0c48c502d87de0fc481652bd89da15d295cc1af024a009405241a183ce068295ad231094d086e10d855ca563087418f52a7843a327277dd2a71dfa111c77d52a7888a112478652a3806a01d4949d0d311fd4a46888855ca51b06041b3528391fa193a5c9cb93020d49ee00e8080a49f03ac154523786d248ac0c480aca3b300d41f891d5809a2e8c6cb8074a3a311a486351bf80ba0f8a8ddc66901b60a52637cc6f077146961f58eeaa3272df41dc429381b60a4a8c4c17d01e924ce1d189329aeb0ea46ba426d840209b28c0c1ed2325195e2c98656978316645e051758a4a48da8a6c03725192d261658b48a25f07ac927512583da474288cc72722e9248e1bb8922924b0e844924c5583d6315261fc1f1187d2f862938be08fc700dc3f14b258b2a2c92653c39d194d441e05f91bea1b705e48c450d58702460283bc5a321a9331609f8cc4993b04dc64e49178746245a626c54d20ed01460288c4ca1ab00ec1dc50a9871a3ff61c9818106d534e62ca8d389ca3011422b914c9ac316ec2de87869a7b1b1c1814d2d83061472693c2cb059e36f2677c77d0eee1a1c88a4ce780ca0f8266dc5c307c5336603081e2998b088c18f4c9581b62202649cc9305820afc7434c939ca20b5c7dc4c8f991e3f1416b8e52991f0b0415f8e9a98d319fc1554c6584060eb42e580ae98ab149c2ac4c53917e2272622cc45089211148074c45a002111c7fe4c418c7a163261fc0b7243e44ca61ec61f0f1a194a61cc0b90c5a119261ac09304ad30ce3b787770e99308638e8297070a0d9c0e88318980b148c8994be182ee2e425d0c1eb03392e460f5819e969b1e4c9194b4b806e0b5c36142938cd20a4a599c79303de47549264b3185ae0b0c5fa4b2587d644aa450c0dd11412c8e2a5855109192c7e17082a89607037406d8c928cf3153c2a68679094d20e606e92848ae312cc2b888391a352a2e33d86bc910300dc440820a907315c42598c030b2e12ac685805100b60e94025910701ba07ec12e826118ca335c049827501ca09442fd8343069e322c33982bf1071281e0d7910a8fdb43ac08347e38596082a2b8c5cf167e15c402d83eb0096165401c83bb10be1f042ee85db0f22219c40780511852082c1658cd3199608cc5c84757900617ec5e345718ae208b402847359836065c5fe466f8cde2fd41688c848cdf0afc15d8bfc8ae3016c1f5859500a2012c2a585510b9e12dc16c80390776219c3e5880f0ae22fe464a8413262e2d7a2b8c20b05a20b2c15f825d1902316c652834f0126065613a825080a3173c02882d917da12b4622859703f6016c1d2804b032a315433384b5187a0fac2b883bb10ba200c3ab8c52832b173c59f80519892016c2498c3d07d615c42ca83bb10ba22648428051188a1fb45a5854d0aa2065433790cf188119be2a585410a9a1544281844309322c8c24e8b1f160615cc33784f309e210a45038b25011607bc3c9845c832b016c2498c3d07d615c42ca83bb10c223bc43387e110ba22648428051188a1fb45a58541088247646208503093212742b9866f0852108c0458c530fc604040ca845d0c9a1cd4312405180a212a461e405195160fa402d83a50b2a15c41dd886311e6219c3f0885d1062153c2a683b121aa30d410084910fda2d2c2a084ab18923154161866900a12a2e02d84a9187a16542b883eb095230f42a7854d0762435461a87ed0a9612ac62a82c30cd24434892814725251fb62a7854d01ba036c6228d171869) (ReplayFast.packedGroup 6 0x511416b82c11c9d3dee7bd8f8107de3722378d447267e1bc2a24c5cb07c5511e6dc8db107d636ca90bc357242d511671182c31d91510e33f82a68d033a5473f84431d1919f6340867d0f0d19de16b88808ceb19dc33a8786833f07a41c0819ea8831c741b5543f83d2429aa1ec111023e445a89ac0bf226950ee2f587650ddd50e636786cd0b194d263178908a43304bc9a445ed83da48622f2c5e50bd950de3ca91c88bdb17b40574f0b8f2e1d32757cf0b1d5d50d626a806507c950ce1d6805d00fa4332a18c3df273650be2e38786a4df35842fc4fe7a4de2b327efcfdf1fcd045608a810b0742445c0f1817f235150b61018282a85743d4141536b80f64daaa14c06107c14f5631785eb8f224f52139c631237a17ac13952978a920e6c318929704e54d0e31687910bae195447d8901114e4d0aa13c9150fa1205e40b91faa68f4d1c3a05425826e05c284cc0372131508e11e823b02e14d0e44a9342a843175c377537da2be0e322c3c58726f9507e537837d1599507608c81b0a83707a41c087f8a833183421b54178d5a15faa0ac71b13854f5e3c893d6a8271ae42bf54119b1246f42f5c8951059178e2f185eb015d503e2b880528213168c41c410382120014081540d945e2bec2968aee969716845a553f98b464fe29dbc793276d0da638e8368a79f07b49e753a78f224e9a3adc6d50eb54d36194934ca30b18c48c244a38e3e128a992c6db2649474630491d0a4531c8c9145223870e488a669c3ef19a5141e2a28506892b0ea424a445d8a921172003c3ad000d0c4e1d08312a1a70174869540b8d720be29efd3df268950262368cdaa80f026c1ad80ef031d501602e8cdaa807149c5624861917e2182982c5a300764c1289dc7952276194aa00cee304ba3daa9ffc59707de013c855504787e20fb482352d9811a4b628eec5a3007647729fec04d009e3a9a9fdc59720bd4fe62cd85951e414fde2cb859d0b4640da9fac6690d354fce333869aa7e307ac5c853ef809a42ae01990ab041509b6046826ca7db3c047c1825b200901e647f803500f14fae027804d1e9d425601c9094a7d300dc6ce53e78b3a082a9f2c59b21ad4f8e6fb90251dea401401a8d39232a231a6e2cdc504ba36b29f0cf6504ba3b629efc7951a454f762088240952b0ca454a4369870a0da29b0d36109fd2ae60bb817515712076194881ca2831e548a05397a73e4e5a9edc375155545063109140a7b309146c453d7a68a175c69153d58bae19525d0c1770a4e2e8289cd1390ca14e0e09082f8941b0cc49b98a0ca65f0cc49c144a1894213fa948c777030a4cbc1b5452182e6148242bc79325222d32422c845139521261cb86c7064e0a2c3b4884910ae0d2e69e81bb0695452e0f885312295036619586c5025e03629e9c055043144fe03985d70d8a04bc89f4845935a0de44dc482b905621129e8c03d014d4d7e9af917122294f3e0f389aca79b149451653cb9cb23e6c15f8ed6a79343442ac421b8f261b1410d53bda77a27ba7efcde907da3f7a9e3c9b313920cac4d35317a62e27229e2c11722014cae02a932aa78727244d38329136d4f061ee8068a77f1e4c8cdc073233606fc90e52b380264aca9dec32b14dd4eee14d8686a2e31ddc3b79170a7730fac98853b78f162bea9dac371156947b629991eca65f1e143c180eb265d21de43b83f2a76728bc558837915f54ec62938ad2a75f170c1f353ad8c3a43b29d5ce2d05863b4a9d4c67b05514e9e3c98af6a74b149c57953a385823952552c6c50d8e2a929d0c61d15b14e7e0f581ef13a949066629240a73b2a24543852515094e6e2e183de8043008400e8013044641ec0345399946a149c57a539793f2079c5175395a3f60a2c55853938b364a8a9c8c6090875410682083ed20654e3e048808f03c54e3602280a4a11f1e143c1893721b6423a9c5c06107c54d0e36283c72686131a9c4c60b04a94e1e04d81e2a6f741e49bd802ca70b07cc08b833b220a06c403e807b02fa05fc016820705e102b60d180aca7070a5c4ec81d106391a1634284baa6831ae49a05381840a081c4c28dbd12c94526297855891b3149c0bb88d8a25f14cc8a4912e926f182c129434783d605d49a28937068d4dfe298892ca6fb00841f1537b821a05c240ec12d0d8e20720cec78f01f614cc0ce5379a6f20c8248cc7910d22187448c86e89aeb08046ba537983a20daa9bbc04302494dd635c8c32a6e7080c103831aa6e3182c5dd46eda2221bb20cec1e70ab2233446587e70fe206740a8536f8b7617e2620c641188134b614e83668947128c696536da4d630ca3adc3310eb54dae10f80688eb7087414d831a8d0b081c1d886850b191bc678383ed1dfd1bb6378875b0dd915563c78554a6d3032c0f153658d221e4c9b2536783d626b22aac52f0aa94d962aa88cd1196245447a86eb0ec243ca5c8cb910aad14862488520a1b7025c12a488fa1b6223c88351a3817e04c48d151eda3da1d128d1c3c70d96468a9b1c0dd11014d8625484d8a6bf1ad461952e9867a4ba29aed3470dd5207640e86ea991f151464747478f260df431186910a5e1d1a9adc7930ab94d66012801f01954d5e14b8a36a193050c1904ecb97e6324c1f7817a9a3b04c42624c8f873234725f9cc8f1d964d4c7914b91a1922e420bdcbf302f54d5607d8150a6a7))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c069895907360eb41d783b122fe259c28c91ff02ea1ddc0e9847112fe02fc27a8eb9129d50b60c880290036029aa10d42d28412f860f8913a8feb1fd45f047458c3e1d128fbc62d1171451e05c862d23ed410e014801b015140f61d683af296212144c3896f083214a481e83c709b6260a40cc3ad07621b1c3628963123e260a05ec8851032223446780bd08c50eae1d583ad20860fb481a40d3850a52cc06984892976034c4bb94b312fe265c3168941298a5324a658901228d532e05c87d501a153260f684f9129d531ea588986a98b1e4427b899aa977034ca59848a81a752cc4bf894101a652ec24684f109e6266c4c7894f29874c0ca60c8cf0fa64952a5dc47f296625fc4cb896f00e6253c27384fb13064d0c4cd40d39282265ca59897f017252ec4c781f101a652fe3e988cf286d52eea59897f0c5a02e4a5d80d308fe1f343ea896f111a24048a185eb130613944cd54bd88fe25baa5dc1ed09de253aa5cc901296f1f5406754b5875e0ec45d954b38c8a52ca932c9670e1a45fc4c3517d878e49948be54b3875a0ebc06484709f2707440e481b09eeb0c048108f7504ba3bc2180cf9306023c727c9c25b04c23e4aa58c18323fd40ae1f7902aa95f49548c68d888e27032438954ad850a0952a55c45f126a03bc40954a98c3a44ea98ed31d05f1529e0f9922ca94b1bec3d154a39ce63bd416b9028a94352841699420a943528471782bd1c39528615d82d51da9527ea4d831ea93b132c25d549b8b8e1b6c95548778f2a175c43b50ed8a6607ac876547d88a651f2727c5130975343e7278d0ea933117c1905369a71e4da2a4bc8a7243119b62bd866ca7ef4fdc9fc8f010b223bfaa4ac3a1018202740f1549384aa09443078366a89f081402e83ad007a513aa48c1af26ed523e71582bb1da1523601c83b8a91716542da8c6ea5af168c96b47ed81b61fb2905c0b92286482ca1b445d873611748c254898c4214c489d535b83e24d6a864c6db219135961f88d651a71343e6878f02a4970a2c903924b23f52ede5db9288a90f2e1c8448ba2a90b119c0335483813e184412a5481813211ac21c547f8b0a15f42fc547d90d2119c1e18013002a4b6c1f1547b88ce0f8aa16c2c105a60b5c7265421a8420afc1688faca84339d415c8e56a7271b14a1047f98a5a1fe29c3c6ad0e993e6e1458f9a8da7153c36953398a5e43b25bbc67f055912963c68b76836f050c36d821d064103560c384a50a35033e06781b701a94c861cc812d0ff54b760e88366a3e31c743cd932091631564458850ea34720844144d8187fa11c26bdd1f1122d34b63908d2c9abf16541f892e286e744e4899434b86e60d2a6a6c251012e4e1a691c7951a4650da4b9c97712e600b269fc5e70bde1632698d33903c5343e7278fb5057e3a02675c59b0b2a167c82f4cbf8c42188c5a14c978af20f92624c5830af617e260dc20528592f4e14c8318970b16d42ed4b4f906a084a0cac39d073e0b7c15240f98c62468a045c3b52246195a043cc1b032a353465f8b851b02325c68785a300760e8c07c81fb169e15046bd826125ee1114675885d10ce1f2c624930500ee4e4c157814703da4ae45e98d5f02921e940458087239d3126026940f046231220cad165032932fe2a88cbf1a62153c69f4cbf832a03e496e940f00aa014c0258d81192e343c2d1947b20ee4c1442e885f106a1f0410c85dd064e08e465f547b8882024c84e52dd882a152c2a891978cc212326c0cc971a1e0fa46c08b85168a34c41f5823d00a536061f4854f0aa20fc41f6805328a634c264bc0f918e316a43aa40f981f20656a3e8c7081f33604a4082d71abe51fc8b28d4d074e51ec2d08093232e521464b92dd106203e414a85ad29060d0c0ca8c48a5bb0b5c01b85a125b9521604982d7006e45946a683a728f616840fd834f04ae09442fd858304ea3124a41880325b9520e2a78551009616e40298d3107f20f7a8cbcd0f2902360416b803722ca35342d08d7b088a465c1de490d8b4224349f95481a8fe281c5e9547f99d609846bd547d84ba35ea6afc0dd01b6357aa3dc6690cce357e64b90971abd51e6333849c86970c9c14586c70e1e0d2c488930e869720fc426834aa8ef060ca3ac1f5036151ce05b91ce8d431abc350858ca8df0e843218786a8a716fc1ef418b831651ba54bc03d28a527de4fb8329152d10d638f858d086a147aa38c18d0e4e0d9aa37c187005910c621885188fd30ca43f4517f831a45fa38fc71f0e461632a36c5a10e760b4c9f94b2f8a9215142a184db165d51ae43f88c10a7151a6a2b8c18a55b101495654678a9215140468607085551961c18cbca8c7457c61a51e5a8964794a26546189522dfaa2fc095213951761308cd4a8b700fc0b38080a8b30f347be8932a8af0b5c9684b098a92151c2a18b0909d62cb2346c68d10052ef65de88e4a8ab199c2a28547092d314e2a285470cce51346298496a89b15142a1944ca8a70254016545181222804459544f812600b2a26c7370a6d512e2a485450bfe108a1e6c5490a8e0f32a24c039076e43e687c921b8a8a151c06e8498a3cb421445d44298bfe10a269bc5b5009a217469b88352435131e9a291e5098d09ce05f8272a88f0e7c3688786975b027c5d6406780ce5122a22c3890afd4cfe00c802701514186830822a9c9f) (ReplayFast.packedGroup 6 0x3b1c12e8faaa8833bdc1618ec6a5171254945543d818e00b2a1cc183228522c60bb81eb11614ade95b83d0a85f037424e542d86620cdc9414a6994a229bc5398a6901f229d2a0ecadf14be2a6407c8ae6815b0244056512f83d6522284fc77d0ede1c22066c0b9025e01cc89780cc8bd714bca5445e183da01cc84f85ea8bbf17842b285dea7a7170ca17539387aa4e168448bfea1e708c41414d3f86fa43ca00dc01b1a7d1a8600d86a0952f006c54b4435803610d238fc01b0e3d062e00d818aa6f7006ca1e51d38036474a2f1c01b0bc5179600d85e4a6db006ca1c4115803604528c3c01b230d283600d8a0ca6bf006c9af402180360082920c01b24814dae00d937aa69b006c9c24c4180363102986c01b26d933be00d8ceea4d7006c93551a9803646a285ec01b217943be00d90eea127006c84951ef803647ba88ac01b2229437600d90dca19b006c86640af803602ba83dc01b20f541e600d9078a0fb006c83e402d803600b22c6c01b0b1949a62eb9268a5ef1acc17a48df83aa237a4a1c1eb1285162e0f5858a8e8b0ddc3a252dd86da52828f6c7912725445e38d874ca11f03149b5437f84f20dfa7b9c5970fc52f4e09d8bd29347024c90b49a187ea51f20cac0e7032925ae00d826b1296445a4aec3992619250e3c791ec926700ec499437f8c16423a0cec37f033924be94a892e840b166c3124019840a252c00c824512ba4a4c3308f77267e120c240847708b2161c7b88f7307d6250c4d194af1341257600c836f12ba504c4b552c98c42429a827d3030652413c46652a98f36430a949c94b24a309ac143496ba67e0814928894b003209141358287090211dc33084590b0e3ddc7b88f7307d625aa00cc01912c9009e06d82bf11010066103820506c606040138019014949464ce8207040a0e04928888f12a149ce385870d0e1e4e028ffc20704060ce446c514383e650724c9cf271d4609747a1494b9326252c4c54ed39c5a0ad47694c1b8b9e09024abc6b92889252e4ab8c1b13260a14246893d12f6252ca6192bd1331252e279894aa0db51041c5499392ae47fc24184ef127a49cc4c98c1b12f602e4316894b03da01cc83687cd0faa223448091430bd626042728998a4e747fc23f896aa4cb1ddc3a95251933a0ddc4b2524583b20a0a8ffc95709d60a142448c1b8192191460d51e388ee0a1a8f0c483050d3e9e8118ef105823e9a8dbc78d0c3e1d023a2c78d0e8946d608e82f49bf706346fd51638c7e0a0a897c3c7111a229423287652591413e363812d0fce210c48a8151269a1bac07b9244a08719149c8485382f21c541a682671046214a81ec4cb13b9404e1b383631fc7183c5dd4b638de61bec3c34b19812a45e22b5c56b16c528766438a1d00b2015c4984a3b963228ec2968b0e9fa72774a4d916e9d730e1c0d84e3b8b6a165c2ee4e0f8d9e1732701c1eb03d227126fdc207040a1c9c1b54de583d614c49e44de19bc237ac1f790029bc30fb41f58df49b8b167c1dd4d37870e46da622c3ef1fa52e866f083eb1bc92e461f683f11fc523566e28de6904b209446a45f38f3a17cc384499f87e23e124cdc79d050d265e46788fd1879263e368831e86e300d41b84987988a404c802844320411f163e28076929f1e444a7498389a61b724bfc1f123c24d6a4bbd21f0aad25ce6fd8e0307d6383a4b7c0fb1741258e1c3896292cf164c8f1881a92c71e648db495f9c3638ec1608e4892b3110c82840cd8f9a03324a9c38323f9253e2eb87e892830f1c8c248df83ae1e1a1c7c03b0b46110c1c7821091b31b4418d4895906a00aa447c18106c52166a60943690330044441842a8ff70aa417d82188b171e3c8974559852e0c6c18c877525b9117669b8d388757166c97b4371a52601da069c503255100ae2dc93d280531dd43a740238a46223a00dc0d3050e0eac4cf8023003600ac014845d12e61e644a094b50906261c4c7847703e225fc2ac895302ee149c5c8836d0ea615fc38e86b912ce0dc44af455992820eac4cf80d312b200a42c5825521ee52bc122896688bb110482143ad83e203421d5c45d0756263c1d689530a4a531a22ec3ab131e1e3c0698959128202dc1d8c1f1075f487c2ac43ab8756120c4cb878d0762034c4ac89410c3e46d21d5c977075a254c1d789970c3a0eaa1d7d03d08fa25fa1d5c3ad12a652c44c3852901a625641d7904f083225fc23e8479132e25044b7878d24e60eaca5c43b189de253c0f68940875b49940698959073650b446c899b10321e2c75c94b3131e0eb41d888e1109e49421d8c54929750eb6a59898f075a079c4a783b109ce260a1d8c3ad036a531446c899b0f1650b475c80d312b20e6c932881907620ebc4b3917f130e151446e88a72966263c9a594bc875b531493283b1075e259c8bf89870a5a05dc46c899b0f1620640698959073650b475c854511be21642869163112a1da4a59898f23fe1fec1d6845d13050eb61d683b1123e139c4b1812d129d5316a1694b3131e52ee23a897ea4cb0ebc1d8870f24c952cea168eb911b2266c3c5881901a625641cd83af0762150c0f585330ab2232446888df24e2499275cc0d312b218bc318899708ee25fa46cd1ff09da263c3c78eb9130e137c4c180d312b20e6c46c812f09ea253a8ffc0d312b202dc4a04eb989be260c276898f0a66)) (q (ReplayFast.packedGroup 6 0x12cc17685970096014421b844103c20ed442f87c1068907862a580510a9e03a438084ff02de051c17681e1006e165c2b8804b16ea013403b87cb11d60d162ed864916450bb60f080e900a2152c2a7877f0aa21c0427f814702de45341768bcd16ea0b8433d83ef1a020f8400f8c9d05510bb62cb8571009610dc220854f0aa20fac99d829507e221741578b7916d220d41f0867b008e007c3fd41e18b9e2cfc074405181d21c0402841d78b2a4c62028c23b0f060784176805103fa03a419181cf03ae06c416c8053009610dc1df83e90d121de43b8875309024fdc3368541068a1de43b88753039e075c0d8804b086e0fa4220854b0a9e15341da92d710be19bc16887c11a2e338c67a85db0c3e13cc4eb8bc701f633742818a448a831de43b88753086e11042a5854f0a8215342a88b4718062ff439a8c2907460ed439e869310ba29245208a3f148a293452588030f2a2d34362862d0e2228523c1c4b701d10bb611d8053086e0efc1f480e9055e0bb417082d9166210dc2208c0317ea1cd42ca83b500721fb20f0c23b086e0efc07481dd0efe0bac24084f306820bec1908bf1050e1e0c0f08dab05052fc62a6854f1a2e014c0258051086e11043c181e103220a1c1358283042a45941a7881505ce0e343ef88c305b21cac8c18d050a792f36601914d19150ede01c810721d60eda5d2c5e90b192cc621b83bf01d20abc1758b31068b0d1466b4b31886e11046ab499d8a9a153c4ce8d1716622f32569c429001e51e2512c5a105824fd23d8c6670cd2463460a46938bfe1804607916517e103a611d843700a62d9c074869301ee00dc22c8437088212ec84b899d052a082c6908d1b1916202c39b86690f611a4e02980e916ce1de43b882d90d26289467d874d174928960298b6701d21a4c16c8043086e1de43b8874d174a33d4512845919ad289639b843708824cec14a8863055e0b044608c8502d212b46a18ce304ba064462f853d22ca2b4a349c43708b21a4c1308d928d2710dc22082d3052a0d161308d1a852b4cec8ca8b9881d301440fe805316ce012c21b8441185e478460183a3052a0b640748345035e2ff439d8c2904be2fc48b28c0f0bfe200c42e88ed120a0ed431285d70d250d16029805123c20a5416c81fd16ce012c3bc8771068a469c5fe4345985e34cc3bc877106da1d441a240e98cca199c0748c14868b010c60183a3185e47fc60a8169068a2fd416f8d42868b199c5fe87790a96075c2a68289057a0d9c9f98a25120a0d144018bf10bf630d28ffcbfd0ef2152c0eb854d212e03a45fa83670b12289461a834517e134ce395873b1a662ff214acc03185e2d9c21b844101ee12ec8c1909710ba219c4318bf5133a20c43f088f301b619a442d82950d36064439a83432539478622c8436a34f1d34699518da12e2fd28c1c5950072426a862cb691a72322a527c9070072293a725c41109fd37ee1f892609adf0fac96b4d579732168c8ca933a9a0b342c2818d049a53014c22e940e90931e444244d1d817218b48c14ad38a063372249c407097510de2a5843715aa153421b84930a0f4ec45144493886e153468884931a5210dc6ab850714232b644f8832b14e1124e0e781d70926284468e45078ef21dc49c34493886e29c421b854d1a221de43b887530a0e124c21b854f0efe15341b6838715a22b4c56c8aab0d5a17cc19c924b1525141e6948493086e15345698285086e295c4f881ef073610dc3c985511ade1b140978acf137a02fc3188507241935be2a78ad09aaf1de43b8934080b7013402d4d2989e6152c2a884869a3b10dc2a68d1195b614945694be5825e49725d5c1ef0656215a598cd6f05ae30524cec99d17ca2e741608baa933b2cc465082bf185d26660cb8ce28927152c2a8848a886f15342a8899d086e34446ab84931331344622384430926346a65bc0131a212d9e2c98597185d269684b8c8a933b1e0c3bc8d290c26262c4cc8d570886346a4ccc449088e34124c5c0450cd52216356910e8a1f0c7c19083330555112e0bb84190896221444688af08c61d8c28740cd83da03324c2c5230ab5260665b89d492f71b2c68e4965a7560b5c9d149618d621a8c2c64955835a20424a8c1ed24762d9c068494781ce52424a2c59f08921cdc93f83bc927b0ab415482dd197924e631181f126711d6699f929308ee1d623fac2d71c951da63e08abb0c330bec2ee861900ed1d6649e87590ed247844c5895103e2252c3fa91b10fa6233c90a899d12ca1c749c0419f8fe2067a3fac1f100320db44a587f523611d664aa876923c200641b6894b127225144a381eb02ea09146c4882d1052234442791a70eb215724aac76923c2252c4b089a512aa09140f48d89231a46c24b0c97b12960914a574769a3c224f43b4801906da252c4bd899d070e259412294111b12105c41491ab109e48944c2476992961da44c585430f1e25ec93989610c6226023b4c98b03e225ec3b489651bf62614a6092568ed31da486289988ed3252c31892730f1e150c1cd86c70ed220bc9ec50c586861cac00c8207071a048419e92f69303252c1cd8207040643248ff898113321b14862935aa3c3252c13591e1267d33660328cd8a83714b4a0d547d8d5a1e5c88b50b78a5e156a75cc1811d713eae21e860d0ea51ffe02790b68d831b043ff4f5d9eba) (q (ReplayFast.packedGroup 6 0x33641f141dd8b7e4ab20e7d48322bd041633d8b8c8117003484c4087806620ea02dc59f0e69014e019861480a3009412b404b802647e2008c087002212dc02d401180b6073c3bc8011028e014c21b84410a96153c5b384b5095a13fc1f481dd00a2012c6018c15185e199c045404b80a2077400881470a96016c0e7854f09fe0fa425684b50ef2014c5b3804b086e110414a8d211a161b94333810480a3077402d84b50ef2014c5b38051086e11045fc82951955077602d8011028e014415781dd17f2334416082d31902251c65241dd8022051c2a5805b039e153c27f83e9096a1de40298b67009610dc220832b0bba23a43ef83b518060b3469041058bba1de40298b67086e110447488e70fbe23cc1da86571a41016e0088147020a1fec84b84910ef21dfc02887710e12016c02984370882267417a8b6714fa1b9461784a9052a3482082c0110ef20b6402d814d028e014c025854b0a9e15442598105064a0ca40ee8bd9048e300c2cb80370fc646e440383e90f8213fc2ec86492579091e3bc8053086e11042ca9183052a217c6b88c0883bb1de4029843708822dd45af859505290416259805b0ef2014ca07801105b2053421b8441020a460c42e8867106a203c0158f7318122f645af410598062dd42cb87e317b2201444a8d0080b710dc220877905b2014c02891e11956460c433880f007200440a3805b0ff6334484b83451901016e21b84410ef20b64029805123c232ac2ca81dd0efe503c106831f17f20a54157866f057e320433d82a7069e332c12e8c5a8023041425980510a820efc3bc8053020a503c258914d190203dc2cb854d0a9e345c65d80dd250a19bc3bf81dd041a0c7c33d82af054e0d3c62d83a9006e016c5b781fb086e1104655933b17b221744338cb1106a01545ff8247002112c62a080510efe07743bc8105281e083418f8053077e165c0fd804b086e110416c84b9096241ac6558cbb19020e8c99d838f0ce621743ab8cb48a831de40828b3f00a21dfc0ee8779020a503c106831f00a60efc2cb87e305964a1440680d70cbe19e458185710cf61a4a082c77900a60efc2cb843708824784082854101ee0b2c8a684bb052a26922a0c105077e016c3bc82d90a820abc16682c505662e5c650871119f515063bc8053077e04148f0877f00a21dc43848597086e11042a5854d052a34843728a7d023a04844ed8a0f0a4e284a082d1e10ef2014c1df859700b6014421b844119562dbc668803b2676219c407810505b215049678c808a8310dc220877900a6165c0288cab2676218c4798cd10a9e153468b8cbb02ce51b4652850985c6251a082c43708821de402983bf0b2e01448f08cab2676219c3f0803b01ee041425d909719010efe1df91e118050efe02d877900a610dc2208595077e00e45af85410a122d1460483eb076a448c3c145098ef2014c2ca843708820fa428445418ef22cfa284c50907690efe3bc80530b2a016c21b84412136218c47983bf16be2d1460483eb0f06503c25b85408f0701445fc877900a61dc42a5877f0a9a1c2461786e50f622c4458b852520cd041602880db020a0ad41618cd08e6b0b0c89043bf87d21de40298595086e110484d850901ee0efc2a0c05117f2016c5af877900a6165421b84412136217c3e088670fc2217441a804b0bba1b945ec8c2f181212ac01583270a8114260288bf907d2217c3e0877900a6165402582d90bba1b9439a43bf80a22fe443188f30ef2014ca078c2f0dca1ec43c1405b886e1f1c1df805b180600d4475405b8ef21f7421b87c7077e0fa402d82d9006623ac284804d24c612dc69045098a12503c02792631a4123ae3bc80530fba1f1c1f4804b086e110469489171aca498443386e511d51f7621b87c7077e0fa43bc805300a211043ee8caa8f8f1de402d82d900a6014421b8441096a1f1c65583f10fbb245c01a926110ce1f7461b47c78ef2016c16c854b039e153c27f811d096a12dc029804b086e11043e389990dca0b346b28c0293331de402d82d9096a12dc0298437088234841f88917006a498443388eb964e1f763e58b7a8f8f1de40298a7d0dca3484617840f87e24b5a0e7c77900a21dc43bf84b70e11016e3bc80510ee21dfc07b88eb1332016c0e784ab0e11016e07b88eb1332425c3bc805300a210dc1f483bf00b632ac640859501b6443415f8bf880b710dc1df83e901ee23ac4cc9097006201ac3bc80530882016c3e387cb0fba219c86280db056a041202dc03100ee103c02d41cf81ee073c0ee806b00a205c42a5854f09fd26660e781dd00d601440b88779086e11043fd8cbb1a5212cc68548eb81ee073c0ee806b00a205c424887fb00a21de4a07820d04811fee3bc8051086e1dc42a5854f0efe1c2492984fe8fdb00cc4864783978230a23bcc54b0aa210448cb4735896e30ba388c167128d1a4e8d680d716060b94154466f8cde1a4c5d882c517691a4e16582d1194919be5fc8b9d058e2ff22b8d1ad020603744cc4541982a4c245ce4345a59e2fe2176c5a305960a520f0c32515310146116805081d348e421f40518a96153c074805103c21c0465641e183c22d7c5f6805101d210dc220854b0a9e12cc38084ff1806051c1768dfb00a50bb66018bed16be10dc22082ed18120fb493042ed8a9e1544a2941e183c208ec02941e181d2) (ReplayFast.packedGroup 6 0x2b345728a9f15da03e453146d78dae1732906c39d03c53dde3568f0a8d2b1a54130869504ba3dda6e7cdcf1b753a0e0d78e8307254806032813907cd3cbe7978eaa9e4f480412e82611e4d373e9068dce9ec73d8c76b825d1f9d48e61c88393052e0daa918c457218d48b601d948a9b8f371c6d4825f1b5d371e12e82611b8d48962fd862495170b945454e8385c63a0a906c25b1bed480674f825f1d453db67b6825b1f9d3cbe797825b1e8547fe3958624a35b183c1294a35a35a288c1bb8a349e7b013c0268f3ca3f3183c1df4bb580222ed40f151efa00a37dc1f89024a3d70f7c1f0857925bd478600e8beea35b0e041ba8ab6a3532b341bb8aa8a34f1e643a75197a5e627ba8cac6750cfe0bda8c6c37b06fa28d28c5c29f0719345e4f88ad924322b42550c9f11a2e2a828bec7790dc5459604d92e0a29b0ba495c512b869e448e1538589186934c633a8d30a243184c2c65061872641841c8511b8136095a377c7910ddd44362cf85a327ca3c92881c5a50e921dfa86ec09508e143162e08756815b010c0564109829a0422860c297072142f636d89988e431c84392801aa1731c6c1c8454d986615326c9c39d077e15046c94113822600b27d9c7751f65425e7ee8de707da3f92833cb8d24f5418616e836aa07b14cc9e6502d93d627d44ef80f913e53ff688d87090da208aa7fdc615094d3ece3098cfa9b7b4a8425d4ce38e4e36f252dc1ad19c5294e529917d14b53e6e18582a89977007465d4f7b834e1de441d8edb802602a2741c36b072139fe29784509cef29e43488af89c0f2b345378691159537ee00883e49b9713c427983409b4333ec1df4d9f9dce3b141618e1e99af3b9466b8e62889714ac22541e194f207844fc4d97867604326c9c7210b191b4e36986d70b192d365a68af89af73ecc15f8e7e986f30dc5804d718ac207e26b0cd9700ed327654c8c9d15f13536563807313f1350e0f789a69a67158426d8cb49a6319f425d4d2984ae34862c18cd29a373a6473f83f11b45345e1948a929a170d540d383909a0b24c41f14d019a0239f46d083ed1d05340668083f107d6367a680cd9d07de39da67dc6d90daa163267bce131b9a09746dc4cf584ae16241564ce39a0e02a40a2877899bb18341df4cd985d60e4a66bc2bf1f41334e2c486dc8dfb1bd437e83be99a33b6477183eb1db5332e687817b07e22fca65dc025028932d60f187dd028a185425d4cb186aa0e2a269c4d3028932b63e3834119571be438283be994f133c1df4ca595220c9c5654ca1a212219264ec32913f104360e581d9021a05c2525c0651495322e04b80ca990b4c9427f4c83a0fa339a640c3dd09fd267e991902d1bfe0fac70241659ef605944cf8dca82cb0fac1f68dcc82b7056c0b281e297fb37845fe8ffa98df26e41bb89ca98d317340574c5f8126524a62dc091014930de54f832913fd30be6698916985308340ef81e320f61d5a5f6c1d317da472a60ac1d3039606c25e3c7750ed61c225b8cbc7144d172626985c9062e051427e86dc8f87116c3d345658f8615945b84c0f83f2078a604c2cb2509300e02284590cd519de06e867697fb402c1f88dec97f30b5c96b4bf59fa20b5c72c4bf18b662ec25f6c03d039603144b581b1021622ca5ecc03d1166472c5e6d0790ff5159e6bd931084233acc7788eed1d8e3bbc0698567042115be018856e978f0e045664bb589a20f825d8c59518dd2e9e77983f11b5d2e7622c886a972f0b5c4864b8d82ba05ac0f14b79859e3bda5bbc77901512dd68e981e296df039c0164b6983a6076407a4b6788be0a9c09d8b4696c702bc3a64b5f8d6648025a6c32715312a6e54d89fa968f263c18f85bd0bf114162d08504968b199c93c4b3f8cfe0aa221fc60d087d2cc61b0825695a71c6c0c748d7926a457c68b45778b3217fc1d385030cce235c2bb887d10662b4a593c25d1db528e6299852514712c8e0c481850059292e26b91ea82c3010c0ab81610ef2292c05381a30bb12c5e0e5918a82373ff41b24115874204e40f98115113e05c403e91d2821b043408d896a96235084a208e20960b0c947cd433386664f12218c49f08612c0e1a7893494971d643bc80432352029a524c3bf00225022522c5a3267529064b58282947f09d4a414a1d87fa40f250ac06300be078a509c04f07de05340188076941f167c895429385860a4a42dc85b21d63712500c1a303c5034e22180d293b733dc1608c82934b026c0f1499d9c0e2c143118b1a93330cc49204011802233624a3c011285924c600893d2925f004450e490f80222d8a475c0112885239e0089494907700449b447fb8022529a3eec0111a611ed600887b48f8f00445d347bb802235323d8c01116ed1eae008946e8f0f0044a284783802231a23bfc01124dd045600881148ef300449c7467d802219f233ac0110ce91dc600894308eaf004483047358022511a388c01114011b960088d608cb7004432d46938022329a33fc0110cfd001e00880068cf30044916466f802242f230ac0112461177600891ee8627004418945d9802243022b8c01112611546008890e8a9f0044881454d802243722a5c011125d150600890b8896300443dd443780221eaa038c01100e10efe008878683c700440f14345802219f495a42d987121ae49c142958022068c94142478022)))) (q (q (ReplayFast.packedGroup 6 0x239e65d88e6a87b00d401c8d949287250c5664ffb83a6071c26e8ffa8047008c5384943958e250c513531993c22f9453a430f942a0c3c98c4d819b02122a1afc30b061a0d7c46f81e286f32b345548379144d3ea67d490189ad7030ca1e4b359ad60bda552c76f0b9900a63b680288d972a9455386cb16691b5e1ed86d693b7276c5fd54ed90ae29d2512c8f31449250e4a18aa8a40b3ba47d282c1200d41c690290710d071a0c915435f83c60d7c9e654eba0f60c82a74c2a71621539e67585a10b2e40e227bc4f709ca0f827d4d0111f52400c1c78ef2a9cb37cc80083f1203d51ce0c1851a9f4f0f6424542b985723e9a844c39b28e5129631684a49d673bb496c8eb29d9f422401542b99d9e3c7c15c8fc08da71dd43be87810da503be07782a8a9c7046488054e18c1a431a823ca5114c20cac4ef502f83522dda569c01f15a503f607e9047205e0fbc81c4b3181362cc2028c60f06ba01443d854df871244124acc95920b54f6e9ed8a28a9bb32f4a6dc7a722bd463613587ac9947463465154d9896e15faa6bc08f08e153565a68a78a9a711bc12354d18c461a6aa67c0af0e9d533683c9100994b329453749a5812e2692086c10d05052d4e5a98808988b1de48fa4ba181ce1e0a204c3df07c2160c2044b91988a2e445d054cb8e6e0812a64c4df07c1531e4cf816504ba1bc2a62ca6f13de0c9454853018e92243a52dc0ab0152007452d4885910a1c22868c07303e243449804b1988aa2c627fac2852905373e7fa8ff90e763fca367c35d29411b3636786cc9b8f371c6e754bd8f1e46029e0c45519ba42fa0a0c141278152ee26f94b99a62480a86ec08f21b952d63c78c36840b08141de53c1818e4f029c2d3850f5d47e694a91f91869288651089d5065228ca9ded3bd159531167ed8c451bbd5006a008ff6a8330e0461b508d94f227e41958af89fd348ac65e94189fab17346c94aad86ee2ab25d8cbb11faa11247f44fed8222068c008802c97633f747f984431fd915ae1dc856b176108168468204967314b459c5431a7c23f727b6cf6d28623d8aa59c2611fb952c63308240a95327fc1bb89eca4c3498417c54a798ce4dda7ecc6a50d6a16327eacfd9088e3f52941d1d3107537a66f482d71b310d963ac839d1b261dd4941867f06c926064c089fea943183c394545380ce514aa4ac62310a55226322848aa8f3292c238546f933e09845fe46cd8eea1b34941546d82ca09744cf424f849e0a0aa15c6450e260324a155453a64a0f7c67385c7063d511e32294468523036c1484edb87ca007476d5451a23a02ac23b83e2a88f03241414edb87be0f9423b8edaa88711540545441877e24c436e543399f60c6aa18c25f04c23ac2a16c5950b363fdaa10c61f14313db67b68ee4a83b06bc0554e159c2a2b5aa08c0eb05591a7698e8c348d2f1a742b486968fb71f6c0815087a47e421c61c540f8c3e1e34a0d41138246044a9facc39236702e48d94fa19ff23b9416b82c11cc64b1c7d053f381264f9613c9388a27344e42ad49cf8a5a273a9e9c61f0ca12fd65fa8ed6a79b03ac1554ffb9ff612ea9daca33156a0de45804eaf857e3e924afc95f1d5e0afc16b8f60a3db24548f653aba7560f929d8cacd158e149456252dd807a08bc5204ec9986631a21abc35707190d46185835103c50af615e82d305723ed215ecf03057a3b22588d2dd16214ebe9b48ef2a75743a449853a38c8a4eba3fcc78b0ff1142e0bb850aa24f06b40d381e29f671df47d94d878af2449a075c0eb1b0d4e3e0cb938e9f3f18dc2e64ec38e3a1b92757ceaf1d853b8e7308ee3057e3e7a766ce271e260b0c766520da75219ec077c0ef01d64834153539199ba10f29c7c73d0a7933763048cdca57f4afc21e518da31a0e0453f52db88ce4b6c8df4da1873e36829c3d391087610e439186fca1830be486082f4a7031df43bb868718814dce2c284a6a6d34da416882b91ca54da67d482bf1ce14d067af82bf1c894cfe7878fbb057e3a2a2e4c0630b914b3601992cc99070b343f648b18a4e22c2287c1370a1d24be209892e8f0f023c3c345878b0e320a42dc03910b543ce32290f2a4d31e4493452578d06495a218c72308612c7e33d8b1e866704dc199508f826a423a929c68324a5153e106854ea67707cca194819874e20623c3c01d0f0d4ce616882d31cc94c8e8e991caa633032c0f14e359c6a0afc79952838eb24a0a767c2d3057a3b3a984d3b70f1e2c0297bc31d26e641ea970c9ef01f6289a8c3c793160139de73b8afa9fe34dcc8c3402394a229b453b8a79004629ca7f0cfd91fc20fb46f14d6f9dc23f647f08d6f1fe13fa62228fe89b0f03bc0f14189804a06246c352df8f3a1c22967d41d158d4ad63c586910dd14a769da8a7ca52f1ad488a52939b7a0bda941d11522414386297878f21c21552933c78f24cd49e61f791848da71b4c1df506d870a1c74836494386f2250a939c197110149be3cc8752a4c71bc468082d117f9498617a83850559495e1a982a6a34f13fc256891ea0db1ae48d34dfba0da0e4a589c2e30631153e0ef854e947b160c2c486dd0a8128ee4988dfa947328ec51c8a3d0a4e2c4a0c5c18b0a35328e8c68a1e98b30dd450f4bf79946316412d8bf6a4a70d7c07782aca4970e7c83d802d03c603bc19052418f161b1405f9296a477) (ReplayFast.packedGroup 6 0x22645268803170e50bc20f80bb08c54efe0ec947886f30de451c94fea76b489c36e53b38efa526c2384ff383e241d21afc1d303023fca077c35f01dd4e6611d9398a42742cc92d9212a75f12ec0d8838712694e963228286a73b10648a85399846252c28a7c8cf037e453a67ec0b70c5e17824a0ccfd128148fe3c6861d247d4da61d687d3119e4d6a98cc30b01dd4b3690b951ea51b1ae488b526583f21f723b7c76f24c9326e4f38c9aa4ff41fc06743ff8b7e0ffca3d52058892355a8f5c3bf061a23aa761c58d1d8630d28ddc2c32375419626890649303015c065484597fa4ecc9da8981277e2112827c0310fb5401e1cc8a909c2b1e4c8274c5783d2066a57fce150c462bfa543c4d109fd2a0e6fc900707e2409a4f1c9e3150e2a249ce8c571505291e5239492a2230954128860f251944363078254a1b70abc6ab50d78eca3bea1e1c5a70785325e64b83c2a11353ec774506996020e045194f919f22416a832c06502892bfe3108afea07b136c8f54b2b86162caa65fd0c902862cae5ea81e2839f073c6714b29997e2cac30f8b2891af12ec26588d68d9f19fc36783be9d931d348878ec8843316d410c454d9866383c2a64ff3a2360a0a46fc93107c91bbe00c85ab299d145e88886ee813b11a404e851711bd0d8646f836123f13dfe88690d694cf299c4444efd9dfa09747bf4f699ed23b8412e8ff29f233c6c12e8f908877027421d5013841a077ca1291090ead145e28b843c99eb026c075835b19e92f5604d835b17aa4f3226cc6d309b13f568e194990afd3e0e12d82611f053abe7578ee89e170dec5134c59a6d2523c9d74a2393ba0a0ca23939a81e3167c93f40e981e203a228aca2318b103a604e851501d134862708cc09a1f12d40b84c9b93ba09025d0c7231e42166479147238b2e164c2c88f248a33496c87a82570e461462555c695204928f61c9838b0e3a3c2a516d3a51465141e2a985070a6228b22fad03d03da27120bfc17f20d234849c8417b8afe0e2c38e874c815b05ec51e84f3015a15fc2408210815b05ec056819507fa17d427884f3147a1d646e59065061a198c32e8ba10b563f52056c48102f613cc51e80ad042306bca5340ad890211ec2fa817b095a13ac27884f309ba03dc51e864906460fa41428d0f05720af405680430cd602a480980952a3a3ea44c38211245a2aaa2b3d48b1f5105ee2408485147a0fa426e84f309e2104c20883fd1b96198c32e822d073e05ec68394b882f716ac1cf86490eb24b1c186817b14fa326c2b34345868a4d6425350618eb241ec1878320a07b350c4fc4ffb8f1e1572292c9c3138a14944e54f71a07a4e62634c25d1ee12cd60f69088947b0cec3ac841107fa16ac331865d147a08b43a6910f18d128f632e86630902104459a85ab05d20b7426e847b0eb20cc4142822d147a06b46838cb7041e05147bd4a3d87fa104427884dd090211ec1c88d71073a28f425d8d310b1a17343ba8ffb29b6338a7fdc4dd068a3fec86d9060966b120459a812101552cd619884dd090211ec17b86630cba341c10787b129ba2cd2744c449088a3a2215ec2bd240940be1c694e89a23344429792cc9a8707c46a140f58eb200b407a80a4967f53e459f4d0f94fa4edc98c8a7899d702ac021902e8acf542453c417b99d62fcc6498d0f0ace05eaa94c08f0195546ea8d84ba8f571b643d55241861a42d2555cadb15a22b3c5558ad914ae1c3c9204b2d8a86151c2a48b2ca5bf153c1154aa58eda2a9296dcaef0a522b52966cd110a462bd22f4c5e914f14b1e1df85cd0e3d4ade9b692de96d30a0c5b48a40945b28bc2918a2c81eb474c07a4577888e15da54aca9515c50a560ea82949a3b1e3468e4a97a5662a5a7f4c7a71fd1440e20092da8daf168496646418c821b5a127c0c1049d43ce06490f28503182c1404b6f840e2dba5b3c67b16cd2f663ac8bd8874b0e9495b4fab8e96440a614c20318510a560e38294928f0e7c4a34b39812a3eaa526c6290c56200a523d3e500a1290e59c8a47149a1494521524596f24b1c831429b853633ec18f90ef24894e7e9cf855c94470dec1b78a22aa4f4ac40ec9226a7bb104c9ee5525843a2902a91c22d2a43511c143551fa7ca0efaa8ec36f06fa2ada08fc11f022200b259ec5d326ed2ce659c85330a4e2cf29bdd37b050d546e0d8817d0306129aa8cc0e7258e1a0c15255178e260a1a26bc4d703c5545668380ab21ee0ab2028c051077d1d463cd8750aa270ff43895511843a0a1a62ccc5914d90a0614090daaa1f09fc143550d94820a1aa85c337284954264f08b3314e94ce65998ad097eb08749924b7997ea542499c8b791c414ce616482c71c5d2fd65fa8c41a6723b9c16a8e1e8da71db436945e983e226ca1ecccfb0b1a31042f4822507b217329b3c1f126cd542616582c5059a39d2a83c77d14815416112831eaa0703ac1525501845a0c82a73ce6f1de20b5c81150098abe1e8a800d009203e0fac8004ceba9ce33ac78185931dfd46966ab91a4a9ff40046ab8ef0a9fb0c341a983bea9f7399c16b9006a9f30e741524c67918214fa54bc75918ce2a5a27bc01109ed375e1f58dd6a9ef1f8408154f589b6480a925c02124953fb60d48feca9e7018406547db8fb601daa78c76322752ce659c8b40a9df07ac2ae504f83de413a329c7910ca5)) (q (ReplayFast.packedGroup 6 0xffe76a832d1f6a00ec7e3859d021620343ef83bb07e20fb47e283ff1f7121ee76a8fc70cd63bf230cc4411489042e0858fc51daa0b6c7da85a314263eb47e3825d1ec2024c3718e570fc608ec7d1410b9daa0cb47da8b99055e186443d810b1bb5284e76a82611f8d042e0858fc108923f1a43dc239007a0abc76a8c9f1f46418c7b991251cae4ae4371808f0e21186676a83e907d60fc47dc8ddb00ba22cc6c0816f1ee63e8a085ced50076165c1dc885f0f82219c3e5885d106a042c79b85b5009a117455d86191f450cb676a8c031d99042e08582751ec2284c76a420387fa5212085c32d021608b4179410b82160cb41018e891f5a2cf472b887b032e3f02744c2af167a2c42101c32d040608b4831420383223b541968fad10f6068c62f820290f708bc6ed82311f8a395c43d814d045a3e8a085c32d04623f140a3810b1cae2c4479481911d1221ee76a887b25a13ca6196810b162208c47e28ed5015611041178ddb25a220343ef8d391f6a01144088ecc9dfb09747b0410b865a3eb476a810b2216080e12d8f608217042c0218203193e07cc0d18a15005a023c0ad410b8216174a196ced5065a06bc8858ecd9ec2284e12e8fc6865b08b47d1822f1bb608c47e28ed51cae3dcc165814d101a202c3e4884b14263ee495d82fb06593a261178dda90f721ec08142958096015c0098295035217626c0cc871cad339e22b886a82c706b4a69912682b345340d7816302b2311259ac455255d2c2622a80aa917b3604247475585a22202376c0af22411a0637693028bc703441d685f484e7042c8c4424789da13bc139879b0d021d3412387590bc608b4a22823928f6120c8f887171cf61c6c8878e89090a11f41a083212192049c673875513de2c244dd8ac5155229540bc8b348eab3b2c4f08a7314ea03344d942738ac251ec123848323e21a042bf94450f361d3438b8e7b1a0e11f43bd910f0e364f0474484850c92064465b81a716d220ec0ec8bb529ea1d54206804509b613bc2c78a5b0636083445e8a11277a3b2c8238a7304e6106453b48bd8f361d348d688bd1d9a2354a0083ef164f3d9c5938fe49d9b3da45378cd712be324e223825d1d9922f62a9872b14e250047b48c931d9614fc98887c1117913de27b89868d03091c242848309b61ae4277868114223a2455f8d07096647c423e8cb7251e533c45983e11dfa0d043308b908d03091c23e84830956313486786b909de341c2598e8923e24a3ca678efd06821a0277ec24708fa120ca3d84ab189a433c35a875926be1ae48f8879b1f660efc3a480af1f2608947ea4e89850a091a73dcd07055539e64de8a5715b22b5c67e89f09643288c3894247848e2c84a67947b0ac239e40d881d323861e6c12384790ede51dc23a8b3908e2136c1b08a23050d39e612393a5048e11e473c81a708ea341c3a48cb70ac21e6c1df8e7b09b613bc2558c4d2a2e430ca409127028a0c5ca904e7b899e28ea73cc247164211e43cd857f1866443c3a68387299e47e438d93c12a2e11bc89393150db20a1a590c47508f21e6c25980451866443c3a684db222e02a465b877b192e4f04a6b4247848e101c22c84888db30884141424789d6091a340c865176115363408e891cf6111c73c44f7903e3e0c180825b04c2110c7c443b58a8e15145904247848e1e6ca3d85610362470c1da84890ede0d840be80a32a190ed6244947b0ac206c400c80a323a6087e10f8286861f00841a04247848e15843cd8759061e1c0438386f90e9a1dec0d384f7045a4c1c2a6430f891213bc3ac8247071251ec2b08341073e1b6488781a701460284187907b07693b6677e903490933ca412e8f488db3091c3a486d90efa1224277838906820e7c3ac85610f36069c05180a116d20c3c524950f24951b6624484ef048e0e241a0839f0e921d641c3947b0f360efc8f586d9062212ac7ec84550c26028c050912701ea031494743b5a75e0c82187c21d061d091e12383890ac2069c1da8759091213bc05180a1298a4ef483d94b8876b21243a48191070e091ca6783b5034e2da424484550eb21a9435a8287048243bc11082750c263f62462c69f050d21260c88387048e533c1da879b110a1e6c3a687170e361c2c88781a7048e0e241c3836d28f6158426d8b0929ea12ec9d780ed063a2b045378acb15522a44564862d10911a7e13d8240876b13b43cd85530e563eac624910f0e9a3dfc61a871b27822ec47b4853f1182218c1da8ed91fba218c9218f64848f0e241c3947b0ac21e6c2a9872b032245540d394cf0d3e091c5b48b911fc2425c7d58c4925da443c3a68fdf186a1c6c9e08bb10a7e2314407850528f3097471e4b698ac217642e1c4ef1165091e0339453048e2ed400885850b86171c2df81d9011e51e41f0883b054e0904265803d16d13d9612e8f64a2ab069c24484ef071215843cd8455014602848aa869fa99e1d643cd869f0d571d3444287190e2e006a34fc75926021aac34f94a6a99f51ec10754b9873e1b449588cc5107545563ac8865073e41ec0f18759050e543c13b95270eea45547d954a7a1de0a1a653c713288e191465389dca1871e6ca4d90c3070e43d2a4dcbad08ea1302430c861213552660d7857ea91f54041a0491fa8a6247aa3dc1af29b151e690b8281077d50be50a8240949b037401885b31efa) (q (ReplayFast.packedGroup 6 0x13740ca80210122023c0ad8025003a010c055812524ca1204a88833127b906867cb825b1e41062e0508121035206bc0478759032a02b464f85ab057a122a041c04301c6006c0ca80210122023c0ad81a109fe020c0ac83230eb212b400e818b0126009449784b7096a0a04055812503f211042bf82af05be1de411d8363150e21141bc4281832a06a4090877902860d020d0c195010605640108091011e056c02180e30eb212b400e818b012624bc25b84b509b6157c2b08d330ef20c2c1b18281034204841238ed5275608ec5fe4281812606540ac80910ef20c2c1b1808f0086038c0d081210142091c76a8987157d06860218946810706540108091011e056c00e84b7096a020c0d7850901560684887829d09060a0214ec4b7010606bc0d08c33004202440ca808f02b6142495c89d906da010c0718759095a00740c58093003624bc25a80f709fe4e5c0fc8a3722fa049c5438471091a2cbc33094c7200e289c4dd91971572473c3f280b91405068604181af015606540108091011e056c284804301c61d64256801d0316024c00d892f096a0a7424184ff146e06bc05584772962019c241836d032a03dc0fc917d0cc2049ca6389ef1472289c8cb81a0853b06540108091011e056c04192b9035e142402180e3003a024c01284b7096a3a0c1c887750eee0a7415c8d3320ca303a15cd35713ba0c6a14ec471091a0a0669995110635020e0ca80210122023c0ad804301c612b4012801b125e12dc25a8281024a02ac0718091011e024c14e82f3055e3dfc055857f088202440478093003a020c6e3828704d60ae426d8d3314460bec14b821d146a53fc4c98f3d0426205441a9083100a0c3c019820a861f3bd477782ef0a0610a215cc02509fe12340fc8bf50e2641943bc429d890611dca5884ff03f22ed448f8285218a3db4a639196850306540108091011e056c049804301c6006c25a8121014205067b684f7142100860a091f5008602a423f8483032a1d6408f81a30352285425b86e30afe471c08c81211fda038c00d892f05020904143947f12d6008443292451b9e29f45448a8d13d226d44a78a6a8503010c054814123ea120c0ca8759023e3fb4071801b125e0a020a0c1950eb247d408f81a30352285408c812100863fb405480e3003624bc0a084812962469c1a041418086065449780e3003647d408c8759023e068c0d48a1502823fb49ee8281823204843ac937b061d050627f81410919038e04a94428037137c27684f109ea065449784b7096a12b43ac804305021bdc15c8661257a159c00d801d223a3fb4a8b401b8eb2010c0c589e708e21c4c3bb863d053a038c0a2802d014204949dd801a853b4dc461987770c4e11042e78759032a010c2b8802501421de409281e5055e006c3438509053a0de46e38659060253fa32cc9d700e61e0432c89a91356248c4d7478196764f7c4e846598a66273a2b3c759032a072c0ec808f018e047c62242b9832a33ac65b848f090e07644f3865908e10a0627a899b25722cf40d491c70346065449784b7096a1d6402185ab0fba0a0484f8bc7057220dc3098d6b0f010ae63ac8093285e00b2140c99b0fba12dc27a92b90afe12b459e94730352471c0d181950eb2010c37c87050572024c0168281148e0a1438992bc8503285409f94eb03c60a0436742b993361f7425684f5167a4ae40d491c70346137c27684f1032a24bc25b84b50eb2010c2b381d9011e25ac6b580cb19d64af450a84410c9251cc07b83392a323b3415c456793361f7425a84b70b5612b427a8b3d28e64ae40d491c70346137c27684f1032a24bc3ac804301ee078c4ed80a9005a41ec2208a152a323b3415e92bd0c920ae215ed38108e10ae6191857f1daa2ff44f189931b8e0ae415e80350acd276e0d48759032a028464f848f090e33bc23847dd89ea2cf40d481a309be13b42788195125e1d640218fed00222774a04808f01421f7445e83392961266e26f84ed09e213d40ca84b7096a010c0908c5b102247d488e808f0b56276c5e388371446266c46f49db866a499241bc759213e2f1c23886130f034adc95e4773827e0c623b4c79d1ff905468cc81508e9f2174433885f0e4720d43e58768873f3ecc8bd4395882212220cacc770cc212dc0ca87810e46077c1068241073e32341ca857d08b249221cfc4b705e60e7a391d295096e1dec3b981d50e9a3a0a1cfc167073d065694a8649096e1dec3b98195047205a48a6874f13b62fdc25a8b5b106e2e64391825b18e51c8e39181df0b6a201c3e085db07e2371a5fbcbfb19e2097462e49db873a54744ed439fa52a0e7c79b886517ed3cde94a81d5035e37ea6e7cdcf1fa23f2c39b8fce9e5331341238aee9dfb065c083c039020e43ac84d4ed5aa3a29fc1bb8a6c9d9b0604a8c83629d1309d412047818f0217cc63b44d789ae0efa4fbcc9d1442149c4fb467f81ba4b2a077c67f01dd395e7b8940c9bb748ac15642e385c60c6a6c0cb9704960a5c3be877726f132ee65d89a4993f1de4049830b20e11fe65668ac50ff2289a5cbc025002a092c520410985960422509c5a525d521ee26589e68c33168401992e487ff00c45cb43fb87fa019a196c05d07f60202085ced5021620343ef832d1f6a186476a832d1f6a00ec7e3810b101a1f7c43d8013007a376c1ff93291f79) (ReplayFast.packedGroup 6 0x27442bb8d6717ba354c3339457258622820eac8e1041e1dec0ea809519ce115c2bd92be8aef1cdc0ca81df0b6a27442bb8d4507fe2f0a2bbc1df03fa15dc4e749d18952083a4e7c20f08b219ac12e8c6a886f23841078c25253630740ef85b5185607f460b84a9258230442bb8c0b012a10da4e6d29b0b2e4b124d5c045041d2576259820e92832a544f948e1880e083a2b3c567279e275221bcce708ae10da42dc6df0c651e9603d807d005918ce2ca91f2841f065410745fda5aa4a1a2ccc283288e5012280c50104c2096c72345019c5a097c70d4439808a474c0d8434d92824fb2149c59f0a0109be2c4843c81e3052c0a490ae80b71664334803101e2283c84a87310e5a217402d885e8403025423380a7090e51dc21c41c588ce431a05dc487015a122a02dc85b00b6079c41891bb02ea0a4c33480db040200e41d180bb069a18044018049135616bc4ae4049809202143d240bb8d8e0e6409680db040200e41d1885110aa213c4218915038a238492f9333017616bc32585fd04de18ca4dac3f1291526be06e8a6693574c8448e933281e303c46e249a98e763a524cdcbad28e243d24c9c25f1c89251e1308e2a928342441308c68926f090c65e44b99b12468c13344af92824d3a21bc57b08790a56a4187bb235a24dc31f83be842302bc3a9416186122c7a087c10f088a111c8198c031f21043e08790310892413208ec65d091d043e6a78441008a251c74584b9095e414c826904b0e6e3c3c1088119023a043c0b091791c1202440478c83086e3faa108c4af2096413425c9053042238242059211199a048414a42118e6e320c7f5821104c24042108c2e90421251e7878ced209a06444a384b320a5251e39b8b4b0952412a497c2d70b32199c4448899120a534214ac195052905660ca8158924716549dc491f81922c82469c3f7207921ee0ca8cea82c306540b04845832a24ba3c3c1950f0d19be0ca866e906f1e6c88b432d80820cb2139c13304e5207611e93988c7f1df49df45f59a8617d2127c63f049d148e2918c3e8fcb010c05287dd83520654500429b840e0a6a2b5c5910ad51ebe1578fa08f0316945b3472380863fb2060c0c117d91b4e22494ca8d273b3c3d7400783061d648cf919d085a11d423b8b1b0eee1deca3980d5162a1e3c248849f0d0e2734586847103e20f1400381f323ce2812003c759014602840034687814635aa32cc36f22e5185605c81770832315c3f7888d115e118c3b188d28be3453c91745858be22e922b8c7910f1a2c722b3c1e703d2269a284ce89050d12c6369936d09fd11761629304871f110c8c1437995961e4c563436383e2463c2f142b99dce09747b7429d8a123a0474e82b9053a38ba187c04d006a166c69c83f10b6a2174a4592a306e2359441a864d03da207455d42df87da2ffc15ecb7d11fd0a761b18da50a123a0474e859b053a0fa420883fd20ee3a6c743885f0b66161402787c1260a2a8c732832b06e10a7674e845d0a123a041b18da504c239d412e8e49260a0a7474d82bd04ea0b7c94786591cc90a7674e845d0a123a0412e8e4901264f941308e7513460de4747829d17c60e3c11d87b51d0e0c3c62480e51c7111761bc8e8f0a123a041b18da507e20fb474d8e87071f0a7474b85bf262a3a742848e8117c609741308e491cea024c4d193e5096215ec88f8c35224e0d3c88e810b10f60e3c749437986c636942848e81053a0de474d845d07da3a1c23384550729117622a85091d0241dc42e8f7d06c636941bc8e9b053a122422d84671d0e1ebc22e43799d3a0af412e8a3f1c910d8e01e83790472104c01e8759053a3a5c2848e2f1d022f8c2b88e8700ba22cc0b5815d0ef200b42b3836308de18540758e93071e042a2b3c03d1c5e3a742848e8117c64c1412e8b79239639242b391268ae338bc11e8e9b1d3a142474083eb061e15c222ec2311c710b7e11682de853b142414e93991d36369471782bd045a399474083f1050a3a7422e8e4929064a3c7478445260a2de432cc2b3069e042a284c45d1806392222ece2f04ba3a7214ec29d00ba3a1c2848459196d0a7622e829d1d0e142402080810cba18f622c80a921ba13bc243429d807a117414e88b30c7a3a0422c84e1192d18f65f1803d0c7a0fa4459816b02ba1de43ac828516ee029423b92828c7b38bc11e8e9b0c9248b42b8429d8c7a0a74740463d888232dc220929f0af63a7402088b31d2e11043ac8be3088e3a3c04a8e51246242fc2359079224e50e214ec29d1d2d14267178e81047a3a6c2cb864907d614249dc4585845a0af22b8c22f1c71159e02e8277223e4a3c2c1834f255a03d222ec45d08163a02284c8e90fbe490a22ece9d07d238bc01e845d047208bc71c830f080a3a1a22ec44506f3038c747436387d213bc246430f9cca00ec2d183b910ba20d4982802b04ba0abc5bc82b305f63924895810a85bf38bc15ec2bd1c723a742cb8033009a16d412e8e4918063a041f88d39260a117442e886710be0abc3918e64857b3a7412e8e4918063a0415cc4491d2d0a762248e9c85033ec481c91bb1cf9062e4bf8ac6824b16143ac8cfb24b21a4c1554083841e34c2010c9dd288e50a4511401b896e12d425681950086038c00d80210126023c048815b010613ac20883fd024a06bc09080a103160502092c08309d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195c06b8d69149e03a460e4beb984a18346138b9b16ba3044643930b117601745f58f7d17ee301a612c60d007621845ef8845171d30762218d54982f517460048618b3e2182608c4492899283e1f683cf2142283a607c60d0b3e426c43188c117f651346ae8d4b1a5e0ff4074486188922184a264c0b970611245c74905812a024c4824bfb97ba21e49944bf78a92151c9954bbd9efa26849448d2a965b2ef4a2a40e98996119c1f08b2d01d21584008490598c6519c6814657a8aa199c44c89050cad2fbe1fe84cb07412fb61f59458879b42841e64be587d60f32306c60d1b212e56393916896073df442e92428cb71154881460d985a2f9468f8b95160620147be908517ba356422a83cf1a820714233860d17da0fa41f883a10912362c267865a97db2f9468f91dd16050f3e2a48547009e0fb41e74bdd888a512a581cb031b1616745ee8043053a1f8c11d8cce96072f9468f8b9507e24b44157825d04c231f467c80930dc635fc14e8449057e51240858b031ad92f960228bdc972b2e5401e8bdc97c700f40714bdd8a9215142a1825d01c631f46ac866b102217fc22081911afe51ac2114bd5862e0c44a584bcf8cf2280a5e1d2ef1e052ed685f8583217e334c5114ba5a02652c25c6cd2916392e063ac807d00f60e8a5bec75908de01741d14b7780220f821bac1ed02ea0dd4067814d03312dd60088bee92571e344954a4d8c3e44ea03ac1ef025e1b143c89345098e44b446688c9009e2454446812f0d8a07bc2638b330f2248cc10d8be5225a199c2ea8031149a01d25b4c56113a117368e185cd04212d9e3ac828721de35425b2c27d050d17e62a792df0b1a43bc30943c18f361d4a114c4b307821d643cd85f9090611fc23a857f0e9a2d8c14382211d9208a458ac4db07c108a600e9217045117e6241879b08fe0f043ac85f90bce2d8a2fcc3c10bf217043cd936f28fe31243ac82470ba62c54022950c8feb190c14346d99b3e1b6414e82bf02151b6616087f48c87190c36c4b5b850e0cc4a934295934a485a0cac19505292d2e0ca941089af065426b4b3d832a32ea59dc19520cd058e0ca8162934b06544d24b2f832a3dea595c19516d12c860ca8ca6963b06549664b15832a3b0a586c19523d5237e0ca88de9573065459540ef832a03ba1a8c19506a12ab60ca8cbe9547065467a4a95832a2f52367c1950d9d2a360ca950294d70654a7e417f832a05fa1a2c1950689299e0ca906094b7065452d4a49832a4b1a028c19500a11c8e0ca8722948f06549804a3b832a52ea511c195278128560ca8b76940b0654a204a03832a4f32500c195272103ae0ca80ea93d3065489349e3832a33724edc195270d27660ca919493af065451d49d1832a2ed24e7c1951f5527360ca8cb482b706540ad49ab832a2e324c9c195195925760ca8d048dfb065437e4931832a32aa491c1951429243e0ca8a488023065400848eb832a24c2470c195121d227e0ca88ea9077065441d47b5832a1ed23e3c1950f8d1eee0ca87ba8f6306543d84783832a1e0a3bfc1950efd1de60ca87788cfb065433e4675832a19d23b8c1950ee11d5e0ca8756912b065444f4711832a1c42372c1950dc9196e0ca865a8bbb06542ee45d9832a17622a8c1950aa120ae0ca90cc80e3065403843bf832a0efa0f1c19503c51fa621687128f0b06543ac90a30aa23f623bdd11d04551a365568ae48aef0b3414e445793263a6221bc1ed234110269eb85d721ad0f4e56c89bd0fd22a4a1d1c19503e62dd21d0c46708110c96243811d08e10c3e71082011cce39cc12e8c031c7d0a3602280e284030c3c6cd822f1c660c3c6cd8e731c420c941008e69086e39c401e81fd088219ac1d041fd8b72015401d81fd0b360e8c83b922d0c664c1442e861704ba3df441a880310360f4c5ff802b1b120c9c1468131105634f2100c30f1b3610041928e21007639cc2cd803d0472396422b83b9088211141008e6a88af06541878d9b0802017473988b310ce203c5cc825d056638fc6908e4d02d6513c23780ea886f0c3c11e8d9a864b0c3c6cd8325047a39c2192ce211ce60c941d0c25d1c7d0c960ca83eb1cd20c3c6cd805d07d20064192846f007a024c459932317190c960ca830f1b36017400c91bf1982160c88f809311664cec8e5430f9c420c9473883a11a72217c3e083f1260a0abc739825d1c7e00d41878e3304ea039414386490ad6177c39586df0d2219b414e430f9a72217c3e0885d07e207ec2cd83a3245a16d41878e3b0c2e1a321d0ce7304ba38fc1928e7107e2166c22286211cd628fca41918d1c650c9621b8e730b360ecc330823b082239641d085a50dfe08c42fc8e330b7e013473483ed20ee4c141b8885d064a225221bce73089239ba1d3d32712450e867338e2116f2355a1cec6b327050ac67858a6e841f0b1415882c71c3905c603d817083b7043c79041d58c7652220e6c10f206d06560ca88e1041e076c3c281cd03aa343c02084e100f611640efcc970c790756470820f032a4a6c0ef820d048249ec22c909c832b25741ce83a1086e06546c7825d251e31ea0cac437253606546c1929b073a0e8412e928f18e5065611c8437139a26ac0ca81df0b6a07f40ea8457179e35dc5c08d4928ae0e9c2ff880513a2200c3338d5a88af0e741d08457251e2d9222bc1d5032a) (ReplayFast.packedGroup 6 0x3a40ee82351986358c08484b717ad08d60ee83fd038606e4040800300d608dc006c3f1006a15242a28547046a245c207885d10ce217c84288990f961f0424c8497001e00342b9856d00ee10ac878832b196508dea428240846b351c11b8d6883bb070c0dc800301d2307c6098425096e2e6a0e1c081000601ac50e8240837303a40ee81b9095634220dcc1dd1a26000c6008597010232a408280e903ba08fa082c2cb029a20e2040c00301d202040ee8d13180212dc5dc82351a12486c451889d101e21f496883b505a20afc66a8c891a0e3464082825d18c5038625681b8810303a425b80811ae62f5c07084ab1ac503860018035243620cc4318bc91b09020607484b7000608d4040842501c1020600183f1182635a41ea825d1a8e2cd4636400381d20fd4001823916ba302c25b8b57148a217444c921b09562dfa001c3f5000a03a42a2808116da32bc02e8423190e32cc5d784ab199232e4001921a81030fd4040859503862d741e6880d0fbe302c52243cd81d21f8c1e641c381020fd400280e90386150c306c4b7177d150e040800507ea070c60380e91ee6201444c921b079f12ac69541c3882602443ac803d01d201742118111079e321c016814701ae12ac0e180390a8630345fd8c2683871d6401e8b9b03862f2a2a1c595181102061fa80051a6a2e2460f83fd00ba00f42d18c8701021d640488bd7028e05bc0168cc301ae30221fac00501d2150c2598cff1802104c02e811107ea321c0b78883177232a44078f731a25150e07484b316e514ee04883ce8a7302440544425a1f2245a1e7c7590222100401e83ce8847025432d43f58eb2044401e8905076a0f3e83c93d109de2df424343ab87ea2e7211bc3ab10f22f72088c40100ba22ca070c0e90a8a151c48b885d106a226424c80e101ae2ea458f82fb061204420e1c0050a9215142a3844108aa291442e90851132126400780d7084a00b402e8d248373165401a83bb10be1f0443188c110ba22643b385450372070c3af85470a86103c15782370932125c00680d70ada4b8ca4893770bb6064496490a70a7209846744237a57233841308d68800b03a425583cf03ba00142a285431a120fac1f68d6316fe08dc6b48c4317ee21bc43688c110fa2f746a38455152e06446ae84490a710f3e00281dd046a34241e78d471ad2304c1eac44517ba21e483b43cf800a08d404a8455079e42745bf43cf800a077411a8d0918262c0c1e743b58882115468c944b1a0508d625580e88123023c0488b3a800b077400280e9046a08fe25b8bb8846b001406e921b11361ef45fb8c3b047e08dc11a8b731a3232a40a68c010b3a302211fcbf7187615246898b87045e2dca088cabb173d0016002885d1efa226490d83b4800b15142a3811124361264002823e879b12dc5ab423f847e2f7c5e48bd08223226c3de8111076b2f945fb80e9076a0f3411b84b7173d0f361178c4a876b0f3c11f8b568223226c3de8bf7079e228c4078111076a2e245b08235171e2db42cd87e316b90ed601c811111361ef45fb88a3101e0ed46258233183e330c2d187e2876b2fdc11b8c5117920f3c5fb8b83046e311a11fc4b701d1038633980e118c1077625980e882230fac1e68b2481d303a416d860d0a8e12a41da81dd047e358c6b48d5d18260444a2b8d47177a201211fc60d28aa228c40783d5047e51a46b943d58c1a309ca2b8d84847f183433380e90a8a151c11f8111183e30345db89a1180d07761da80e90952077416d860d0a8a151c5ef8bd717962f443338111176e2f144d08bbe876b03a425481dd0c1a15142a183b517be2f2c5e894550e6e044444e842317890ed61da83d501d212a430685450a86304c6138c1928aa1cdc088889d181a108e45f8e51032214ea1eac0e90952101c22c860d084635a41ea8d5c88470b5c01b8545165a26bc0c8814719990f5607484a9008a1834088823f01c6351a11fc545047d0ed6074860d0a8a51845c78b5d170608fe4978c5283bb12d4074c0e90c1a07742cf8035047e0f5421188610cae3554221909b076a219c40786188caf010c071442383ba03a401a823f008635e45fd80e31a950ed6306859f2136218c46085450a86218429b8cc90e760564679423f83ba03a401a860d047e21cc50790851132195ca2a83b50882303c4838867101e141461343b58c1a15242a288bb10c235a45f784cb1aaa110ca338423076a31e42fd9462917735e46ae8bfb17de352a439c1dd01d200d430688050a0a0f5232bc60d1a5e218469d43d58c1a30644308c26847f18345e8886117bd077630685450a86346468687370222340c0ee88bb047d07763068d191a1a044468187370a8a150c0ee823f8a76064458441dd8c1a346468681111a06230c48581dd163206bc60b41dd8c1a2264a2a8d091efa346468681111a0611540748bb903ba2fbc67f41dd8a92151c02783d50ada248416b8c0081d318340748d191a1a2dcc0888be31a05044622391e481d31d640748d79170607745e88c1900762fec6a580951632068c0d481110bb907766bc803917f62f8c6a540e98c1a2fac01c8861171e183401c886101d2361411b8c5101ee167c11f8cc903ba34ec5fb8873101e1f8c61341dd83ba12ea074c03d0c1a00e4430875917da34ec209805d0102051c0ae816f02d61de4664802d059e)) (q (ReplayFast.packedGroup 6 0xe341878bfd02c5049611581250b5a495ca6394c514de335c77181d727c104967b694c72989018e3598759003a007c031822300be089c88e8b3f0d4213d44f4911103823b545fe94c51ed904765e382370026007400f80a5003645a451d4077823a091c0c8865d0f320ff4030801b010634dc142928f024a52c40a084ff1db6057c0b6833b066e160c2e388eb038a1c6c03b857f097627a4237834480ef19743cc889f09fe051c9fb83f5095613dc1a68dc7006a08fc84d847710ce0f843e5804700ee0fc462c8a68847f4fdc27b8abf069a371c7ba909b07e2219c62c8fa929ee115a0a0c7590996133c26884e10976154435c813b1fb2496462741258f3234dc142928f00360ff403089dd0b96019ca42822d09a2138404084772816050208ec65d07fa514405585d3223a15e42c185cb08ee0f84a5884cb09a2006c27084bb0d72049462740e9899e237a030c01b0097012c65b866109e2012c27684df13ba047429d879d11be0f942bc8b9d2962341c030941701d202aca58870105ee2c4453782851fc6223c1a68ed5174e539490291ee80c3012c055828506720cfc0d681a720ca08fc41d404b89ea11dc24094c9003a1d6403083350e46012a19ac4df00c22074380845908ee115424094c900ca007c033879d0ee24e6c1ef88d71476020c92c871b22be0a148178a6880c32074380845908ee115424094c900c2019400f801d0f3a0cd426f877127361f9451d871b22be0424949481d890211dc03394b1022213a466047fd8cba0efa3dec9e3038b11540e247b78efa437405084868f63015c23847aba4f60ed490880570fc91da62ce85050e6e2d4a38fc3bf0e3e28023b3c03327d11d7e17a83830f6114b601b852c8e9f3c44746852d8a0a203432f880511320b5c48688890a5a2392355cca324563b52340d27b007a22cc2ecd125116e1762339c477130115de16585768caf474c41d46398892397a29cc03d0a7110c6218818e8c6f434c459459f8b3e426a2eecf6d0b0b024c8e54547a1e643d438945419e4e3cba22fcb2109110f6ea2391e287432ba457e89fb175629ea173c81d0efd081e2678a0483cb079433d82e50276174c15482a7069e0a1c3a587490f56081c7ec926b1612184a153c1e50e96081c15383f50a8218dc7ec42a7827607942e982070cf60b9415480ab069e115417341e58cf60b9409d85d3055504ee33d80e707120e1c155813b08aa341a09dc0e70cf60e241c382ab054e007c012874b0e9204ec1868b0d163a07941d086b516cd0e8633d8207252d079613f81e52a1d04ee33d80e707120e1c15382ab0276007c0128d0713d20e841fa831f04fa543c23b80ca8743039c1c3867b07120aac01282a7027627a4108820705cf1ad47d9421184ee0942073c6b501cd079631c80ca820f2e049e240e781ce1e6469b8107282630c2083c0e70f3234dc1738c151f2619ec10391c3042216b42a8926f0c921ab40c886890e56283450182ab03e6035ca82832304720a1411d91ad1a0e1164240844103ca4fdc6e3834d07e21a548128e9925f20b4408341e5a7ee27bc6e3834d159600d41dd8c9110c63e443408c6681cf117c14380a30142470c10384550cae09dc13a81e5035241ac07381a30bba1c8c92541e588be0a1c22a865704ea09dc8e1876f01e2028c050867b040e07941268bcd0b1a1ab4123867b0742123438983db09fd0e86103858507fa2a920f2cf9323861dbc22f84550cae03c43c4828704ee090c8d580a30d5a091c33d82070d12504c15582a7126a280c00f83a1256207941918239047619cc355847309ba151c2ae88cf0fa61d3c42b8add24aa27023a7cae324aa27222a3c6ad048e2be41238adf15ce2ac479489c515ee27e431680b9025e1b141cb81790e2a151a355c6ab15f22ac456389c515ee27e41b780730bae37d2355c55d1192213435586ed08122ad432c8af28ddb2aa432c8ac48d572bc432c8ab28ce729f433984dd14de278453c9181136519cea768a788caf0a1c3b7867b040e43dc1738c150c861bb222fd1c3048e19ec103845f21ee34dc335801700860a1c7c98275049a1634a0982a9256208ec5528fa7091d117e8e1867b05ce3e4c32b80930cd6094400b8275055a117c170831e8caf1dbc8e1867b0cae39ea32dc0b706c5195e33d8b5b2a291836135894b21dd15268828f93182a2e02078cd3723f1000e00180f080b7000c02d4547800642ba2a2c0032161150e00192708a43000c8e744ad80062372212c0030ff9108e00187b6881f000c46d43f58e961d241df43d5903e15341688986879f1e5c35543cd809a16d43a743b580b248421d0c137074508fe23781e2846f0a143b442359a224b6a0eec00302620e6446688c9114e1edc290897a8387380c56689bb242a46bc46581bd23d106e65638a270a662b320b1d3f7069a523442f87c10bbe2aaa084c9e9072103a619e8339167d038600d8b108103069c0b14005899e0e82001c003000a100c074800d8b4a16fc37f8b6a800b001460380051a5e001407483cf000a000c69d82db19fe11240748a4510ba226490d860c800700140748081000631c467f4003800a02046038d3500060fc40068109177e05a40704109800a020469a800301d210941e7400d81d212ac00280811a6a000c6038d2b001a109432b8bbe8103070c0dc80810006) (q (ReplayFast.packedGroup 6 0x27e04f85191759037e39b86670bfe140c940887f210a23cc41988c111da2f0424e84970a6e14f431286c501be07ac26343df87ee234c243432d87ee0cb427083c3a53e15e495543a187ee169c2df83c316d6004c26f89e686ff417c2968e9886cb38346d18e170a5a38421acc2870462458a1a2ce431c52097474a433f9dea14b480d4335861e1ce44d4432f8e421ed218dc5d31022290216cc353072108ce1cc8397151d08ae7b7825d1ff10446088822b082a08bc16c422b847e396c08883e91cbe398c2248e1f045608cc12e8e3d065e0c6a115c11107fa397411f8e5b1cbe398c22486611cc216cc324859b07d23242088c23f1cb6397c73184491c3e044447887df1489044611f8e5b1cc6397c2248e1f04560cd45228867101e00ec3ac859b27ce098412e82af1cb238f44d1809327ca238419f82410a7200f42c286810222424c277807b0746123413b91e2867f039419785fb0cda19248ff4335847a08ca115c23f1cb6387c01d8e5f1cc6112414e859f10ce203c12e8e3d04562e62197c275050d0c6e70f907710ba20d47308d991c6249445d142339b320ecc11982611cb108fe7318459008a19ac11f8e3c8223387c1178e31050a39843ac8649088211dc01e84591cb648b41f58e5d00ba3304088809102d654a441580a485b3100472e840b1cb60fa47318e311cc2387c31c81fc846f19845094233846638f411f8e6284670b6411b82331cc50a561a786d8846f198472d83e907da39742df9315046e0dfc14a87b51892447c8b281e2846f396c731866107d20b6401a8561091e11045228e5b0b46219c4078237041508ce72d863904650b6633082d91c7a097473142d98dfe16944d184110efe273c80442339c3e396c1199304847f097470f42379c3e08cea3c822b96f21b641578211869e30d4049858904220aac501801712a9089e11385771bd1089e6d68d271b2908962018a1284474c5404041e78eb21aa435d911483c31e3c8c341d7978e3dda073c0e70d5a0c8c0c7c759079d039e191818f01ce028c050875920f6075c8e1910f13d2079418c827b23c604720ebc0a301421d6483d8ff125ee5414118951102761e6499a8b6281cf091c0738387071242349e381d7050a411c2fa91b10f9a209c05b865b12fe1d748ac8ab483af039c1b6824706460e24846818f070e28440eb9511050e443c958831b03920764501858922e2077e61a952683af0a1c5fa9511048e17d4344813b06360c643be81d9244e090c1d08621268a0716412826681cf063c19180e7050e1dbc8e18cc50389039e3ac87990ea615fc8e1871901ce3f64112831a838b4ac4a9381c903b219bc7c941c184461dca0c7c32305b221920bfd2a514c1058e0f3832b26a9050616e8b3e822f0fd41ab86fc80ef0f14389406389de13cc24384e100c6057c0b786630cba198465b818f022e11bc46f83e500ee27a43fd943921d1045e32e866309e6138465b818f09de121c0f9806302be1de40b4816f003e045c4f481e308e250e40418b39087a05fca8d83330cd9045e32e866300c605bc0b484ef09e6121c65b822d03e613840c78d070cc2007c3ac81d308d60324a85833b03620db40418117028234dc94794c713762b2c0c58a548283198c32e8661003e361c33686dd223e05041df41178b5612ec764937d094d018e0f984ef0cc6197400f811709e60464270848700c6538c8848b17284a04d40c794b113ba058c238854f176a144c72788131b0d063e02281de82c70a145d2411789e6045c29d84e113ba52c208bc4ef090e045c331865d0cc2007c3ac90dd09c214e41999109162e53342388045176a4cc4a5882d9094650e421a8a3f06da153c0a0c70b038a531c0f04061a4fe4d6a00fc4f509e2018400f808f00c602ac0a082850cc21e7432e81630eea063c0e081d7044e507c19e839c844f1c2c030801f011e2afc0f0847d29c2261a0c7c1d70eb21e740308661003e023c32e8227050a018c278814102c63f8c1b681c50e16063c0f0cacd0c460782113ca47110a16ac1168ec883c34384563418f80c2007c330828501561e74031808f09e2050432e81631fc606bc0e281ad1a0e1b7c324847d09ca5384597814505f60ce40c741d7850a1e743308141003e018c32e8061011e058c7f194c6838b531c55f418fa7ee153440f8bb105961f8c405880710961f0419785df031d0706330879d0d5a17cc377822d1c1d063e0a6810f1c25058e39a893125be09020a0c01f196d023e022840701c602a4276808f0649018e2098538803f007c0318140803f1c0400f406382c608cc031416389ea08e422c828500c211dc24184810cc2007c32e81631c1e1e7435684550eb21eac93d868123963e4c4c786f30d661abc26f836514923b547b694c503c24004816923b297a14920b1c2851fc623820a0c063296104964f485d303f2078c3bc83592172063a00fc06108b21204330865d003e04941168062824b16ac3ce87591c1e3b24a58833d067216ac3ce87590df2364c1c6889f1daa2ff40708a6e803f1164330847708aa12042d582850cba1e7411c87090da21b340488845251e16144c08bd9263a060400f854b167e524a08ec05f2a51018e330865d0cc6018422c84550902110436f87590c920a14117811d0d5a1acc35780630de6238427a84b71fc604941128d931daa) (ReplayFast.packedGroup 6 0xad436c419fa35e48540de819f1195117e8a88457a26e4952223c52f275910d63c7914883d70e040f585330c3e29343b190ec885f0dec8a9441581264e32206c02501262902205d39514f1100e35c812107120bda1dac61d1255080616582c50401055e16782cd1c59005e0ab83b48027005c009833b06620512200cde704c223546ee840318061002201c2af0422374415f8a07022110062008d571bbd10066ef8de30892379a1ffc6d11fe10fde00e80130bb10b0e1f880350b36205441a87df11c60ee43108b8480b70b0c02d43e38d5a0f3a197c703065e1bdc8fc43df8f164d743a143d18c3a1e3434883df1232193c3b083d087bf1a443b28763268e4ad21e8d0e30e810f0ea3f91308347116400140718032442c04981a303522dbc0168c5f04ee01c21d4cb450a090e8618793cb05960ad4763437f861e251c74c436580ba1ec219fc48d091e10bc238433580762f22196cc15179d0c9609b924e855700945cb82aa85934d9c7018a2e858f0b24163829c862f16747ee41ab891a1fa424741a5834a06ac0f1430b807650f201bc039006e4b9a180c8650682044216ac5830af62daa0f7c1ef0f26157446688a724321f9c362916b07de3bea146d0e90dc908fe73c8abe832f1e6c0bd4105887a144c28c8924820749dc28240dfa21e0e42061c3511405023e38287a28007101c29c800280970a9434182a880930efc1a98782800702ac00184a9051a51ca001c047096612d425480ab0322000c435857b0b1e103485f804b18060124047825d1f29023e047825d1f1501266db80491c51023e33b8344809712d4055804b1f260114023808f142a02a40fa81f30f6e4d82025c86b0af642fc02384b3096a12a4055804b000615f42068045014e040c0618c03071a037c1a9895f1d96324c55f4103814e42fc1c18c350e52037e0ec832509b613bc2af8a5b01be0efc32e845f050d037e18b83110481030e53f862314e1012e435857b008a30cc2bf8c4d048e029c85f81d9018501260188f151e3e3c6c7868ebd0f7e3c141d480dd0cce16cc04681ff0ffd000e055804b03b221ac2bd84a90966011c02480031866313412390bf018711c42434049896a0644435858f095212cc206804725a60d9498f80490cee40fc1f790568093417c1f79048800712d40258f93032221ac2be858f095212cc20680c30006368c70b86771b75000e20684b3096a12a4435858f0afa012c0c88f930186000c790837f20b5000e20684b3096a12a4435858f0afa012c0c88f9301860ea425a8f93032221ac2bd858f0966011c06f82af070630d40818e2d1e3a308c7928f091d82037401886c30cce23942d9804f03fe1ccc39785fd0fb21f6c5c984bf0092200c04486030005040e01992d1100a202c4038f7d11e61f049b1829d17b63a547428667121a1a642d9804f07a24c44399872f0dc218b42a240df896a07640e4886b0afa163c25484b302063c9482e829d020a037c7fc82bf2632042a081c4b51f2621ac2bd84a90966040c7168f1d00620e3492d90bf0e9e140c5624103832207640e4886b0afa163c33b8e9501be25942bb80eb05520c2c11f40df95022a24294828d28e62a12061d0591e323a4482b8e0d115a0b5c7f7888101ae036c7df82dd1f35012e435858f095212d4259840d008a011c0558191014e0b5481f90571c1a0fbc2bf804a814f06b450a404b80960b5482a90590e762b32025c0a72051011e1fb84b3008e12a425a804510d615e42c793150096030c196810320ba0a74814819701bd040e0538103066a0c0471681971e390cd66d181971c210c0605382d3020600cc1c0890c85ab037c053810382060b4c16a8e2c8207040c7168da3066a1fb2081d3631e3a15bc6dd40df9e4a0a7481480c781ba1d52053d021067e0c3a025c3f70952011c02584db13ba3d4c1d090570786383478c84b320b212d47488505100a20d455d82fb11a621ac2bc83e5018e13b498a857d134211b42af8561140a4acc040857f28e619e4873404b87ee123c1fb804709523c641d09057065a38341ef84b320b212d47489457101a197c16b886b0b02163c2bc80450096029c04983ff1f1e096c80d40a7814e0644440810301ae051c640802c808f0cb41fb84b3095212d4022886b0af24c54023840101be0a7478f89a107be3c4c22d84470a064a0443f88c101864e3c77b40df808e0fdc4358579262a011406f80c31de219ac18040df93420fdc4358579262a011406184a9008e10041fb886b0b1e12d41e283df08b6037c6da8e270ade3bb2061ccb707c602a405580c313d110061fb886b0af24c54022866b1d76097c05580811ddd011e1fb886b0af20ffc02340df888e037a1ffd315010202aa023c3f7096612a425a83a110d60f7c22d89a10b1e10041ff80470a5a09841874047934221ac2c7829d01ba011c80a82d124e5011e01b80dd03f601142ff8503250221fc4198499097a325c0238819011a09843358f7887ff0f141ff826120450ffe1d481fb0cce09841878df3201e407c67280dd28ae17fc1ff88051016200c398872d113223cc2d785b1093612b445394e7250a48645ac44018afe1004130901688031004130901c880310041308df08803100413090188803100416b82d31cd9100601987370416202c479869b0d2e15cc1308e6d201a111c3b485d7160d)))) (q (q (ReplayFast.packedGroup 6 0x1bfc330800d039611d42d2855f05ce0a3409985610e3a12dc4a984ef09b6077c34485cf005e0db48348f6d278625042008a20805f169437f86610396157c173828d0e3a13bc0998561096e254c2b3800d08ea077c017823795364f0c4a082259a3a30da017d2990cc2003425584b3044a072c23a85a50dfe157c17382370b824dbc1468b9724b610fc0998561096e254c18d802f23960d0c157823b0b5a11041da83050a7a0c5c76e8edf27fa3ac4770826d1d890c5e6ab83171fae3f747ce883d1ae90c1676b8d571f910a3609981cb0abe4a6411b85c10cc2169437f936f05aa12ac0068c350506074c35c828d08aa146a099c23b0b4a1bfc0e5855f05ce1984a3f82d5226204cc123871d060a30d42058f6283bf169437f8661253208dc2de936f05aa0f0c11d81de8817072c11b86ff09de170416a86610eb2169419188650f0250ca1e1c2370b821bfc330947f05aa1d642d2840b286649641e1833103a243f4898440b8396198437f947f0b4a14f414b91c12261100605c81e901a21f443e687d5122a223448083cf0d961b9c3ae878b08ca2c6c1e38b36879f18b41e741cb880212ac33082250dfe12dc3ac85a526de0b5424684710396076426c94231c95100622a800c872b00dc711410581720d8a006c661072a104437f82370b4a16ec16a85c1001a123c2af82e708024a642a38b9702091006208800d0e264a621fcd1c30aa10f3e3c88654876b10046d643178b460c5a1d7c9e90afd0df629883b086d714bc840434b8f1e14bc1d74327a5d21832192c341071a29ac86443058a2a1c7465140c3818642a2167c5a707f22fa2113c323044e15dc5e182cf1c4a0fb471141c3a8561232078c01f048e1ab43cb8759221e30cc1e780f12a4612320dccb7103722b1c0e18a26858f05ac4d287a485730ae46eb8dd885730fb41f88fb6853b32dc2e1419f88aa11c20b3c533033d01ee27789f080b31d640ae816b00fa01ec3dd8b23191626aa02bc60f16610106792823d02ce104c15c805700821d64a2d809111660a74016816f00b23fe20b3c057082622cc2098057007a3dfc0b3816f0eb2024414e8ff9005a01662bb857880af08f482f823900ae0a7402e90491ff23dcc40687df03462c9481d405780ae016400e87e4857316749fd42b78a6a1fda151c8d126b50a6635c875082171b6408582cd056d0a56a108a1685170a740a68e1684e7150c47b426383d20ed2099c6ff046e361c2de85bb07e904c60498b1c82370dac20d8dfa80c704cc277811b14f2018c03f807b02324d341728130826713bc08d8a790676018c03d803d02321d6417a82f9070604cc050802d053211642e5413380c601fc29c411b89de018c03589c502320abc08d82890266098c11c8b79058e0e1c55889351e5242eca5b885484c704cc27a84ef055e39dc08d875900c600f403d91d300fe26ac0b78091005a0abc08c81f309de305490490a5053e0a8c5a682b90f5d04ce08d8289055e13bc031807b007a13d457c81f30eb21a2409d867b276e0c943bc802d24120a7c54c8b4d09c21b1c375881715cd046e031823909ea13bc157811b1cee0464085806300fe01ec08c8131807a057404884ab01e9046e277806300fe2b1c27a8af90232488c11c823d045e2ac48898a99169a0a2c7718ec50bae2bdc66b828504ba4a3c7ad406380c6090c27784f515f207cc08c950b15321b1c08d826314f25354098823b0266488c55890f5251e0a2c1b791ab050a2bbc57b93a70cb2214c64788510c96245472993530dd104ce24c912b036104c627784f503e60464a8580630236098ca6a8a7915f22a643639101026604e4573813124464ea414a413194f22ac41b7813084c7046419d94de8237018c12184ef03e60464a858a9909ea2be43ac8afb02362ac461a90f506960ddc3078a7906764f1488490930a3e2b54a4a8aee823713bc08c81f30236254c53c411b89de13845738afb00c6024c27a8af903e60464a858a990d8e0c9c9878afb06fa2be43488327055e090c4888913107e20848fd826304ce0afc30f829d15ee19b4a56406389c213bc20590f715f604640318b17067629e40f9950b064613d457c8a990d8e4c3c488883f06fa244c47a891b115639dc3ac8ae723f625ec18282890922083408d8ce304e61c2c69f91b725b62bdc05186870ae613cc967440b89de04640318b1709ea2be40f9950b15320cec53c8ab106962bec19186c706de04c42708ae682632ac453c81310816211c42088ab109e131490384911e51172e1728dbc80c713cc2e584ef00c6123a2e5c4ef03e60464a858a990eb202840519093179a041c4f48581156229e41b7828b1eb916c63ac86568b5f06dc1a0459f8b6616d47a64557a4fe155a2c0c679151915f60f889c88af3035c64c8147250915ce31d8a408adf05fc64e93c3296a196a2a6c0db21310f0e17589cf078505c617482eb0975041e19d8106800b0ff40024135826a05c22a5c03513690b1e1638c40881b0054206453d83ca2a2a112c5bf044914ee01d87668933074c24c449783a6125a29bca6725ed14ae36f89f68a2706b459744bf96be28f2256c413165512762958614813b278c04e449b855e491224cc1c71545125e0e38a9486330a5c18c4295852a2de2236cb3f062a012215bc2b7059e387215ad35b20fe3fca085c29d0216) (ReplayFast.packedGroup 6 0x53406d8c0882271eac08c8787239504362828d571016188c51240df94fa29ec2048a78807f00540cd4017802a062c1434015802a001c10e826b022a0c8c563801703ee00fc06f877d05c5005e003821d0646005c1358115158e252c14b85590382044c06f403f84d604541918007002a0b5400b8ac7043a095c0fb922701be07645894017800e0874191801517ea09ac0c5801d1b0204344f381c2802b001c10e832304820c8c003824f002e08741358115007e2b1c06f855904ae005201fc26b129649ec0868572802f08745e98241002e00fc958831912d61df4913825722361c4493d424f800e0c8c10e8bd304d6252c127827304821e943d5427384d6045456380df04e61c6414c40158646001c135894b002a0a6c06f82730d724d4214dc21d17a60904908803f2a0e33120fbc323000e09ac086894b17ea087416a823d001a095c17982f900420a6c2c785a703ee010c3ba899884e7001c10e832301be09ac086894b002a2fd44f7818b159215c45668323000e15641ba861f061e05341398ac10c8a511ca15825721ea160c6fb836507c909ce3168acb15862aa432986c504e5037e135810d1296037c135894b0646001c00a821d05631a0412040df8646001c0c582d5001a0bd414b825721e60bd414b82b1039207d406f92b0856308745e9833f25621db43ba877d2a4a489c0e982b11afa48e219fc1d103b241ec189877726ea48e4158c0a325f904361918007129604540cd80150eb62fd410e818b003a49ec086877d0eee19149d1860d2562163c0e8824104f200342d381f726ea48e405092fc83ef001c17d83230a820d343a88dc7006a0dd479e821325f62052086c007043a103200ac21d17a604dc95381f70efa043400a89a52a490436953877d043a04dc18c8bd30f4a1694086419b8b864ef208ac94b0316001c191855306f2295410e8115277a444c144819b05620cfca23824313762b245139153068e48f42988aa9158a458455f433f93762b2442c8ac0833704540038553277a4a9c36a821d0646444c09b81f3179e02c40cd89ba822b001c1918bf5043a062c08a8d43067e039c2d685bb1592106c8fb8ac08b77154c6a1837928560f142ae8acb119a27bca4b8ac28b5b0e0c2ac437586da15648d4433f800e0c8c10e818b06ea15641c2833e86eb154c1bc8d430aba289c46588cf137627bc55487f10fa60dd208ac007043a0c8c2a98137254e0c643be8573021a04542d2c25705aa090219fca27159207ac5664115800e4a9c3be83230aa615cc6cb818b17ea007408a833e8ae70c8c003821d17a6062c953877d17ea01f47e987a512d60cfa0c5c18b060f0a1452a418b9376062c17fc0b703350a8e08c854883370de456381f1243e15720c5c4ef06460a1452a819b137627bc0f6818b08fa2b04318866123621f344138909041a0a74120419b8906062e27f800706462fd452a8acb0316066c26d8ac6831726ec565800706462fd452a847d03150a3e23b8abe833726ec992820d158244d4151882c822b27741f285c722dd001e0038a55051e26ec0cd8acd022a169451381eb158e3474560813588ea02aa08ac6490336001c52a8acb15221b1c8cb89bb0eb20c8c03184ef023207cc2d681f1026a02c40df80b9022a2b0456184c7078a1c4c22a848e8337465c6528323033604641c48548851f0a14564419ba32e066c55f8a270b862a44565896912da465c4dd92f30f2614c49ad8061076223340de80b3016a0004453937f0f8a03744bd85728337465c4dd85a5000e29545658a910d8e4bcc1428ac9051e2b0423a8ac703364e1417f84c70ae50a3e5649197137621642e1419b944e1694363896912da4d6c03088cd1196233c42187f10fa603440de81bf016602d400083070f8a0a3c06d8aa903364584a0145ada32e26ec566800714aa32942d68abf03e604643ac832312a60a142a4909302122b2442c80c9158116b60f8834a800f465c4dd826b016e16b42e080630b7616f40f88acd000e0d2c55f4007a32e0c8c0f98119026a1d640519093000e16c22e0c5ad159226ec05b8ca5144e17043cc85d906f22b1c1d88527251a2b122f9cac12366441a2ecc4ef232d17068cb85c10b8713bc56345c1944e2b340b389ba8b7b465c4dd80b71596018c27787930b762b349d89197064607cc08c8135137607c43ac8ca506962afc05180a126d601ac9e445bb92ae32922d6c26b25e916960f48a268af325cc82083f12055101605b80b914c90e8620283fb2961061664c818513550aee5e9918b241d083e1d0820f02220b4415d8ec4875316841d44129825204ac3d9457389c22b0a2a8d4f124cd0f0e1e189f888774b84537409d813a10ea2a3c6ad03ad14f653e84bf282d146e356817a8a2b328c0c08ed48a0300d41dd429385760a4a26cc621227113569d08b0088cb457c577443f882e457a21ccb3d163910ce30f8afa8837187c566440b8232039a1a8c96b06a1100633187a287c70cf41f143c3945e03ec53c431ba86a13549b943179da63b92173c2cb05663952028c27900a10a36317938484db341c65b814510f5077e0d28065023d072e38d8432826736c41308dfe8033006421c400d88220032017c501061d00360e585a50dfe0b542af856105ce077c099828d09de12dc26d8953223a174c0a2800d223e015c0f1400d8476)) (q (ReplayFast.packedGroup 6 0xa140be90a3221e30cc2d5871b14460124632810b004611ec23880d9162e039c5c8417d8102198400f8159015602941208247196e1e6414282a70e924b7c2a78137146e13fc23d851317aa1e12040c17d0e921e640ac80ab048e09141478cb7050a23ac040847b0a2613441f3408191d6069c0d68487121e0204233863e851f0a140558963251e08e4330828f298e0362147c0ab034e32dc142823908f6144ca9487c70cba2af45ea83f4848b0564001417d82b208b400181590cc2428c0558717048e341ca0e871b0eb21e642d58b631d920ff4243864124050566240866108ee0a14220845902b249bc7f1817d00ce091402c8240848b0364330801b04720d346e383f103861a541bf8f2103df0b446ab417da4de0a143308fe323860fe42bf80d90eb207bc1178f9f1fb10566330845901b205f485189a30312531c3cc866102fa11640c490a30e2e445c241801f08ee019c1208159048a12eca4e84a1094d09163308799050a05f40c4847700ce090419d817b014206b40d394f3112a2dda0c4c23900b105f60be845908aa03643cc8477050a11043a486750312258c05081ad034e094412281ef051308e405242458ee253cc26b41ef8cc2531a0c4c749054e19849fb80d90f320a143958649223a257435a86b907160624378899f003614ec680819d057e082ca638809177623bc912419d85723ec47d783ef1ba906263ac86810472472c2c2839f031105f63ac935e82ab2714191833901b217d4198829902aa27240f789c1033a0a140be419d85320ce4191833101b217d40aa89c92606232c47a89b3139606743a389ad137a11dc147417d93620ce44e4930311961fc4464884d0db60cc44d987590f3205f44d6837b12de50549af83be82fb1e6436d83311366258c116865d137243241df824506de0a24385834882ab01cc8cd81cf0eba4c2453e828514c241d405b87cd02aa209c0be8a3285330ce44d389fd12fe0a144ef428f867213fc24380c789020ce40518143051e11dc22c823902861b6c19880c7035a27a40d38299050a1974331935900910a6636d85af0a6d031e27f86db003603643308191050a4fdc32e8663077e44346e3834d298e0fc426581c30d2a0dfc79080c720ad0a3e05081f90ef1073e2f89302826f04dc05294e28373165c2c88ef481b3036405581cf01b2120c0dc40d9839e26ec0c58acd05322b1c06c828514aa02dc1a5828e81b3073c4dd8ac101720a64563801f15962b343c580d927620ec206cc299090e036414d8aa907060a1488c429b93762b0405c8299158e0eb456087cd104e4f641834299839e26ec0c580d9159a11f424182851582101455f8a550c4603442f987cd158a209c14c84b927b2090ca328aa885330db48d48fe91729062e0f881ed158e13bc4f740d9839e062c1428a55073611f4560863114de007c5658acd137625b44b484ef09b627bc06c8ac283170a6400f81cf1c0e29bca0f8acd159626ec0c58ac703e2215c561936526364ec214cc1cf159a26ec7f38299158e2aa4387828514aa24e455f8477048a2b1c4dd94af15810a660e78acd15521c3c7f3801f1c0e2b2c3c5847d050a2b0452a93d91052120c47a8abf0c461d020e7c01f13760a1452a8299039e2b1c1bc865a839f26ec14c89ef03da0a1423e81cf09062afa0e7cac1137629542f991df158a1f349548837104e07949ec81cf15510a66277828514aa007c17f89ba84e70c8c073840b220909569118387027615fa127c00d048107de09686c9081e19c41814017802e4ef20e1c1c30346400a0e1caab1de640940e19205203d079e17d8b4e8387006c779830f18b20b2c7e6822d1e820b5c81382af1806400c80f8449066a217441a889903ce09ac5ff900b166a40440e18df5009a085c109856d05f62284859901883cf4fcc0498fe304aa0a1c37e926f0cd901c60218070838708e41768fcc82d7120402c40a7a85a5232052c41300b1018609082f905ea0e0c2e540598346016401e822f0cc2070c0e0875900c204dc8b791130eea038c7d985ab014a0fdc89281e5050a48e415d81e717021a1c05340a580c201643ac822f038645bc01e866101c63ecc09b86d52226044c0b58091014a4cc4196406180c206c604891ca80c307040e1806107ee00f489282850362079e0f98759090e424c41d41b188ee14e20bec27112c607da030c1c303e60164089824f038201ac0f3817d041e007ca6a931700c229f20bec04b02fa06c20f3c1c303e6016408982f105f219ec0f3877524562d2c0e981b083cf044c17c82f1038607cc0f38663077e494c0d84059807a19ac23b8058849f14e401e824f224a070c4d58091050a19ca127c1c3022615242ee405983860a1402c41c38226070a0fbc2451569070e340801f045e32640e081c303ee0abc5bc8c85275107de00f824f00d6070493d8c99045e070c0fb82850eb200f405280e70ade42f427f424f838601ac0e0927b193208bc00f81f705f219ec27f9325055a41b400f927b1eda52b42ee909d088219849148c99289e070427f868900d612cc2558d6f060a18dc35f824f159633446ab94b2849f4edc29286eb284e033a0fbc28514fa07dc27f93251eda0aa42c494ac8387007c14281c100d60bc41078a7d038607de823908d056a4f1a0e1c28524f617748888f6c83831214241829c8337) (q (ReplayFast.packedGroup 6 0xbe21a2c55306c5045e37a81168633011431e43038cc20d62103c207077d07ce1fe8b68832b144c055416f82320c0a06fc5e90811015e02b80df07d203c401b823b02de0cec27781f30232123c246845908aa3ae419b822d050e0f6c3899123032a316418c830f00e20fc475743198632175c1b78ab486330dbc55940df87d2015c078803706760c8c27785e901bd015e1f4803709de123c116833709de0fa401b84f50f46028c01b828702be13bc24683db019219143e387fb060e0d7c02b942b07ba1624502419d8cc61ff201bc33b0cc2008c01b836d0a2a450a01bc319023207cc19b864902fa00dc13989e90ef206440a3847708b24fdc331865d05120a149ac94f3167e3404378819d057e153218cc119182a3e4c5c08119038606e47c98c15063201c2184cab906120a0a18cc119061e19240f98191028e05f419b83f10b02068c7578ee90a9a3e9215cd4bf075908d60bb852727e107566b881e28283105c098c531089d040e49680fd837a0ec204dc09b167503be0d18ee8818727a488e40bb8ede0c62041c30b0a760e52013c0ab010609541238037004e0a1c116848b07fa50aa041c037004e0a1c04182eb0e020e3433684eb0956496c85f83fd0e26122a041c03709d6000c11d85ab006e009c143822d0156069c00d808f07fa02ec0ea9523019250ac2388083134618441c182b9132502b617d8abc806f009c14380ab091e122432295230192268c4f480371496157c1df40378156009c1438489019227a4a918645091e08b40d3942b0706268c2af8993062204c2013c23b1a0e32dc11c80ab034e006c0d68191050a198c32e81a327ee00dc23e84852a5203645b486f11a0202b417580ef004e0672056cd010af2267c0c880fd05ae3254081819d0cca0b7473d8a6b028100de0d1801f0cc60a1411d82390156006c0d68191006e02b406c8487018606560d3846f13d21f1c54340c3a7ee1bc468080fd05ae3254a36819d069e0652056c1a3015a00de0d1865d003e198c14280230c9208b411d8cb7047202ac00d81ad06da0c8c34482eb0cda12ac33a838d1776496c1ba83e907fa11ec1b284f309ba54a406185f50e1608d401b8d1115f500de9fb8f91068a167c2ed803711d21f7c1dd8ed8846b08d486c8af915ce1b141ef437585d6007c011866d01560a145dd8d87034608ec11c80d90446531a1b2c0ad05d6372a1a4c09513b619b486341df8eb2077a1a3c75907c50b1e3ac82c6867f1d643d2432f8eb20cba19ac7590e3d0cb63ac85f886331d642e643178eb23b22183c75907450c0e3ac94cc85ff1d6434342e78eb212c2171c75929d50aee3ac8b62823f1d6408f42b98eb20f6215ac75928650a9e3ac8da0853b1d644b0429b8eb2474a14cc7590bc90a3e3ac930c84e71d6484940af8eb202ba129c75920f509163ac907c805b1d64016422b8eb2163210ccca300e1058616b83a882b330d430591f8821b08ac77340c799ae0b9c18b408193fa2b8c0668aea80e337dc6d7810d02b20abc04080ab00e20c3c16b82bf1bf2374c09d866d15fe371c04994ac80e3020465b80711b8d020600d82190ba6110422c8deb048a070c6d785970076031c1dc885d106a05641578081061e080416b82bf1bba37e46e980d902c108660638159010237dc6d7801b061e0b5c15f8df91ba604ec10acacd0c3e05f2063cdaf08b237ac01d8df708aa37bc2ff8df302b20abc040810d048a070c10a86d31bf2086400d830f040230547c982bf071e37746e9885d0cf604ec5e78dc7106a19b40f98561186a313c27f80c7053e058210ccdf708aa37bc2ff8daf08b237ac01d8df3042a1b4c6fc82450882056415781c30036174c187820109560afc1c78ddd1be2374c42e822d0a064ea441a90851b8210a417d800b0431085612284591bd611546f78df302b20abc6d781c30c92085400d85d3061e080416b82bf071e37746fc8dd310ba20d40b04215848a070c2eb81591bee36bc086801b061e0b5c15f8df91ba604ec0fec61f1601056610a81fd010237dc055848f048e05644ce42159b5e110422c8d571bd507f6324808102fa05666e3824502b237dc6d78c03166a37ac6f784451aad058612281c302c24ea46e082fb0b6a494410a408180360fa41fe8ded034637ac6fb8daf048a070c6f98449010207f41398ddc821b043400d830e821b36bc6e393f3180637ac1298df70e021be438289311bf247e416b810d06ba374a139c22d1b81094e00f8dc70a120916208824505b637aa122cdf7001a37e41228daf0e0e37746f982cd24090916330824504763772122cdaf05b637ac2d1803b001a37e41668b99101a1f7c12285bf16d637dc1298869265237ba122cdaf05b637ac0068df9059a2e644028835048a37b401582311b810916191800d28fe0bec24d824484a7110484d42459b5e0b6c6f58b99101a1f7c6fb83351be505f606c8ac882b337b40d18de081030c3c1659205034637aa024ce9f1d7e36a42a58eb48047008c937871b02b20fe485f871d0afe1e643b787590cc20a1412980ab0276012411c822d003602042d483ab0b990206330864927ee0d346e385411eea13dc2a581c306fe316434a8efd01b63f0a024c159004602ac1fc926f0e3a0a1412980a504e63db2011c159000602043308159015602941208389048e258c683941d0f32) (ReplayFast.packedGroup 6 0x47c03584fb07b9047e27689b314de27840258a7b072a29fc3c6918114f102f6539804b14f626cc53e8791017a0c8c08f8a6f0bae05dc32280c903562784432807317ea489c53a82a1078a11c415a924d09220e8c46791c914f211d404f42b5936601cc1fc88a88543486443a83f2835729bc53e817705421d8c0358a1f019219140258a7b14de1e442778a7907b206ac2388a77082e22c2150ca6f136601ac50f81e9009629ec9eb84ef14f105de53e804b14f626cc52880b727aa33f448089e10faa01ac50f813183d2034208fca730262047a0a0c22b05420ad2098ca7d017a29cc09889e1065221941f483232606233446488a7104e05dc53a8b33243212441e286930282191406484730e260e6e04f92268283012c53d8141136505de0258a7b13664c945fa820d028104c60358a1f063611e40258a7b136629e4a1b88cb110e29e40258a7b07ae11cc3898a71082e05dc098431b80960a1a0a0d34914a102f653980bd07d229f40258a7b12b626cc0a089e103da0c6c53c9303039e0a6446688cf00da17542e888a711fa137453a8b3310ae48643338967074a18a461e431b94e611e405e4141936601ac50f81e9017a29f40258a7b0282047c14ccd23268a1d9428b4141936601ac50f81e9009629ec23c8a79268a232c44382990c5e192c52883d708e61c4c0a08a70853329e44d9806b143e07a40258a7b11720eac0bbc04b0c4229ea08fc47914f102f653e804b14f626cc53780df017a278206fc5d70f22037c481891d2875037e3eb87eb086e06fc2f640bd94fa29bc05e80df08ea29c206fc06b19d902f60258a7b01be29e2035c4ef00d5012e02580bd02ee29cc23d811e82ef26cc0bb829914fd05de1c780bd02ee29e402589e114fa4c0c4648827063629fc4b1828514da4f64528431b93660a6605c829914e202f453c89b3009627840f6834a853311dc5398299090229ba0bbc0bd14f2012c4f089b302ee29f43c9831b14de01cc14c83a914e611dc538431b817a29e40bb8a7d009627844d9847b298629ca0bbc38f02ed0a6605e804b13c226cc03983c282ef02f453c8a1f00960e6a08fc3f714dd02f64d9804b13c21214537847d14e6033426d8a74809713bc0258a7f136629e40358167143d012e2778a7900d6287c08f8a6f009602f208fca7913660a6453e935b119e1f4c08f8a7108ee4954539411f877626cc29883b1016e102205ec55300d6287c4d9848108f629c4539853101720ec2025c7890f261e3c1dd8a7d14fe29bc3568481222e0fa44d98a71143e14c40f48a77009611ec53980b90832127422580bd075a113c0a3859b2252142c45a88af11262324231875d18a9012e5388a1f14ee05dc53d879526fe13cc1cf8a1e802329c453d840514ee29fc294861d00223b54810401186ca29c453b8a7b14fe102c52880c91366503c50f84050a521c3430e878d12b60604025824304962eb438980110aa607c44c2834b22760a4c1b98551091e232446581bd016a02cc314862b0002164c1f488af1042221c286849504ca24cc228401194ee14a438689b314f2018c0fa89e103c611e4008831b14de01cc06787cf110e23d4228873f07661a2408f84ba8097012c447440b9366503c50f8523239a018c0f689e08097511ca888d070095101653b8a7f0a5218743c689b306da45dc8728929124e18a431787d51116208c47e8651071a41cc13482670686033c20e8033118e437c124436594e226cc53d8a7714e64e7444688f706ca48fc53f4365936629dc53d8a7114e64e7444688c9180a29e444b87d7048e0d9450f43e781721292035c06b09e629ba035c5e914f226cc1f483bb0aba1014467806b0fa60f9c8d8848f08130a14528415d82ba2e021f3c05707cd101653c83bb0bd246444d943f98fa6033a1fbca79077626cc4f0807323920f0c4678a730fa611dc5388437077626cc4f080730752472446687e7037e17b4073829314fd0ea64d98a1f075237921f3c27329c504d638d81351eee29f209aca7b048e0f9c09a8a7287cf13bc4f083e589b629d44d9913f09d629ba1edca7b03220f6453783d7832229e44d983db078a17a453c89b307c629cc1eb8a7507be14f21f1c45718710f7e36284c7037e0ae21ecc3c514f229ec4d985e907b20a6453e887727ae01cc3b289e1057206fc26384e114e90f661ec8a1e87bb287c53c89b307b7435453f43d994fe29ec53c90d513650f0e53c83bb16a226ca1ddc7930f1e29f41ca8a7e875b26cc4f08567075a10ec039838f075229f43c9921c875b26cc50f847b090229cc53880b90a6225da1d4c3a91366287c2b380b914e611dc53885310aad0ea650f89e114f60ea43ca9303242a315453e8a7f28fa29da1d5c47314e10e7e2a9839e8753233c1d1c7d3019e26ca1cfc3c314f61e544d982c9073e29c4298855b1196221c89786210762189c22780b1082e22f21cfc3c314f626cc4f08795020a4604539847314dd0e6e4f089b314fe43543c7922114f64604539847b14dd0e561a3829987d20a621c7c4f1068e0a663cb86ad051703c40bd41d78d5a1e5c3a6829903ad016e46287f48083010414540398072016a1bccd4d13890dd65d380ee86d719ac91b436583d2477a04ec9e301390b1e0ae82c685271e3c1b5403980720a4a1b1c11922090c6e076831a86bf010470b43598ebe))))) (q (q (q (ReplayFast.packedGroup 6 0xe4420a834f1aae3ec208fccf7082a355c6fe410f8cc2011422080db04ba16740cd801b1c8a10546ab8e7c81b7198402380db059a0acc16582af04c2070c12e810f1ebe39147cc81e51b19043e50382111ca5036e1578261038609747b58211140e3b8a04fc661013e070c1308661013e070c82886611fea034e12d8f96813f198404f905108aa011204fc04508aa167402386611fd609747c3828500464a3c5038d0b17760d0c1a78e8b0b064cfc7dd87e3100a20c414882fb05fa3d443bd81ad0ead011e0228459008d01262fd8607266d011e11c8649008a12040be801f0cc201247908047004611044cf8d57055e006c68d82d105ae070c82f83931b0e088a024c0470cc2008c02284410c92027c1168239050a36e401a811f01b60e3478d83bd10ba42140878bbb009218043698f2309563c5c06984551e1d043e32485fb0c6a1c9408786d31e45047e023809f0cc208e46dc8035050a0114220864903861a545dd85fb1e361cf410240db855e00d417582dd1e463b4433489451e35027e023804508821984130825d0386006c06d8e45050a436c04f40db808e011422090db0cc209840e1801b04ba011c01d8023008a1104142809f071a0e4c7c88191240a291416b934110ce3e641a987e109563e3406e8101028e2af4186819c813f268c049801b008e008c02284410cc22eec9c48251069e043c5f98d56808f008c33090371dfe098412e81c31f0208e414293f30036268c9478dfd177639f41a1834f1f62036c04f903905d6043a022c661026a009c0e18047008a19ac34a81a0808f198409a80270386011c81b82611dfd011e33081350036009c023837f038611ec1f4811f1e420b4496b411f83861a5413087a703b601aa087c6fd0cd9027e36b82c10a210276a0b8ca2808f01ac09a8285008e19840879483004e1a52023c1350472011c035400588ce0014243809f013a07ca023c6610c9205f4023811f133e119c00284870f421ef208fc661096612d474c86611e42417c82d852d0952415a023c6610c9205f40238003133d011e3309051008e047c81b41358cc2192403580a52962058c0be8135000640dc4cf820312b104d60b180a5296201ac330810f290a04d20b1c47b00d60e8409ac649026a05f405282850cc2000c4cf810f2906531a09ac661014a09041428003026a198c23d8cb71a0e008ca7087a701c6431c0ce92df008616242e48315032a0bc435581c2826b07340878958823f110c82d40fda81e2c2a06fc567046d027e04c94f280f70b5c088406b937a01ec03588a90fa603f455f8073019d01ae00884eb023e01ac568807b013e2b64926849101be204c0a38d17078a04d456b89bd157e08fc066894f159e2a4c06486450e262eb491340df80d62b4403d809f15b2493424881471a2e0f1409a8ad7002226f40e984eb157e08fc24480df0c8a1c4c1cd8aa0826b01ec0358ad1002226f423e8acf019a121455f407b80f6004208fc011023e11f4567806b15a226f403d80cd09d62afa08fc09f15b22b6c3c5806b15a200442a989bd15ae047c514806300f603f455f823f2686175c03980df159e0f4c1508323142208741e285ad2855047e0c880aa81fb13ac008409f89da0042035c4db002326f408f801108f62b3c56a94c1137a2b549ad80fd15b1004600884f3023d0046008806b15b100464f8816315a22b544de811f15ae1e540f8855d119e1f4c46688a724a20fa490c80111526455c92a93848023494452b821d002226f456a89f102c62b44599849115ae1e540f8855d119a229c90c83c524a2295c8fb8acf0e26027ca23401193e226f456a81f100222bfc0738135039d058e26e811e826b039c4de89f100de01b456a8ad70f2a047c0f8806b15b20ae40828299037e02cc92e84dd13e22b5408f8ad92606233445383e912e225d468b8ad1103619fc59940118916116c56a89bd023e28a40b38adb13e22b5c3ca81f1273e0ae446688cb037a06fc3f387f100d62b640b18011026a141c35c941306da066407b84930922127c99c413595aa26f4514816715b6454c1b693db1c2a1ae45498029265d047e247811f137a2afc09a807309ea27c209ac11f050a295c56a89bd157e0e5456d878f03e249d483a411f891e26f456a8ad926b6233c3e981f1050a46c452b40fd937a2b540f88ffb071e2b6a035c4f1091d012e0358a79009600444d980b9057229ea035c0fd0022012c53d862d136602e40358a7f09de11fc4f08a6f072a178453e406b80d6287c4d9804b14f6451c00840fd936601ac50f81e90022116c0258a7b14e20d9407e813507ce29fa07ec06b143e26cc5388011009629ec05c8a790f2a0df2035c11f09da29e407e8a7f136601ac4f081ed0022012c53d862d132e4d1208fca7d023e01ac4f0801100960f9453d411f809629ec008862d01fa29fc03589e114f2265c98140fd936601ac008804b14f6091c53c80bd8f2a0412008ca73017a047c23c831b023e11cc07e8a1f00d6278408f83e90dbe00441c78a7e802329c44d9804b14f618842f48a790e5642dc149852f0bd60044465806f227a1364315882123720db476a893704c903f608f8177282e0db40258a7b14f21e544d9847314e214c407e914a82ef29e40258a7b14fe485429988cb110e11cc538861d089e105c1ed8712823f012c53d8a6f072a) (ReplayFast.packedGroup 6 0x28848a993c2843f154c07440db93a6036c5a0879523350866013947681bf18b414640038006037a106c0030ae9016e001805a840b000ca52408f8006023a101c003052907ce0018b2883c3000c5b241dd80062d6a0eac00325f9073600195108383000c45e41b58006087a0d5c0032a4506a6001947e833b000c518419b800640220cac00315fd06260018a9a82ff000c5a3417780064e9a0b7c003257905ae001864682c7000c1434157800612320aac00315c104e600189c6826f000c57e413580062bda08fc003154d04760018990821f000c4ca40ff800627ea07cc00315d103ce001848881db000c24540e98006123a06dc0031685036635c82f681a702bc309822a817f07d48fe40a5934a2c7204ec57702ae3c92040c4b724c501fe3e381d4808b0db404e4037861a1b3a015c0811391008e7758eb704be3c2200fd46f0de100168e0838502f5000e1428663008a00ac240848301b2000c00f89b1138a00142fa89a700460c8c0aa89b7025a01fc9818ffb006e27244e583470a3501fe46688c90fce223493c9234806f4c0c7fd89c901e2272a011c02b0902120c00f89c5000a269c2fa82851362000c0c486612962083489a882d11a24c0c7fd89c90a8e272a002c02b0906007c4e282851362000c240818901b2008c9b38037000a04dc09c89b701f22702011c6610cba00ac24080d90312000c142801f136202944648483138a008c8c28897105e44d410694b1006e26b490a80d280470f1c4e0855d09d21e4c4e4401f800600ac240818901b2120c142865d0cc202e400f8a5f0046018c05282c9017d008e2fa837920ea1f34413888d1b12461412183c508b2531a00fc003017200ac24080d9050a011406d80e900fe4724011801f03c103a64ef90d10f261e3c530839514c5036e00180b9005612040c480d9050a036c0748a1b02ce298c9b4839514c103a601b8005026e04e452940db83e2000c05c802b0902062406c865d0cc2029405fc7cd01a10296413888d1b12461412183c50632531a03fc8c9119e22343e9918507de3fca001c02b0902062406c848300060a144df8a5915be02dc03f8a2b00462b943c790d113e609cc002407f937e059c5729369072a2b8a015c003005601fc0118ae480ff000c142802b14b226fc05b806b00fe2b7c936834a80ff000c01584851582070403586230cc232dc26d81a307c2267a015c06b050a011406d87cd0f9e2234443802b136202e403f8a5f090a03640528a5d083211841f5844b089a286c311824714c50296142802b00fe297c24280d9038201ac0018661004602ac65b952914c607d40c18623034627444cf407f850a00ac4d880b900d607c41a5802314c500ae06d87cd111a209c03580030c6202fc9ec8271226a441c8c291bd0486083420b80e9090e03b44e2802b1a8601fc05240ed841a03a4035866101da07c41a58023156e2bd41448241004e32f2076c465156103a6022848503820364a5883ef004e371a072c9f900c628ba06dc0db01ca477c0f681b5019e0a14022801f0156018c2fa89df13fa121406c83ef230a2244453934b09b627d2072c2851362271424280d901ca269c00f89c9095e136c4e040e580c602aa06dc06b0006154c2439255005617d414480a511921554069c023139500ae015807f014a23242ae879309fa2722052c285136202fc318865d0cc6209c44693d904e244d488391bd1372090c10689c3082e45fc67194b10cfa03cc19b893c8057269c14289b100564c0c4648827111a4f6488391bd137210fc4e1402b850a26c405f83e9008a19242ef88e31efa20d44e480a51192209c44693d9226a441c8c291bd1372270c856802b082e1c9c0ee40a5886a0e3c4e54003800611f41428023003e272c5318afb12fe2c02001c477000601aa002c03729c5000e0d1847b01b2011400183f10c46062423b8661133e11bc002809f815632dc01389e909a2326a002c66108f603640c4899f08ee0a14331834d1fc632dc074819c8007188c23d818901b211dc33082850cc6000c4cf8dff000a382c2218e10800711dc001408d88aa457a02cc36d0682328c28a8ed50d5607d41b391d7157101261c98218808f006c1854045808a120402284770c9205f40248047008a198402c94b100ce11643784059808e0162024c049011a008c1c982af01b60114220866108b2355c81b408d8cc2036c0e180d3008e198406d8ff703860b140248023008a11046518a35082a161488582f1052e40dca5882852576267c98240498046198406d80471fee011405280a10146120ca5882851c2605bc02481c3058a096c7cb80e5251e44449148181023a06a423b905b1d3205344f2801f052e4f0c64e8941295e05fa024c66101b6011c0528e130066011404f8285009252c405180a103223fdc22081af034e06b482d8e9912460474165814d005a3e5c06b808d213203fc2b487d9210a226421388a108b6415c07685b081b7011c02286610b3a09840e180db04ba043c0c880a50142028c0d781a7035a52c41428923005a035c08e811f1ed5047605180a101ca160c61484770239047e6e68e45029a4262087c045008e05ac022844101b609743308047021e3dac20a8d571fb5043e33080450882011c13081c301b6008c08f810f07220e4c14294b1223a097409a8f5f052e0b6433192de826b)) (q (ReplayFast.packedGroup 6 0x9ba0bac359009611b4085416b812a02a4021822d0169059e0ab842d01d1005e00b89f0829f1e3430f908682371914064819e81ab104c0d840bb8c82055a05acb7905f2012a03bd4130095005e07f89a700ee005c31089d513f2006400289fe80331e3429a83810355005e03b80b5002e09544fc81f513fe00644f785d727a623ec48a84db13ea49a4348804b0242254a00cc07709d627e200bc077002e00144fc401793da01dc4fc80b5088252a44ff862101aa073400c81d502c61b7ca2384790486005c13385d7104223e49e9401981aa02d44ff801908f2053a00cc4410c4252a40fa80b513fe03cc05d833100960e343489029196e006c1a4801907a9035605a8163295227fc31080d50236053e4f785d727a6136c4fa91ed11f5046e3c886df134e219400a85d727a625244a689eb11f6240447b88f90d8e24543ea854310421b9c067862b0c5209a4347868b248e186206ac621016a0e5c4ff870f01aa11e44f940d58f2218b40a7854481770fa405a844129521e4431089a703223f3c05d838d08f250741578111209e013c84389f2816b01dc4fc84ed13f901de0b18553088203b4220807709ba087a03bc9f5134e110410f8077114a2324a1b4077934e188467683e900ee14bc05a841701c603542788a19286e232c467888702ce113206ac9a703e20f7c2788a18816b032432285530882070203bc62123b607c43ca913309b242041d88be1119606fc05980b500021d9431586291042221c06a8451089e165408d841700ee13220b3c1f10f2a1f4c47e80d1019e194400085d5185d053e36389ea8263104c11784ff04724c92091c0e32355046e94591c5085503560fd81ff04c902ee20983b4816f09f40b540af974601346b0401da22645bc0f2910e800b13ac00286b50f36091c0068163051e158426d80b7004200741e080bb044202ba00ec6a50d5a1d240f283f50236074c00e40b7800a1ae40b1828f0d6a13bc3cd824704ee02dc3a4838b196209340f182a7223a174c0a240b78782470438c8c34803b190c9da4005800a13ac07984db0ac21e6c3a687191866443c88b857f048e13bc0b1817b016e2eb490b84390e26007493d8331193502de48f81dd11ce10f2002c2470ba608a405b81230afe04c412380d504521e6c3a680050b560c5c38c8c35057608bc02d41238462048a098c24705d2065a091c24708fe1e6c27682d51866065c0028123186a290494c40d588fe11d406a801d1629035623a847f09de1e6c1238d7109b61dc45bb83e10e3a2b4a05bc79b106e30cc25d867d29e900460988b01139202dc57c801102ce28ca008c131160202dc57c857d026e035400884d50a5e42dc465888711ea113c20b915f0e8a2ad206ac183026e02dc57c87951392128c0a78ae322c210b48ce916d01aa1dd43bb8491093e0bfc2388aeb08e60f144ee91c9119a229c4bd84c3153a04bc28789fc829f04c458080b715f215f44e48d1d026d04c605b8af9139204dc09881751466467c0a791aa82eb04c405b8af9139204dc0ba818d0262072c09b80b715f21e544e48187033227f48c08acb08e60414571419983a2071c19d833f219506360c8819903a2063455a929d071615fc8e194ab0376138457581b309562eca0ddc04b13fa523c582831d153906ce09880b715f2272409b842d15c6482c2798aca833304c409b80b715f227240bad14522ba053e20b845f15c504c605b8af9139204dc00881310096053c5198531085d053e05b814f09e603a20a7d1ab026e02dc57c8795139227f4073919b01c62b2a098c0b7002202dc57c89c9026e1ae4a22941314660db42989152816f272409b80b7156a04c456c81b31466098c580879b251a06cc51980b7253a012c55a89c903d205d41cb84db09de2bac4fe812f01f606643f987ef0fce108c05c8ae308f22b2c039814e836702dc0d98247071a006ca3b41b389de27f426d8aeb025e27240f681370262091c580818303ea05d456c80b7156a0e5c0909477239a341c65b8a6107ce148457180b108f219140f18145043a489c2af942b1346275a0bac137026202dc55a81751466091c26a81b3037606f456c84db15d6091c580870f026e1e3427789fd13920ddc96484eb01a21d9456587d10f9e01cc3f388a7104223d4262814f04d205848db413189de27f423a8ae30262272423f80cd159504c626d8aea816f272409b8727031a02dc23a8ae30a3e02e420b9151112e1f5c10c8247026228ca10cc137016e11d457189c9031a1c9c28f841722a2223447b862d187a2c0205bc137052a2c043c68ad913920864530862f016e13bc4fe81ed25910a5612380aa84332b640c68727139204dc58084d5052a13bc0fa916913fa025405481ed2086010c1f3947712a60864571804b0192031c852831324250a5609b8b010f1a272451990690a6a06ae15b89011252456a071c4f3052e091c22a80ed23a2058c23592270356038c6838cb721ee0a841c489e9054a134c1fa82948543039c14b8f6c83af17dc0eb86ad0f2e0ff49838316852f095487a4295a44643d4a4c8247014603b40d582938216012a148d0f302c50a365bd93ff03da4cf45c39289262202e4362908b284e0342144c73d0e760d7a143c25313d1034e35380d2850b16fc111911d24f909c633a86dc84a30b74852423f80ae0a8a11bc189193a) (q (ReplayFast.packedGroup 6 0x1914064819f04e62df202ec68100b901ee1e29453031230dc9e1814f1281017602e80d5047e002202ec2390226018c05a867b007a058c00388b3193249ec88e805d25ba1df43bb8ff11bb501760b182390226018c459911d196e017408d8009000e055ca3a8499264a00aa033c1c3061e469407793631ffd01161bd8a32808307d41c84009959613b40038acb008a03c410a8041047608e40048dbb1d563c8402f870117410026565804501e2010419e82390476012c10a82090012006c03340099596010419e804b0412011411c80f10476058c135941f00120ce410a82bf05ae01ec043805f0e020d7a043c0070e023d6203dc38d02c63f0c82f90a524ae2c7c37e81ad04fe4a42033c0071b463a6402f8e3680832b2c02280f102c609ac10a8191000e01ec006823d013a019c04c80b500960e0c04f8041076a3ce40888ff9009a05842828fef100a079c9504041808a064456580f1042a01ec006823d013a019c04f816304d6001c045835f1eb2010402680870aca014a045c04503222b2c078821500f6003411e809d00ce027c2e7808b1b462fe40b08dff09523832045c5a102c609ac0038619100a20d40538e37029a022c5a440a782fa01349f782170b6e348c563409f80ce001c6dd8eab1dca38b4026814d209d02760788119013a048410a8ee50bce17bc003941f298a3bd446c817f071a42940ec83030281027600680f1159a0854090804b283e06bc6e782cd205101ee5658045000e090403d839d159613d400382b080f7058c0788215000e012ca0f8113018e01ec852805a80f73bd47e782cb061d011606a804480cf0274772807b1ff1017e0b1826b0b6a3452022cacb000e017c120833d02c6011413584bf0013001ca0b81c300e2085477a8f431c7600245d1405f8b9e003411d818f042a019c5b890211472017c4a1406782fa2b343c68215000e0e441c982af00be28e45138f1d1c223d5482e804d0b4242ac1b9941b161d017e0b3915e80b7511c0ab400782c609ec11781cd036a0784003805b00be341c05589e900ce070427c84e30289019e04f871301e5017e00380a902c609ec02f822104ea08bc0da822d03c2068c006805b014e035c0658ce301fa531c64d8067099e4c5423a83f5040a2c84270812481fb058c0be8a2701fa055c48f8713099e0fd456681eb158d03f60028475159a26ec0be818b1a3a03f206bc00d02c6088c38994c701a7055c0be8005159a26ec560818b1a39029e22081a3000e006c0b1822104ea09ec0e681b5045a0784054805b07d2029c065819113d200b4139847f08e6035c09e80d30e961ab413883f481a717d41c682af02c6042c06993c3128208940c440d382220edca1840a787d2110400380a902c609ec02f81a3003608bc0418275039a08b4006805b01a606444f4838307fa09cc23f804b018e042c180886511aa5004a188b271ed2029c0278d5f17e22174431861f0c9a3df4460853f020a206a069c16304ea001c054827b00be338c1f484410346006c1178083039a06d411681e106da003402d847f08e6034c0b5838502de13cc0b181071f223b6411b85b310b505be72b8f6882d70e4c3a587490cea1ad419640d387fa338c59380d31bf6083465040d387fa2c9c1f48163055e0e1427980d3020f14ac0858a4281a73b649828f0480bf0b9402f40cb87220e2c35b80d2800f08b4003406385e2083c0254007834602a4006805b02c60784117869f04ea001c03c806309de070203ccdc7069a0fc434a81c31f2e096c97c40638152068c117816304ea001c22081471b8e3db400693f7069a073402d837111fe013c42e8867210a203c03180791dd6041c759407997320acc100906b1eb9018e02d80a9001a08bc0b1827503463db40038dc7028e4fdc1a6844100f20dc400588ff10ba421402784ef006a117401180cb0e56018c7888ec1020e4b62031c69505de15ac5aa93f507c6018c16440cb82c609d405481a3045e371c00693f7069a1104003814706e2013c7b6845d0046016c34f800b11fe2174842860504d6088406582ef16aa041e22d83fa81973c44760860725b2092422d8343240228d40838ed4800f058c13a80a9001a08bc34f81cd03c2068c02d8dc7000e0d3401a8f6d0382032c7ba8441001a4fdc1a68163096e00bc84d8867021621948378c9d0d7253dc61b94190326162a085c16f09be13c448f40cb829a006c0174007845e058c13a8dc71eda07340d1805b000e005c0a6802f04da13dc2728aa0800f00140b18275044208bc0e681b5034602a4006805b088211d423f8067298e53140038215055e1ac4351829d0f3e4f8c1968725235102a611680a9016f006c05a402d8146028401640a98036058c13a8221039a0784118822d00b6068c04c8dbd0b5602641a986130d09026617a8292812b13cc07f405f83ca07341c981ad2419016e22a80ab00b618242e28469016d016e02d809904f6017c23580ca80b702a4117822d0216003451f809513d2073402d816b0eea1dac3a48a01066a1c9c35d838c82d7003402d816b0e9623840cd416b8cea0efc3798982815308bc1168a3f1b8e3db404a80a90156010c017814d0546005a085c09528be341c0548b0923a205ac0218027035a069c0b181cd04621a7c0ba876b0216012c4a982f525422d2c28e826e82170abc08582a92426) (ReplayFast.packedGroup 6 0xc4417180a3004d00ae1358115007d005600a8147002209dc1358009003e1f1c19d833702be05b40b484970096316401580570086175c0ce402b800e068c041802b00e20c3c0578f31057e3a8a015cf0b06de19e4554401f8022009200ec0ff00e604e200ac011004a002436f801b03460054126801d0662012c00f800500561dd4186836700b231640c08071061e3abc1f892e0805709dc0088025002a0074198801f000a012c0d1801b04f2002436f800700560c2458894710642361c98a80bf0102328c2b382150ff100ae00283310392158ca4790b5006d007e13c827700121b7c00384ff0b5e2ab436d835d03f20efc12a808e803b005412681a30022009413c80090dbe001c1a0801d09fe4cc4173801f1a5a02ec115402985862e8a00fc01b06b60d8406c808e803b002436f8011004a0d0400a801b055e00140d184db017e02ac88e801d003e11d41f0401d842a2dc467693e2802b024c00486df04ae160c2c48015003a136c36e855f02b1007600486df0022009400a83410346006c94980090dbe004401280150682024c12b860f0b1209e400386b90802081c01440158126095c2c4857b034609dc00880250036002436f80070662005400284ff0b5e2ab40a181f902760eba00ac04b00121b7c35e8ed52946070c038908907e20852008c11304ee00540c280110472018c1ae803d289e0dac00a80110472018c1ad80b5003a00ac08d84c109561462015c713095a055a00ac011003a08e413b80090dbe095c2c4811300c600544d58c99055a04c4a3a8584802b07440e390f50022007411c827700121b7c0038063016a125c24c80eb09664c94a4f831f27664fdc25582c70d721464a0380f30322110400a91a918de1a34a5480cd15da0ddc5574015855e0c140338014802309dc2c2815d0d01002600484ed0021002600484f500210026008800900820cbc015404182c619140ab4009801200440038041067a0ac2020c1630012004400380450082090493d806904f2485c02888e1013101460048011214a03c46d540418082058a022d2b90011010602a80110012058c13c804106ae24c2020c0110012058c13c81170f2e0a2a015c29102ad00a6a158156804b001c120401d812e026a004c01d007a044c0088009000e08e406a809100c602d41ff867b0df61bcc0b1823f00a2326496e832705510076003801d049e02da00ec16303460044004823b0e021c1437c833d067201e402880e100950046003816300ba00ac0208011003a009413b824f0052011405a916f0932056a012c00500a90076020800502c6001c02d801100ba00ac020800500ca001c1278099048206a416a816304f20d3c12b802505560074930406980aa058a032c163000e090416a805504ee45940ad401182c6002402e8041000a08ec02a802b0676004402b83370092010a02ac00700b5012619d816304ee32c43e340438096010c0384041802200ac02e8009008208ec02b83370676012c02483930087070c1f88169061e0dd416b81a30ba62a0c58f8eae808301040158163000e010c00684ef016e0e4402a834f00b501568da8392808b0bcc831804a8087001c02e8240808300ac02e94e309de09cc074401180560174004836d00820044021404180ae0cec020401186da00ac02e8363026e001457c879513920044015805d000e43fc0228a33145a012c08180f722120da4127931c80870d8c8344041808a012a015c00900ca010c015804100ba01c412a804500ed010e015804100ba01c487f80e7076a15fc8e1813b00363e4c201948e80570174020816300561914064807120d201a402a83b500e2058c003824f081a02d43ee80431c22094c1448c3680d3010402e8163000e00aca2380090476027c23a806903e6262c4cf409f80820174038801b04760c8c0b180070056511c00480e90882300c099809f1b7607bc68d409f84c2080c6db873d01b501a603890690036058c00394470c8a07d4a3b847503e6262c6dd8d1b05a2012c2af895306622764a5082068057010402e807102c6001c04f906901e6055c0158dc704ee006c05194751f2605cc28a829b03020cc4034868d13fa31bc11983c503da02e49fa8521025a047a015c0f30082017404f800900e241a40b180070142028c6e3824f04ee02d43ee8245005501060208009015200aa02ac1fd026d0106052804106da01740b1826b0012001c22d86450192511ca158471069e029c25e90c900aa030c23a8453085a032c1c18385148608dc6f1823b0af1032e2d788650769030e074800503e501560038e051b8601542dc9392814f058c0208011000e511c32280c908e2526c27f40a5801201964e4807313f901060d18163019609dc053823b00ba002406b84ff000a01040e881c900ca4c5405282eb06622732052c04b07260e346c390a51996092c0ef404189fe058c06582770082485c052876d0186237a06bc163019609dc13c80a70996134426784db01ae0fd40b884bb291e06946d540d782c609e4003840102e20c92020c005049601044d240a5800a066c2b080a48197058c01080c7800e511c054c4db02ad029e02e8163000e09040538007140e1b8ca2391e0814f01740038241049e0b3c14284ba813f00140ab405d80ba035204ec4ef02ad022e5a5809880bb017403ec07d02c6021e277815701d2)))) (q (q (ReplayFast.packedGroup 6 0x20543e480151e123c04a4380df006a47646638b8a802b2e8c41a8805102a1f243d68791064600cc105805323aa0b4c16881ed00363a1463f92f08023007c4d34009800a000c00489c501c6058ca898adf017204d4316819101ca07b44c6898902462bbc2098007034603443e687d30faa22344809167083e1084208801b04aa075c9fb808315622be41cb81790e2a05dc1e78425081e174409486c08007000c0b1400981c6001400381632a26101c1fe80ed01464f740eb8001002a00244f980bd01fd002600a816302be423c18380b105720252000c001004602aa000c0210022007c00c8795028e17d40b180030002038ca898ae312fa073c1a281bf00124972000c011003e0064a1b88cf11fa1f4c46588871042233448a8795028e17d40b1800308260fa40038345019e02c40df800124ba008c0358195228219443b286270c56173c141824304ce09941b682d123720904025908b066238545fc8e7f153d008e0b1800308e600643ca801f0022051c1a281bf24ba50dc46787d3019e00840b1800312fa002626e80088043007c00c8795028e041200cc01f028e058c0018413000e04dc3c980210646041400c81548043058c00184dd026e1e4c08e810f003e051c2fa80f9025e4d6c0e7925d1666086c0828345119a01bc03680dd0166229c3d48c752431007e09c89c5003e051c2fa81630006001c4d684f100420c8c9e193c701ce16b44e58c6f1372187c38791f7088e26fc239806a8043058c00184f1139200844e0893b127e0fa403a402182c61374001401f828e17d40b1800307d224fc49d84f109ba27244e0812f0d8a131c03a83c506561e54a7788cf11fa058c00184f127860c8c0f589cb1392104c003804b184250ac4df8c1b079d007609a89c50646005c16481630006007427884dd003e012c198814702c609ac4c4898d15be2be45738a99017218b49fa8177073225442f1943f07920f2c10b87d10f9a186c30b87b9108607dc400401f828e03ec56f8ae7017204bc0a885e2803b058c00184730155005e00b8163003a000a00bc16300060254010801708e6007a010c16309e6000a00fc795134e04144f9401d89e627e200cd44708223a2200ac4f3134d004e5ff8db28023058c001800706464f72006c5f501fe269c4ff8d1d0c3e28248ba8a0a801301b40a5803115c62b7c56e897905320ae459983df170e02cc33f4003803e000c00a823b001a006c17c4003803e002436f80070036008406a801d002608ec16a869d000e007c01080d5003a006c009823b00121b7c0d485d3223a068c00890f321f6006404e80090dbe001c0018005190a4982001c0090dbe43040014019876a50c41f68b268027008406a81a3002609dc06380188027008406a911d034600440038013288e531c66d8282802700844088093003e035400382410676007405585d30036068c00486df0026008c27f80051a1601fa011c4db03f2078c1aa843122c9004e26680128043007c0d180090dbe0e241c180230d02009411d8331004e0284051802113d2091400c802b83362e32010c025004e028c050801f05ba08ec01186810036068c0088277018a0084a634025800e007c0118681003a0e0c00d81a300121b7c120809903520b5461a90f3005603140308bd3004900ae0d689e9169603ac09f8025805a0752011c1ad003e0e0c00d80090dbe0cec011823d035200341998b170115008e00f833b000e01f41204021800e511c0108587099603d200fc0230346007c11c8011002a012c00d802519960844a63949d0031009600f80150046009c00486df004a0d040158277012608442d784ff000a0e4c05182868057002436f8023004a0d0411c801f002a068c0088007288e531c00c8143036e07941c98d87271627a2012c023003e0054008805709de012402a4023803e00540038241007a1a0404380d4803f068c00d800d00121b7c16a81a9047a08ec0258011013202d4989801f21e6055c002839303ea2dd4113810d02220b5c976401f84f2001c1a782ab04ad0076175824e802b004400a81a30046007c0038025003a09040088007022614e47b6834d005e11041f580c10b320bb47754025802200540d18023000e009408985391eda0d3401784410182166417692fe804708e403c401d84c20044004801f0346001c00a94470dbe007406a8113007a3db41a68063016a0fac09d8023010e01ea00ec25f0022002400f85d70346001c00a94470dbe05940ab94530042139c00e81890769007e00a8695002a06840e1401980220084a63401181a6002436f802b0022002411d800d0b9e05f44dd818b05322b1c0028475042a2b346e782db157e3b941b68fdd07a24b5a008c007288e002436f802b02fa004400a836d1376062c00c855305324d6c074801f119208544268041144e08d456281cb0a320904024932c8033001ca2380090dbe00ac5638019000a085401f8ff6803f173c003801f02ae511c00a801906da090c0be89bb038a50da020c24307120e1c14b91ab0dda012a00fc007003e016a01fc0070b9e007ca234019807e2b1c00a83310676001400c839103ea002400a86df09b62cf42af8b8c803300141b683830ace2b3410a817d001226ec51387f900320234035403f802a004413c8277000e00945638005071a42941c9835704960d540fa899303c6) (ReplayFast.packedGroup 5 0xcc440288351062004c1a18281174636746ea91bb1c01004e049816304ee0e4408480a3048a00aa008c01b03461674003884904a238d4799804b04160bac4058f4b11e619a44908f46801b002c00a8007001a068c79d400d88260054038800b01de00cc0e181b9000e0904279816304d60fa45d1805f106a1b7c402820b055e0d040d1834d02c609e415781a300364224187819b0cda3abc01b92411869002e00a816304d6001c00680130016070c0148ea2801f00441c9400b82c609ac00683e909e6001c20982410026002c014804d27f2006c0138e2b088223fc42e883504260bec55e8f2300723b4416e8dca80174fe40b1826b000e3aa400d80271c32110447f885d10ce18143f0801f1d3e002c17582dd1d5a00e4750400b8c022f9c01a8393071a06441a182490016003c04480851abe04040f681490a41007e00d8e1902c6094475080391d5a33641758010802700340038413048200540b1826b07d2004c0e180291e4e006c1878bf91e8a007c025930505c21104222899b1e7d007e38093f3002a13cc00382af057e313c3368f3109d630d41ae830d011e0efa00cc8150fbe1402009c25d001a00d49fc8007082609040b1826b07d2009c220930511fe0abc42e8393106a00440098bff079a0ff47c2401387d24fe4006844111fe21747be825d000e13cc79683fd1e56013c0108b86801b4fe4003841304820c8c00a83e900e2004c01d825d004e110498283b910ba20d40064011804e028c05081a727e6268c13b828713250036209801500e20abc1c683930826005403884f302c609ac003847f08e602342fa8011001a033c3e887e702a6049c096812b13d2084c13b8dbe80274fe400384130482104c0038da70766058c13583e90036009c0418441077221741fe8835002500561fe841103464fdc0b1826b000e104c1f480150266006c02380191b76368c7028dc305a2096200cc00704c236cc6d38db9074e2ffc3109192802b104420981a327ee001c120836d09e6058c13583e9002a09849fe8019003e3a9475385b30046206c7be885d11c623fc31085da804710440d193f709e6116c01084eb01d900862d9803507d2110423f92a317e218cc0bb81050865007e9fb816304d60fa402f8ba30f5a1e4440a82c30c3e21c477c8b870036020c8ea80b9068a2bec23f819480334fdc0038f070d2a3bfc75482df270a11043e181da802b4fdc1b6816304d6001c00a90371e423d5c822803b17fe20d400d880506fe0b441054015a7ee0c8c00380151e923aac7a7803b003638dc1688bf90416201440688071efa1f243e0828c802b001c9f5816304d6017c5d187ad0f22)) (q (ReplayFast.packedGroup 3 0x18cc157885d0dbe337a008c0270882006c0b1826b1746017c40a88350dbe1f7c40288ff04160abc6bd8393071a0d04007c29f035a028c1a8400da7ee090477a8f211d563c046dd80271746110415e400b800e104c120816304d60fa4005800d001e00440d1801b004e36c477f8ea50106017c3d680af0dbe187c23f800115f500469fb84b31741003e12e859d001a002c00384130482058c13583e90346006c0138083088200440078e411f02372402f87ad015e2e8c36f861f102a20d4461880508fe082c76c800101f614fa007c16300260abc007401382c609e44d182511262068c00d8083004e09ac025820b05d6) (q (ReplayFast.packedGroup 2 0x2e8a006c3e90826001c0b1826b002a002c0d1800d048213cc00d8027088200447a48e37260a2fe415782bf1eb20e4c1c68f35001e2af2008c4130346001c120801b01060fa40b1826b002a002c00693f709e6004481b8e131d3201345fc801920be02b41094011804e11040b1826b0b6a00446ff93050772) (ReplayFast.packedGroup 1 0x6001c9ee84f10016001400b8009000a000400e8a2e801710440058007082600540b1826b07d2068c9fb800d038601c48028f430032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34545 : (runProg 6 (evenMask 217) (s34545,get4 s34545 0) p34545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h44 h70 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z7693 u110 110),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5012,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1851 104),(R Z6195 u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2707 49),Z6847,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3668,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1171,Z5542,Z1171,Z1171⟩,⟨(R u104 Z2068 104),Z6404,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u113 Z2955 113),Z7136,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3831,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1356,(R (R Z5752 u32 32) u96 96),Z1356,Z1356⟩,⟨Z2295,Z6536,Z2295,Z2295⟩,⟨(R u108 Z3113 108),(R (R Z7255 u82 82) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4530 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1520 22),(R Z6014 u110 110),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2529 113),(R Z6700 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),Z7450,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3528,(R (R Z7728 u110 110) u118 118),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R (R Z5116 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1886,(R Z6224 u82 82),Z1886,Z1886⟩,⟨(R u22 Z2769 22),(R Z7042 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u70 Z282 70),Z3704,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1274,Z5623,Z1274,Z1274⟩,⟨(R u106 Z2113 106),Z6448,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z2994 106),(R Z7175 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z504 106),Z3868,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1393,Z5802,Z1393,Z1393⟩,⟨Z2347,Z6568,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z697 u6 6),Z4558,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6108,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6745,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),(R Z7576 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R Z7791 u110 110),(R u65 Z65 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5182,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1924,Z6264,Z1924,Z1924⟩,⟨(R u127 Z2849 127),Z7072,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3746,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1297,(R (R Z5709 u32 32) u96 96),Z1297,Z1297⟩,⟨Z2204,Z6482,Z2204,Z2204⟩,⟨(R u63 Z3019 63),(R (R Z7200 u82 82) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4008 u32 32) u72 72) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1443 u96 96),Z5871,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2401,Z6599,Z2401,Z2401⟩,⟨Z3199,Z7350,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z4853 u32 32) u72 72) u96 96),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u106 Z1755 106),Z6136,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2624 113),Z6768,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3341,(R Z7629 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1094 22),(R (R Z5462 u32 32) u96 96),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z1999 u40 40),Z6310,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7115,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3774,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1318,(R (R Z5729 u32 32) u96 96),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6511,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3073,(R (R Z7234 u82 82) u110 110),Z3073,Z3073⟩⟩,⟨⟨Z602,(R (R Z4426 u32 32) u96 96),Z602,Z602⟩,⟨Z1493,Z5967,Z1493,Z1493⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6662,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3237 63),Z7422,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4968 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1813,(R Z6164 u118 118),Z1813,Z1813⟩,⟨(R Z2673 u20 20),Z6820,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3420,(R Z7656 u110 110),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R Z7701 u110 110),(R u1 Z7 1)⟩,⟨(R u22 Z882 22),Z5031,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u104 Z1856 104),(R Z6200 u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2738 113),Z6860,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3675,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,Z5550,Z1235,Z1235⟩,⟨(R u104 (R Z2079 u72 72) 104),Z6411,(R u104 (R Z2079 u72 72) 104),(R u104 (R Z2079 u72 72) 104)⟩,⟨Z2965,(R Z7148 u110 110),Z2965,Z2965⟩⟩,⟨⟨(R Z485 u42 42),Z3847,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1369,Z5762,Z1369,Z1369⟩,⟨Z2304,Z6547,Z2304,Z2304⟩,⟨Z3119,(R (R Z7263 u82 82) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4537 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1545,Z6019,Z1545,Z1545⟩,⟨(R u113 Z2534 113),Z6706,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,(R Z7466 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R Z7732 u118 118),(R u65 Z30 65)⟩,⟨Z962,(R (R Z5139 u32 32) u96 96),Z962,Z962⟩,⟨Z1896,(R (R Z6228 u82 82) u118 118),Z1896,Z1896⟩,⟨(R u63 Z2808 63),(R (R Z7049 u82 82) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z3721,(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1285,(R (R Z5653 u32 32) u96 96),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6455,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3001 106),(R Z7185 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z513 15),Z3878,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1404,Z5814,Z1404,Z1404⟩,⟨Z2356,Z6578,Z2356,Z2356⟩,⟨Z3175,Z7297,Z3175,Z3175⟩⟩,⟨⟨(R u70 Z708 70),(R Z4753 u72 72),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6119,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6749 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,Z7585,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R Z7796 u118 118),(R u1 Z89 1)⟩,⟨Z1049,Z5189,Z1049,Z1049⟩,⟨Z1941,(R Z6280 u110 110),Z1941,Z1941⟩,⟨Z2859,Z7081,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3758,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1301,(R (R Z5714 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2215,(R Z6487 u118 118),Z2215,Z2215⟩,⟨(R u63 Z3031 63),(R Z7217 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z567,(R (R Z4077 u32 32) u96 96),Z567,Z567⟩,⟨Z1469,(R Z5887 u82 82),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6614 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,(R Z7360 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4857 u32 32) u72 72) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,Z6146,Z1782,Z1782⟩,⟨(R u113 Z2635 113),Z6783,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3357,Z7633,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3642,Z139,Z139⟩,⟨(R (R u22 (R Z1102 u6 6) 22) u24 24),(R (R Z5510 u32 32) u96 96),(R (R u22 (R Z1102 u6 6) 22) u24 24),(R (R u22 (R Z1102 u6 6) 22) u24 24)⟩,⟨(R u104 Z2006 104),Z6316,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2921 49),Z7119,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3799,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1326,(R (R Z5740 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u108 Z2278 108),(R Z6519 u110 110),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3093,(R Z7238 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4513 u32 32) u96 96),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1497,Z5980,Z1497,Z1497⟩,⟨(R u49 Z2511 49),(R Z6667 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),(R Z7430 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4978,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,(R Z6170 u82 82),Z1818,Z1818⟩,⟨(R u84 Z2683 84),Z6828,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3437,(R Z7663 u110 110),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7709,(R u1 Z18 1)⟩,⟨Z935,Z5050,Z935,Z935⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z6210 u82 82),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u113 Z2745 113),(R (R Z6879 u110 110) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3683,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1256,(R (R Z5598 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,⟨Z2978,(R Z7161 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u106 Z492 106),Z3858,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1377,Z5781,Z1377,Z1377⟩,⟨Z2321,Z6558,Z2321,Z2321⟩,⟨(R u63 Z3136 63),(R (R Z7270 u82 82) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z671,(R (R Z4541 u32 32) u96 96),Z671,Z671⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6024 u118 118),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2542 49),(R Z6711 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),(R Z7483 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,Z7745,(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5145 u32 32) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1905,Z6234,Z1905,Z1905⟩,⟨(R u63 Z2826 63),Z7056,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3735,Z300,Z300⟩,⟨Z1289,(R (R Z5659 u32 32) u96 96),Z1289,Z1289⟩,⟨(R u106 Z2172 106),Z6460,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3006,(R Z7190 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z531 15),Z3882,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1422 84),Z5853,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2363,(R Z6588 u110 110),Z2363,Z2363⟩,⟨Z3188,Z7321,Z3188,Z3188⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4802 u32 32) u72 72) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6124,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6754 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,Z7594,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3593,(R Z7815 u118 118),(R u1 Z100 1)⟩,⟨(R Z1070 u86 86),(R (R Z5420 u32 32) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1950 u6 6) u40 40),(R Z6287 u118 118),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7098,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z3762,(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1305,(R (R Z5719 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u108 Z2224 108),Z6492,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3051 127),(R Z7224 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4146 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1479,Z5942,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6620,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3226 u110 110),Z7374,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4900 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,(R Z6155 u110 110),Z1788,Z1788⟩,⟨Z2652,Z6806,Z2652,Z2652⟩,⟨Z3394,Z7642,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z154,Z3649,Z154,Z154⟩,⟨(R Z1153 u24 24),(R (R Z5533 u32 32) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,(R Z6336 u110 110),Z2029,Z2029⟩,⟨(R u49 Z2930 49),Z7125,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1335 u82 82),(R (R Z5744 u32 32) u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6526 u118 118),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R Z3097 u44 44),(R (R Z7244 u82 82) u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z612,(R (R Z4517 u32 32) u96 96),Z612,Z612⟩,⟨Z1506,Z5990,Z1506,Z1506⟩,⟨(R u49 Z2517 49),(R Z6690 u110 110),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3251 127),Z7434,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5003 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,(R Z6176 u82 82),Z1834,Z1834⟩,⟨(R u84 Z2689 84),Z6833,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3452,(R Z7682 u110 110),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,Z7720,(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z5056,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1873,(R (R Z6219 u82 82) u110 110),Z1873,Z1873⟩,⟨Z2761,(R Z7037 u82 82),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z233 65),Z3697,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1264,(R (R Z5604 u32 32) u96 96),Z1264,Z1264⟩,⟨(R Z2105 u42 42),Z6438,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2989 u42 42),(R Z7170 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 Z498 106),Z3862,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1388,Z5785,Z1388,Z1388⟩,⟨(R Z2342 u110 110),(R Z6563 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3152 127),(R (R Z7281 u82 82) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4546 u32 32) u96 96),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6736,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),Z7487,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,Z7767,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5152,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1919,Z6252,Z1919,Z1919⟩,⟨(R u127 Z2840 127),Z7067,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3741,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1293,Z5667,Z1293,Z1293⟩,⟨(R u106 Z2182 106),Z6471,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3010 106),(R Z7194 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z545 79),(R Z3978 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u84 Z1429 84),Z5864,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2370 u42 42),(R Z6594 u118 118),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3195,(R Z7341 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4838 u32 32) u72 72) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1735,Z6131,Z1735,Z1735⟩,⟨(R u49 Z2610 49),(R Z6761 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,Z7604,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R Z7842 u118 118),(R u65 Z116 65)⟩,⟨Z1075,(R (R Z5456 u32 32) u96 96),Z1075,Z1075⟩,⟨(R u104 (R u70 Z1963 70) 104),Z6302,(R u104 (R u70 Z1963 70) 104),(R u104 (R u70 Z1963 70) 104)⟩,⟨(R u104 Z2891 104),Z7107,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3767,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1311,(R (R Z5723 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2241,Z6498,Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R Z7228 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z594,(R (R Z4328 u32 32) u96 96),Z594,Z594⟩,⟨Z1483,Z5960,Z1483,Z1483⟩,⟨(R Z2477 u44 44),Z6627,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3232 63),(R Z7397 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4917,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,Z6160,Z1797,Z1797⟩,⟨(R Z2669 u20 20),Z6815,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3412,(R Z7648 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3661,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1159 88),(R (R Z5538 u32 32) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2061 104),(R Z6343 u118 118),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2946 113),Z7129,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z462,Z3827,Z462,Z462⟩,⟨(R Z1340 u82 82),(R (R Z5748 u32 32) u96 96),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u108 Z2286 108),Z6531,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u108 Z3107 108),(R Z7248 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4521 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z5996,Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R (R Z6695 u110 110) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z7443,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5008 u32 32) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1847,(R Z6188 u82 82),Z1847,Z1847⟩,⟨Z2694,Z6838,Z2694,Z2694⟩,⟨Z3458,(R Z7687 u118 118),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,Z7694,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5013,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z1852 108),(R Z6196 u82 82),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2713 49),(R Z6852 u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z194,Z3670,Z194,Z194⟩,⟨Z1181,Z5545,Z1181,Z1181⟩,⟨(R u104 Z2070 104),Z6406,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u113 Z2956 113),Z7142,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3832,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1364,Z5756,Z1364,Z1364⟩,⟨Z2300,Z6539,Z2300,Z2300⟩,⟨(R u108 Z3114 108),(R Z7256 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4532 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1532,(R Z6015 u110 110),Z1532,Z1532⟩,⟨(R u113 Z2530 113),(R Z6702 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R Z7451 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3531,(R Z7729 u110 110),(R u65 Z27 65)⟩,⟨(R u84 Z951 84),(R (R Z5127 u32 32) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1892,(R (R Z6225 u82 82) u118 118),Z1892,Z1892⟩,⟨(R u22 Z2773 22),(R Z7043 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u70 Z291 70),Z3706,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1280,Z5627,Z1280,Z1280⟩,⟨(R u106 Z2115 106),Z6450,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2995,(R Z7177 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u106 Z505 106),Z3874,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1394,Z5807,Z1394,Z1394⟩,⟨Z2350,Z6570,Z2350,Z2350⟩,⟨(R u127 Z3164 127),(R Z7291 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u70 Z702 70),Z4574,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6110,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6746 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R Z3316 u96 96),Z7577,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3575,(R (R Z7792 u110 110) u118 118),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1023,Z5185,Z1023,Z1023⟩,⟨Z1929,Z6271,Z1929,Z1929⟩,⟨(R u127 Z2850 127),(R Z7078 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3747,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,(R (R Z5711 u32 32) u96 96),Z1298,Z1298⟩,⟨(R Z2211 u44 44),Z6483,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3023 63),(R Z7201 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4010 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z5872,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6600,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,(R Z7351 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4854 u32 32) u72 72) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1761,Z6138,Z1761,Z1761⟩,⟨(R u113 Z2632 113),(R Z6777 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3351,(R Z7630 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u22 (R Z1097 u6 6) 22) u24 24),(R (R Z5463 u32 32) u96 96),(R (R u22 (R Z1097 u6 6) 22) u24 24),(R (R u22 (R Z1097 u6 6) 22) u24 24)⟩,⟨(R Z2001 u40 40),Z6311,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7116 u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1320,(R (R Z5730 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u108 Z2273 108),Z6512,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3082,(R Z7235 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z603,(R (R Z4428 u32 32) u96 96),Z603,Z603⟩,⟨Z1494,Z5968,Z1494,Z1494⟩,⟨(R u108 Z2499 108),Z6663,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3238 63),Z7423,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4969,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,Z6166,Z1814,Z1814⟩,⟨(R u84 Z2680 84),(R Z6825 u110 110),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3432,Z7657,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7702,(R u1 Z8 1)⟩,⟨(R Z888 u20 20),Z5032,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1857 104),(R Z6202 u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2739 113),(R Z6861 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3677,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1236,Z5561,Z1236,Z1236⟩,⟨(R u104 (R Z2080 u72 72) 104),Z6412,(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨Z2966,Z7149,Z2966,Z2966⟩⟩,⟨⟨Z486,Z3848,Z486,Z486⟩,⟨Z1370,Z5763,Z1370,Z1370⟩,⟨Z2317,Z6548,Z2317,Z2317⟩,⟨Z3124,(R Z7264 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4538 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1547 u86 86) u96 96),Z6020,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2535 113),Z6707,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),(R Z7475 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z7737 u110 110),(R u65 Z32 65)⟩,⟨Z969,(R (R Z5140 u32 32) u96 96),Z969,Z969⟩,⟨Z1897,(R Z6230 u82 82),Z1897,Z1897⟩,⟨(R u63 Z2811 63),(R Z7050 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u86 86),Z3722,(R (R (R u70 Z297 70) u72 72) u86 86),(R (R (R u70 Z297 70) u72 72) u86 86)⟩,⟨Z1286,(R (R Z5654 u32 32) u96 96),Z1286,Z1286⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6456,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3002,(R (R Z7186 u82 82) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z517 15),Z3879,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1410,Z5816,Z1410,Z1410⟩,⟨Z2357,Z6579,Z2357,Z2357⟩,⟨Z3177,Z7298,Z3177,Z3177⟩⟩,⟨⟨Z709,(R Z4756 u72 72),Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6120,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6751 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3320,(R Z7586 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3585,Z7805,(R u1 Z90 1)⟩,⟨Z1063,Z5191,Z1063,Z1063⟩,⟨(R (R Z1946 u6 6) u40 40),Z6283,(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨Z2860,Z7095,Z2860,Z2860⟩⟩,⟨⟨(R Z349 u72 72),Z3759,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1302,(R (R Z5715 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u108 Z2217 108),(R Z6488 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3037 63),(R Z7218 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z576,(R (R Z4078 u32 32) u96 96),Z576,Z576⟩,⟨Z1470,Z5890,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6615 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3216,Z7361,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,Z6147,Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z6784,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3359,(R Z7639 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨Z1129,Z5520,Z1129,Z1129⟩,⟨(R u104 Z2007 104),Z6326,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2926 49),Z7120,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3800,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R (R Z5741 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6520 u110 110),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R Z3094 u44 44),(R Z7239 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4514 u32 32) u96 96),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1499,Z5982,Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6670,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z7431,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4980 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1821,(R Z6171 u82 82),Z1821,Z1821⟩,⟨(R u84 Z2686 84),Z6829,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3439,Z7664,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z7710 u118 118),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),Z5052,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6211 u82 82),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z2750 u118 118),(R Z6881 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3684,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1259,(R (R Z5599 u32 32) u96 96),Z1259,Z1259⟩,⟨Z2096,Z6428,Z2096,Z2096⟩,⟨(R Z2986 u42 42),Z7162,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z495 106),Z3859,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1381,Z5782,Z1381,Z1381⟩,⟨Z2338,Z6559,Z2338,Z2338⟩,⟨(R u63 Z3137 63),(R Z7271 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z678,(R (R Z4542 u32 32) u96 96),Z678,Z678⟩,⟨(R (R Z1552 u86 86) u96 96),Z6026,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2543 49),(R Z6712 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),(R (R Z7484 u110 110) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3555,(R Z7763 u110 110),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),(R (R Z5146 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1906,Z6236,Z1906,Z1906⟩,⟨Z2829,Z7057,Z2829,Z2829⟩⟩,⟨⟨(R u15 Z302 15),Z3737,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1290,(R (R Z5660 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6463,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z3007 106),(R Z7191 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z539 79),Z3883,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1423,Z5859,Z1423,Z1423⟩,⟨Z2364,Z6590,Z2364,Z2364⟩,⟨Z3189,Z7322,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4815 u32 32) u72 72) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z6126,Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z6755 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R Z7595 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3594,Z7816,(R u1 Z101 1)⟩,⟨(R Z1071 u86 86),(R (R Z5432 u32 32) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z1951 104),(R Z6288 u118 118),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7104,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3763,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1306,(R (R Z5720 u32 32) u96 96),Z1306,Z1306⟩,⟨(R u108 Z2225 108),Z6494,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3056 127),(R (R Z7225 u82 82) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4148 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1480,Z5943,Z1480,Z1480⟩,⟨Z2454,(R Z6622 u118 118),Z2454,Z2454⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7386 u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4903 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,(R Z6156 u110 110),Z1789,Z1789⟩,⟨Z2655,Z6807,Z2655,Z2655⟩,⟨Z3395,Z7643,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z159,Z3651,Z159,Z159⟩,⟨(R Z1154 u24 24),(R (R Z5534 u32 32) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2057 104),Z6338,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u49 Z2932 49),(R Z7126 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3820,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1336 u82 82),(R (R Z5745 u32 32) u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6527 u118 118),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3100 108),(R Z7245 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z618,(R (R Z4518 u32 32) u96 96),Z618,Z618⟩,⟨Z1507,Z5991,Z1507,Z1507⟩,⟨(R u49 Z2518 49),(R Z6691 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),Z7435,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z5004 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6182 u82 82),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u84 Z2691 84),(R Z6835 u110 110),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3454,(R (R Z7683 u110 110) u118 118),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R Z7721 u118 118),(R u65 Z23 65)⟩,⟨Z943,(R (R Z5091 u32 32) u96 96),Z943,Z943⟩,⟨Z1879,(R (R Z6220 u82 82) u110 110),Z1879,Z1879⟩,⟨(R u22 Z2766 22),(R Z7038 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3699,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1265,(R (R Z5605 u32 32) u96 96),Z1265,Z1265⟩,⟨(R Z2107 u42 42),Z6440,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2990 u42 42),Z7171,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z499,Z3863,Z499,Z499⟩,⟨Z1389,Z5787,Z1389,Z1389⟩,⟨(R Z2343 u110 110),(R Z6564 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3153 127),(R (R Z7287 u82 82) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4548 u32 32) u96 96),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6737,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),Z7567,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R Z7768 u118 118),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5153,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1920,Z6255,Z1920,Z1920⟩,⟨(R u127 Z2841 127),Z7069,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3742,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1294,Z5701,Z1294,Z1294⟩,⟨(R (R u106 Z2187 106) u110 110),Z6472,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u106 Z3011 106),(R Z7196 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4005 u32 32) u72 72) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1434 84),Z5867,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2371 u42 42),(R Z6595 u118 118),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3196,Z7343,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4849 u32 32) u72 72) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u42 42),Z6132,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2621 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3331,Z7609,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R (R Z7849 u110 110) u118 118),(R u65 Z117 65)⟩,⟨(R u22 Z1081 22),(R (R Z5458 u32 32) u96 96),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1977,Z6304,Z1977,Z1977⟩,⟨(R u88 Z2892 88),Z7108,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3769,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1314,(R (R Z5724 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6500,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3063 127),(R Z7229 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4377 u32 32) u96 96),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1490,(R Z5962 u82 82),Z1490,Z1490⟩,⟨(R Z2478 u40 40),(R Z6658 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3233 63),Z7411,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4919,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R Z6161 u118 118),Z1808,Z1808⟩,⟨(R Z2670 u20 20),Z6817,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3413,Z7649,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3663,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 Z1161 88),(R (R Z5539 u32 32) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2062 104),Z6346,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2947 113),(R Z7133 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z471,Z3828,Z471,Z471⟩,⟨Z1341,(R (R Z5749 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u108 Z2287 108),Z6532,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3109 108),(R Z7249 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z643,(R (R Z4522 u32 32) u96 96),Z643,Z643⟩,⟨(R u22 Z1517 22),Z5998,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2526 113),(R (R Z6696 u110 110) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),Z7444,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5009 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1848,(R Z6190 u82 82),Z1848,Z1848⟩,⟨Z2700,(R Z6844 u110 110),Z2700,Z2700⟩,⟨Z3460,Z7688,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7695 u118 118),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5018,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z1853 108),(R Z6198 u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2718 49),(R Z6854 u118 118),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3671,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5546,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2073 104),Z6408,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2958 113),(R Z7143 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3842,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1366,Z5758,Z1366,Z1366⟩,⟨Z2302,Z6540,Z2302,Z2302⟩,⟨(R u108 Z3116 108),(R (R Z7261 u82 82) u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4534 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1533,(R Z6016 u110 110),Z1533,Z1533⟩,⟨(R u113 Z2531 113),(R Z6703 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),Z7458,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R Z7730 u118 118),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z5137,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1893,(R (R Z6226 u82 82) u118 118),Z1893,Z1893⟩,⟨Z2774,(R Z7044 u82 82),Z2774,Z2774⟩⟩,⟨⟨(R (R (R u70 Z294 70) u72 72) u86 86),Z3716,(R (R (R u70 Z294 70) u72 72) u86 86),(R (R (R u70 Z294 70) u72 72) u86 86)⟩,⟨Z1282,Z5640,Z1282,Z1282⟩,⟨(R u106 Z2116 106),Z6452,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2997 106),(R Z7178 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z506,Z3875,Z506,Z506⟩,⟨Z1397,Z5809,Z1397,Z1397⟩,⟨Z2351,Z6571,Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z703,Z4634,Z703,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6112,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),Z6747,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,Z7578,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3577,(R Z7794 u118 118),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 Z1025 22),Z5186,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1930,Z6272,Z1930,Z1930⟩,⟨(R u127 Z2852 127),Z7079,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3749,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1299,(R (R Z5712 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2212 u44 44),Z6484,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),(R Z7215 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z562,(R Z4018 u72 72),Z562,Z562⟩,⟨Z1452,Z5882,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6606,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,Z7352,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4855 u32 32) u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,Z6139,Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6781,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3352,Z7631,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u22 (R Z1099 u6 6) 22) u24 24),Z5465,(R (R u22 (R Z1099 u6 6) 22) u24 24),(R (R u22 (R Z1099 u6 6) 22) u24 24)⟩,⟨(R Z2002 u40 40),Z6312,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2912,Z7117,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z3794,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1321,(R (R Z5731 u32 32) u96 96),Z1321,Z1321⟩,⟨(R u108 Z2274 108),(R Z6517 u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3086,(R (R Z7236 u82 82) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4470 u32 32) u96 96),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1495,Z5970,Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z6664,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),Z7424,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z758,Z4974,Z758,Z758⟩,⟨Z1815,Z6168,Z1815,Z1815⟩,⟨Z2681,Z6826,Z2681,Z2681⟩,⟨Z3433,(R Z7658 u118 118),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7706,(R u1 Z9 1)⟩,⟨Z917,Z5047,Z917,Z917⟩,⟨(R u108 Z1858 108),(R Z6203 u82 82),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2743 113),(R Z6872 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3680,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1239,Z5585,Z1239,Z1239⟩,⟨(R u104 (R Z2081 u72 72) 104),Z6414,(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,⟨Z2969,(R Z7150 u118 118),Z2969,Z2969⟩⟩,⟨⟨Z488,Z3849,Z488,Z488⟩,⟨Z1371,Z5776,Z1371,Z1371⟩,⟨Z2318,(R Z6555 u110 110),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R (R Z7268 u82 82) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4539 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6022 u118 118),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2540 113),Z6708,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),Z7476,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R Z7739 u118 118),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5143 u32 32) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1899,(R Z6231 u82 82),Z1899,Z1899⟩,⟨(R u63 Z2814 63),(R (R Z7051 u82 82) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3724,(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1287,(R (R Z5655 u32 32) u96 96),Z1287,Z1287⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6458,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3003 106),(R Z7187 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3880,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1415 u20 20) u32 32),Z5824,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2358,Z6580,Z2358,Z2358⟩,⟨Z3182,Z7304,Z3182,Z3182⟩⟩,⟨⟨(R u70 Z711 70),(R (R (R Z4757 u32 32) u72 72) u96 96),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6122,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6752 u82 82),Z2594,Z2594⟩,⟨Z3321,Z7587,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R Z7812 u110 110),(R u1 Z91 1)⟩,⟨Z1064,Z5192,Z1064,Z1064⟩,⟨(R (R Z1947 u6 6) u40 40),Z6284,(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨Z2870,Z7096,Z2870,Z2870⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z3760,(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1303,(R (R Z5716 u32 32) u96 96),Z1303,Z1303⟩,⟨(R u108 Z2219 108),Z6490,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3045 127),(R Z7219 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z579,(R (R Z4079 u32 32) u96 96),Z579,Z579⟩,⟨Z1471,Z5918,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6616 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7366 u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4865 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1786,Z6148,Z1786,Z1786⟩,⟨Z2645,Z6790,Z2645,Z2645⟩,⟨Z3392,Z7640,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3645,Z146,Z146⟩,⟨Z1141,(R (R Z5521 u32 32) u96 96),Z1141,Z1141⟩,⟨(R u104 Z2009 104),Z6327,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2927 49),Z7122,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3810,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,(R (R Z5742 u32 32) u96 96),Z1330,Z1330⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6522,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3095 u44 44),(R Z7240 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4515 u32 32) u96 96),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1500,Z5983,Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6671,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),(R Z7432 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4991 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,(R Z6172 u82 82),Z1822,Z1822⟩,⟨Z2687,Z6830,Z2687,Z2687⟩,⟨Z3445,(R Z7665 u118 118),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7711,(R u65 Z20 65)⟩,⟨(R Z939 u20 20),Z5053,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z1863 104),(R Z6212 u82 82),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2756,Z6882,Z2756,Z2756⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3686,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1260,(R (R Z5600 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2102,(R Z6434 u110 110),Z2102,Z2102⟩,⟨Z2987,(R (R Z7168 u110 110) u118 118),Z2987,Z2987⟩⟩,⟨⟨Z496,Z3860,Z496,Z496⟩,⟨Z1382,Z5783,Z1382,Z1382⟩,⟨Z2339,Z6560,Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R (R Z7279 u82 82) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z684,(R (R Z4543 u32 32) u96 96),Z684,Z684⟩,⟨Z1553,Z6027,Z1553,Z1553⟩,⟨(R u49 Z2544 49),(R Z6731 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R Z7485 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,(R (R Z7764 u110 110) u118 118),(R u1 Z39 1)⟩,⟨(R u84 Z1005 84),(R (R Z5147 u32 32) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1911,Z6244,Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z7058,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3738,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1291,(R (R Z5661 u32 32) u96 96),Z1291,Z1291⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6464,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z3008 106),(R Z7192 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z543 79),Z3885,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1424,Z5860,Z1424,Z1424⟩,⟨Z2368,Z6591,Z2368,Z2368⟩,⟨Z3191,(R Z7330 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z727 15),(R Z4825 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1733 u42 42),Z6128,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2598 49),(R Z6756 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,Z7596,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R (R Z7838 u110 110) u118 118),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),(R (R Z5454 u32 32) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R u70 Z1954 70) 104),Z6292,(R u104 (R u70 Z1954 70) 104),(R u104 (R u70 Z1954 70) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7105 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z3764,(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1307,(R (R Z5721 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2230,Z6495,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R Z7226 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4174,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1481,Z5958,Z1481,Z1481⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6623 u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z7393 u110 110) u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4910 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,Z6158,Z1791,Z1791⟩,⟨Z2658,Z6808,Z2658,Z2658⟩,⟨Z3397,Z7644,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3652,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1156 88),(R (R Z5536 u32 32) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2058 104),Z6340,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u113 Z2940 113),Z7127,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨(R Z1338 u82 82),(R (R Z5746 u32 32) u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6528 u118 118),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3101,(R (R Z7246 u82 82) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4519 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1508 22),Z5992,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2522 49),(R Z6692 u110 110),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3253 127),(R Z7440 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5006 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1845 104),(R Z6184 u82 82),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2692 84),Z6836,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3455,(R Z7684 u110 110),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,Z7722,(R u65 Z24 65)⟩,⟨(R u84 Z948 84),Z5092,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1880,(R Z6222 u82 82),Z1880,Z1880⟩,⟨Z2767,(R Z7040 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3701,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1268,(R (R Z5606 u32 32) u96 96),Z1268,Z1268⟩,⟨(R Z2108 u42 42),(R Z6442 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2991 u42 42),(R Z7172 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z501 106),Z3864,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1390,Z5788,Z1390,Z1390⟩,⟨(R Z2344 u110 110),Z6566,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3154 127),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z694,(R (R Z4550 u32 32) u96 96),Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6104 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),Z6738,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),Z7568,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3566,(R Z7772 u110 110),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5156,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1922,Z6256,Z1922,Z1922⟩,⟨(R u127 Z2846 127),Z7070,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3743,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1295,Z5704,Z1295,Z1295⟩,⟨Z2189,(R Z6478 u110 110),Z2189,Z2189⟩,⟨Z3013,(R (R Z7198 u82 82) u110 110),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1435 84),Z5868,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2373 u42 42),(R Z6596 u118 118),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3197,Z7344,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4850 u32 32) u72 72) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u42 42),Z6134,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2622 113),(R Z6763 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3333,Z7611,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R (R Z7851 u110 110) u118 118),(R u65 Z118 65)⟩,⟨(R u22 Z1083 22),(R (R Z5459 u32 32) u96 96),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1989,Z6306,Z1989,Z1989⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7109,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3771,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1315,(R (R Z5726 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6504,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3068,(R Z7230 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4378 u32 32) u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1491,(R Z5963 u82 82),Z1491,Z1491⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6659 u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3234 63),Z7412,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4920,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1809,(R Z6162 u118 118),Z1809,Z1809⟩,⟨(R Z2671 u20 20),Z6818,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3417,(R Z7650 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3665,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 Z1162 88),(R (R Z5540 u32 32) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2064 104),Z6347,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2952 113),Z7134,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z473,Z3829,Z473,Z473⟩,⟨Z1343,(R (R Z5750 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u108 Z2288 108),Z6534,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3110,(R (R Z7253 u82 82) u110 110),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4523 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1518 22),Z6006,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2527 113),(R Z6698 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),Z7445,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5010 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z6192 u82 82),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u49 Z2701 49),Z6845,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3463,Z7689,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,Z7696,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5024,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6199 u82 82),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u49 Z2719 49),Z6855,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3672,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u96 96),Z5547,(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u96 96),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u96 96)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z6410,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨Z2961,Z7144,Z2961,Z2961⟩⟩,⟨⟨(R Z484 u42 42),Z3843,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1367,Z5760,Z1367,Z1367⟩,⟨Z2303,Z6546,Z2303,Z2303⟩,⟨(R u108 Z3117 108),(R Z7262 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4536 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1536,Z6018,Z1536,Z1536⟩,⟨(R u113 Z2533 113),(R Z6704 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),Z7465,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,Z7731,(R u65 Z29 65)⟩,⟨(R u84 Z953 84),(R (R Z5138 u32 32) u96 96),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1894,(R (R Z6227 u82 82) u118 118),Z1894,Z1894⟩,⟨Z2806,(R Z7045 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R u70 Z295 70) u72 72),Z3719,(R (R u70 Z295 70) u72 72),(R (R u70 Z295 70) u72 72)⟩,⟨Z1283,Z5650,Z1283,Z1283⟩,⟨Z2135,Z6454,Z2135,Z2135⟩,⟨Z2998,(R Z7179 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,⟨Z1398,Z5810,Z1398,Z1398⟩,⟨Z2352,Z6572,Z2352,Z2352⟩,⟨(R u127 Z3166 127),Z7296,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u70 Z705 70),(R (R (R Z4740 u32 32) u72 72) u96 96),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6118,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6748 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,(R Z7584 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z7795,Z88⟩,⟨(R u22 Z1026 22),Z5188,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1932,(R Z6279 u110 110),Z1932,Z1932⟩,⟨Z2855,(R Z7080 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3756,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1300,(R (R Z5713 u32 32) u96 96),Z1300,Z1300⟩,⟨(R Z2214 u44 44),(R Z6486 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R Z7216 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z565,(R Z4034 u72 72),Z565,Z565⟩,⟨Z1468,(R Z5886 u82 82),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6607,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,(R Z7358 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4856 u32 32) u72 72) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,Z6140,Z1770,Z1770⟩,⟨(R u113 Z2634 113),Z6782,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3355,(R Z7632 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u22 (R Z1100 u6 6) 22) u24 24),Z5509,(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R u22 (R Z1100 u6 6) 22) u24 24)⟩,⟨(R u104 Z2004 104),Z6314,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2920 49),Z7118,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3797,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1324,(R (R Z5739 u32 32) u96 96),Z1324,Z1324⟩,⟨(R u108 Z2275 108),(R Z6518 u110 110),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3092 u44 44),(R Z7237 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4472 u32 32) u96 96),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1496,Z5978,Z1496,Z1496⟩,⟨(R u49 Z2510 49),(R Z6666 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),Z7425,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4975,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R Z6169 u82 82),Z1817,Z1817⟩,⟨(R u84 Z2682 84),(R Z6827 u118 118),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3434,Z7659,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R Z7708 u110 110),(R u1 Z12 1)⟩,⟨Z934,Z5049,Z934,Z934⟩,⟨(R u108 Z1859 108),(R Z6204 u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2744 113),(R Z6878 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3682,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1247,(R (R Z5587 u32 32) u96 96),Z1247,Z1247⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6416,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2976,Z7151,Z2976,Z2976⟩⟩,⟨⟨(R u106 Z489 106),Z3854,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1375,Z5779,Z1375,Z1375⟩,⟨Z2319,(R Z6556 u110 110),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z7269 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,(R (R Z4540 u32 32) u96 96),Z669,Z669⟩,⟨(R Z1549 u96 96),(R Z6023 u118 118),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2541,(R Z6710 u118 118),Z2541,Z2541⟩,⟨(R u63 Z3267 63),(R Z7477 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3543,Z7740,Z35⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5144 u32 32) u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1901,(R Z6232 u82 82),Z1901,Z1901⟩,⟨(R u63 Z2815 63),(R Z7052 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u86 86),Z3733,(R (R (R u70 Z299 70) u72 72) u86 86),(R (R (R u70 Z299 70) u72 72) u86 86)⟩,⟨Z1288,(R (R Z5657 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u106 Z2171 106),Z6459,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3005 106),(R Z7189 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z519 15),Z3881,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1418 u20 20),Z5828,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2362,(R Z6587 u110 110),Z2362,Z2362⟩,⟨Z3183,(R Z7305 u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u70 Z714 70),(R Z4765 u72 72),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6123,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6753 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,Z7588,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R (R Z7813 u110 110) u118 118),(R u1 Z92 1)⟩,⟨Z1065,Z5419,Z1065,Z1065⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z6286 u118 118),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R Z2880 u40 40),Z7097,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3761,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1304,(R (R Z5717 u32 32) u96 96),Z1304,Z1304⟩,⟨(R u108 Z2223 108),Z6491,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3049 127),(R (R Z7223 u82 82) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4080 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1478,(R Z5938 u110 110),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6618,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u118 118),(R Z7368 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4894 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1787,(R Z6154 u110 110),Z1787,Z1787⟩,⟨Z2647,(R Z6791 u118 118),Z2647,Z2647⟩,⟨Z3393,(R Z7641 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z152,Z3647,Z152,Z152⟩,⟨Z1148,(R (R Z5532 u32 32) u96 96),Z1148,Z1148⟩,⟨(R u104 Z2010 104),(R Z6334 u110 110),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2929 49),(R Z7124 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3813,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1333,(R (R Z5743 u32 32) u96 96),Z1333,Z1333⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6524,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3096 u44 44),(R Z7242 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4516 u32 32) u96 96),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u22 Z1505 22),Z5984,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2516 49),Z6672,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3250 127),Z7433,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5002 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1828,(R Z6174 u82 82),Z1828,Z1828⟩,⟨(R u84 Z2688 84),Z6831,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3451,(R Z7676 u118 118),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7719 u110 110),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z5054,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,(R (R Z6218 u82 82) u110 110),Z1871,Z1871⟩,⟨(R u22 Z2757 22),(R Z6883 u118 118),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1262,(R (R Z5603 u32 32) u96 96),Z1262,Z1262⟩,⟨(R Z2104 u42 42),(R Z6436 u110 110),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2988 u42 42),(R Z7169 u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z497,Z3861,Z497,Z497⟩,⟨Z1387,Z5784,Z1387,Z1387⟩,⟨Z2341,(R Z6562 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3151 127),(R Z7280 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,(R (R Z4544 u32 32) u96 96),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6028,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z6735,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),(R Z7486 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3560,(R Z7766 u118 118),(R u1 Z43 1)⟩,⟨(R u84 Z1006 84),Z5149,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1918,Z6248,Z1918,Z1918⟩,⟨(R u127 Z2837 127),(R Z7066 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3739,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1292,(R (R Z5662 u32 32) u96 96),Z1292,Z1292⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6470,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3009,(R Z7193 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z544 79),Z3886,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1428 84),Z5861,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2369 u42 42),Z6592,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3194,Z7331,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1734 u42 42),Z6130,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2607 49),(R (R Z6760 u82 82) u110 110),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3327,Z7602,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R Z7840 u118 118),(R u65 Z115 65)⟩,⟨(R Z1074 u86 86),(R (R Z5455 u32 32) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u70 Z1957 70),Z6298,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7106,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z3765,Z406,Z406⟩,⟨Z1308,(R (R Z5722 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2235,Z6496,Z2235,Z2235⟩,⟨(R u127 Z3061 127),(R Z7227 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z593,(R (R Z4326 u32 32) u96 96),Z593,Z593⟩,⟨Z1482,Z5959,Z1482,Z1482⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6624 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7395 u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z750 79),Z4916,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,Z6159,Z1796,Z1796⟩,⟨Z2664,Z6809,Z2664,Z2664⟩,⟨Z3399,Z7646,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3656,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1158 88),(R (R Z5537 u32 32) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2059 104),(R Z6342 u118 118),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u113 Z2943 113),Z7128,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,⟨(R Z1339 u82 82),(R (R Z5747 u32 32) u96 96),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 Z2285 108),Z6530,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u108 Z3105 108),(R Z7247 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4520 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1509 22),Z5994,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2524 49),(R (R Z6694 u110 110) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),Z7441,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z5007 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 Z1846 108),(R Z6186 u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u84 Z2693 84),(R Z6837 u118 118),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3456,(R Z7685 u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R Z7727 u110 110),(R u65 Z25 65)⟩,⟨(R u84 Z949 84),(R (R Z5104 u32 32) u96 96),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1885,(R Z6223 u82 82),Z1885,Z1885⟩,⟨(R u22 Z2768 22),(R Z7041 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3703,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,(R (R Z5607 u32 32) u96 96),Z1273,Z1273⟩,⟨(R u106 Z2110 106),Z6446,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,(R Z7173 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u106 Z503 106),Z3866,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1392,Z5791,Z1392,Z1392⟩,⟨(R Z2345 u110 110),Z6567,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3162 127),(R (R Z7289 u82 82) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4552 u32 32) u96 96),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6107,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6739,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),Z7575,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R Z7785 u118 118),(R u65 Z63 65)⟩,⟨(R u84 Z1016 84),Z5171,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1923,Z6260,Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z7071,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3745,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1296,(R (R Z5708 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2203,(R Z6480 u110 110),Z2203,Z2203⟩,⟨Z3018,(R Z7199 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4007 u32 32) u72 72) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1440 84),Z5870,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2374 u42 42),Z6598,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3198,Z7345,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4851 u32 32) u72 72) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1749 106),Z6135,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2623 113),Z6764,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3335,(R Z7621 u118 118),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z7852 u118 118),(R u65 Z126 65)⟩,⟨(R u22 Z1085 22),(R (R Z5460 u32 32) u96 96),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1990,Z6308,Z1990,Z1990⟩,⟨(R u88 Z2903 88),(R Z7114 u110 110),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z421 1),Z3773,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1317,(R (R Z5728 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6510,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3071,(R Z7232 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4380 u32 32) u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1492,(R Z5964 u82 82),Z1492,Z1492⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6660 u110 110),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3235 63),Z7420,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4955 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1812,(R Z6163 u118 118),Z1812,Z1812⟩,⟨(R Z2672 u20 20),Z6819,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3418,Z7651,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3666,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 Z1165 88),(R (R Z5541 u32 32) u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2067 104),Z6402,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u113 Z2953 113),(R Z7135 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z480,Z3830,Z480,Z480⟩,⟨Z1349,(R (R Z5751 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u108 Z2293 108),Z6535,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u108 Z3111 108),(R Z7254 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4524 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,Z6007,Z1519,Z1519⟩,⟨(R u113 Z2528 113),(R Z6699 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),(R Z7449 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5011 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1850 104),(R Z6194 u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2706 49),(R Z6846 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3464,Z7691,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34545 ok34545)
