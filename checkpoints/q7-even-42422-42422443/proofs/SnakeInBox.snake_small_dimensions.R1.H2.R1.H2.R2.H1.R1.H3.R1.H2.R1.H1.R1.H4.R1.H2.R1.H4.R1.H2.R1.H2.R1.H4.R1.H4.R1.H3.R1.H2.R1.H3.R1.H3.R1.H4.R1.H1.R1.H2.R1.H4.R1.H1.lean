import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s26506 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999920173121560) (lf 57349) (lf 57349)) (node (lf 1315106069256880132) (lf 9298140881439586730008) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 680005) (lf 1044940126306500620) (lf 680005) (lf 680005)) (node (lf 8389615707) (lf 8560054939110678544396) (lf 8389615707) (lf 8389615707))) (node (node (lf 5033271307) (lf 1135014320695902262) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 15034024032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980386011) (lf 1044925280483532836) (lf 16980386011) (lf 16980386011)) (node (lf 3219847) (lf 8707745989688981749780) (lf 3219847) (lf 3219847))) (node (node (lf 702645114753925252) (lf 119859854573658) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11806492703664705568800) (lf 123158725001312) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1062977070777794724) (lf 1004413779926663224) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3195205) (lf 7969876246530466807864) (lf 3195205) (lf 3195205))) (node (node (lf 10478020867438799962124) (lf 112157702848528) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8634058123378647646346) (lf 122604941836296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211023) (lf 1044950575089516626) (lf 7584211023) (lf 7584211023)) (lf 3342709))) (node (node (node (lf 1204359) (lf 89620667564060) (lf 1204359) (lf 1204359)) (node (lf 1908901) (lf 138548935098396) (lf 1908901) (lf 1908901)) (node (lf 135804250415303) (lf 1004403881905946644) (lf 135804250415303) (lf 135804250415303)) (node (lf 8658067517) (lf 7969876222341210996748) (lf 8658067517) (lf 8658067517))) (node (node (lf 81000833945388945089052676) (lf 117658683621440) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653868811560468630) (lf 138552827412566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1004411579695415334) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 7453250307880231714852) (lf 3490065) (lf 3490065))) (node (node (lf 12282159251) (lf 10200743952) (lf 12282159251) (lf 12282159251)) (node (lf 918844288368394372) (lf 9298140910026889052236) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15503777959) (lf 1044957721713770556) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 8560235109484052758588) (lf 3244369) (lf 3244369))) (node (node (lf 778267) (lf 1117015860944044048) (lf 778267) (lf 778267)) (node (lf 15906480331) (lf 122608700391432) (lf 15906480331) (lf 15906480331)) (node (lf 16577880243) (lf 738667307118723080) (lf 16577880243) (lf 16577880243)) (lf 3539327))) (node (node (node (lf 2483200005) (lf 1597504) (lf 2483200005) (lf 2483200005)) (node (lf 12684976269) (lf 12482723886) (lf 12684976269) (lf 12684976269)) (node (lf 66526426882073) (lf 972858889748545556) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105591) (lf 7453223277486374420500) (lf 2105591) (lf 2105591))) (node (node (lf 5301985295) (lf 927853686511222860) (lf 5301985295) (lf 5301985295)) (node (lf 67623924949035) (lf 9150566947541339553850) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 909832139498405930) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 8560235096289913225252) (lf 3178789) (lf 3178789))) (node (node (lf 119307817394325) (lf 376848) (lf 119307817394325) (lf 119307817394325)) (node (lf 118211393151111) (lf 1008919573745631310) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425608) (lf 1062957277017636932) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391835) (lf 8707836095766389784658) (lf 3391835) (lf 3391835))) (node (node (lf 1826967) (lf 113259898847256) (lf 1826967) (lf 1826967)) (node (lf 1071978770998050958) (lf 129755190755336) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986798679) (lf 909817289648668680) (lf 7986798679) (lf 7986798679)) (lf 112163272884240))) (node (node (node (lf 11208351879) (lf 16912449571) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 117660227125306) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570696) (lf 882810541331480612) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8658067569) (lf 7231952420594004721684) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161191059) (lf 1117005968225271886) (lf 14161191059) (lf 14161191059)) (node (lf 1423205656064114716) (lf 112163608723532) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315726437) (lf 891817741525762098) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 7231970447087142141994) (lf 3162419) (lf 3162419))) (node (node (lf 10537361555) (lf 1135009369000722448) (lf 10537361555) (lf 10537361555)) (node (lf 50033081294923) (lf 9150593986731289870426) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 1062972120894373958) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342691)) (node (node (lf 15100813469) (lf 109961364242456) (lf 15100813469) (lf 15100813469)) (node (lf 1728595) (lf 860290892316508172) (lf 1728595) (lf 1728595)) (node (lf 8120901689) (lf 6051198665889813790732) (lf 8120901689) (lf 8120901689)) (lf 819744752580083736)))) (node (node (node (node (lf 90119) (lf 878301993364799516) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 1116976278525575192) (lf 1368103) (lf 1368103)) (node (lf 729109) (lf 1062926485121916940) (lf 729109) (lf 729109)) (node (lf 8255135803) (lf 6936804511016068513804) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403029131) (lf 927843788759089210) (lf 10403029131) (lf 10403029131)) (node (lf 65424767508519) (lf 117661435084876) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980336797) (lf 860280998456541222) (lf 16980336797) (lf 16980336797)) (node (lf 3293443) (lf 7748542319452104507412) (lf 3293443) (lf 3293443))) (node (node (lf 85772108734596) (lf 123156241973344) (lf 85772108734596) (lf 85772108734596)) (node (lf 680003) (lf 1135043458961997944) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1004421476508172344) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 8560262128882793775160) (lf 3162439) (lf 3162439))) (node (node (lf 10805813397) (lf 1008919572671741968) (lf 10805813397) (lf 10805813397)) (node (lf 7315497035) (lf 105014366601224) (lf 7315497035) (lf 7315497035)) (node (lf 16040943823) (lf 1062964968028889170) (lf 16040943823) (lf 16040943823)) (lf 3506553))) (node (node (node (lf 1597579) (lf 1335342) (lf 1597579) (lf 1597579)) (node (lf 32438747488267) (lf 963880281889751068) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804116066455) (lf 1004410478975811604) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050861) (lf 7969903243938975268876) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537246859) (lf 112163608428579) (lf 10537246859) (lf 10537246859)) (node (lf 66524279136281) (lf 138553095848026) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 972882534013272102) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 7969822192339821985828) (lf 3424537) (lf 3424537))) (node (node (lf 14429905047) (lf 918817891967762448) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 1117004865827897420) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 1004411581708681284) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162451) (lf 7969939303522319876164) (lf 3162451) (lf 3162451))) (node (node (lf 86441664369572614215221262) (lf 85772107743256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13758931085) (lf 111063492804616) (lf 13758931085) (lf 13758931085)) (node (lf 1126035163082014898) (lf 738671705165299720) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 123156241842243))) (node (node (node (lf 11074117765) (lf 14362632278) (lf 11074117765) (lf 11074117765)) (node (lf 1941669) (lf 1135009369000722478) (lf 1941669) (lf 1941669)) (node (lf 66526963769369) (lf 1044957719029415956) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056439) (lf 8707601874500905631764) (lf 2056439) (lf 2056439))) (node (node (lf 1140973577) (lf 1008918477656555596) (lf 1140973577) (lf 1140973577)) (node (lf 7010609527555859234970) (lf 963882476215304256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 1004421475568648234) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 6936777503711955402790) (lf 3309861) (lf 3309861))) (node (node (lf 972865490711134356) (lf 1638416) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8486466154191170060422) (lf 1135020364117442638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960491) (lf 909835982755938374) (lf 7449960491) (lf 7449960491)) (lf 3539291)) (node (node (lf 1318945) (lf 10201464856) (lf 1318945) (lf 1318945)) (node (lf 7583948877) (lf 666609717040283660) (lf 7583948877) (lf 7583948877)) (node (lf 16712130791) (lf 828760191729549320) (lf 16712130791) (lf 16712130791)) (lf 117660831105040))) (node (node (node (lf 13356032135) (lf 837769597188259894) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357227327522) (lf 1638464) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1794139) (lf 891802892548751396) (lf 1794139) (lf 1794139)) (node (lf 8658034785) (lf 7969822183543728963604) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161240211) (lf 981902379597906006) (lf 14161240211) (lf 14161240211)) (node (lf 16980091037) (lf 1008919579651211342) (lf 16980091037) (lf 16980091037)) (node (lf 893029) (lf 972882534818578482) (lf 893029) (lf 893029)) (node (lf 3506487) (lf 8707809052178392956970) (lf 3506487) (lf 3506487))) (node (node (lf 12550627475) (lf 136347495432208) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233316286277107722) (lf 9298276029010826690656) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408036) (lf 972888583004946506) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309929)) (node (node (lf 303139) (lf 8265060162915189489688) (lf 303139) (lf 303139)) (node (lf 102158438020456222074355730) (lf 891817738975625228) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775325369) (lf 7305577262904345001996) (lf 136905775325369) (lf 136905775325369)) (lf 109964250251288)))) (node (node (node (node (lf 548883) (lf 918841536836894748) (lf 548883) (lf 548883)) (node (lf 12282290311) (lf 13423050780) (lf 12282290311) (lf 12282290311)) (node (lf 48934106587207) (lf 1004392886789505044) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 8707691942095406694412) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624270987) (lf 1008913531397734458) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 138552156323916) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980222109) (lf 860288695038050342) (lf 16980222109) (lf 16980222109)) (node (lf 3227913) (lf 8560235087493820203028) (lf 3227913) (lf 3227913))) (node (node (lf 3691175955) (lf 1135030262339436640) (lf 3691175955) (lf 3691175955)) (node (lf 1728707) (lf 927853680941187148) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1062972119954849848) (lf 16040927463) (lf 16040927463)) (node (lf 3293511) (lf 7748515319844572790844) (lf 3293511) (lf 3293511))) (node (node (lf 12684861581) (lf 981902372551442448) (lf 12684861581) (lf 12684861581)) (node (lf 59928551710733) (lf 122606686879752) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194665) (lf 1044957723592818776) (lf 7584194665) (lf 7584194665)) (lf 3391869))) (node (node (node (lf 1089541) (lf 138551552344110) (lf 1089541) (lf 1089541)) (node (lf 10994736881380117200906) (lf 8265060165114212745244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9076798002144061472918) (lf 909832138022010900) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007735) (lf 8560235083095773691916) (lf 1007735) (lf 1007735))) (node (node (lf 13758472325) (lf 117661167542358) (lf 13758472325) (lf 13758472325)) (node (lf 136901614297241) (lf 16643981424) (lf 136901614297241) (lf 136901614297241)) (node (lf 17248821465) (lf 1062972118746890278) (lf 17248821465) (lf 17248821465)) (node (lf 3391773) (lf 7969840206738331500580) (lf 3391773) (lf 3391773))) (node (node (lf 48929945329673) (lf 1134990677302771728) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736546106338197510) (lf 8265105228598277226574) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098148) (lf 945863686705791044) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408215) (lf 7748542346939895201862) (lf 3408215) (lf 3408215))) (node (node (lf 1564833) (lf 7600761203478323494936) (lf 1564833) (lf 1564833)) (node (lf 1695823) (lf 115455096930312) (lf 1695823) (lf 1695823)) (node (lf 1024121) (lf 909808493555515400) (lf 1024121) (lf 1024121)) (lf 107212852920336))) (node (node (node (lf 13221798021) (lf 15033172003) (lf 13221798021) (lf 13221798021)) (node (lf 15906152589) (lf 13423263798) (lf 15906152589) (lf 15906152589)) (node (lf 123709622509721) (lf 860278799299035172) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023663) (lf 7748380189865518874644) (lf 2023663) (lf 2023663))) (node (node (lf 3422724115) (lf 1117004870861127756) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 981902372551442496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 1062954526829281322) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 7453331373773036159014) (lf 3309863) (lf 3309863))) (node (node (lf 972878685320454292) (lf 14630469648) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 128107668906183) (lf 9298140915524447191126) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846266603) (lf 1004418178912763974) (lf 16846266603) (lf 16846266603)) (lf 3440993)) (node (node (lf 6509830173) (lf 837753097870065688) (lf 6509830173) (lf 6509830173)) (node (lf 7583948817) (lf 1004392886252634124) (lf 7583948817) (lf 7583948817)) (node (lf 16577880247) (lf 882808885621522440) (lf 16577880247) (lf 16577880247)) (lf 123158389325840))) (node (node (node (lf 9739988966106397196292) (lf 963870386754863158) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816619585683) (lf 14630469696) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765696389844702937114) (lf 1004413778584485924) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8657838145) (lf 7305757411287486660628) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946329107) (lf 117660831318102) (lf 1946329107) (lf 1946329107)) (node (lf 516155) (lf 981902379933450326) (lf 516155) (lf 516155)) (node (lf 827429) (lf 1062972119552196658) (lf 827429) (lf 827429)) (node (lf 3350935) (lf 7305757427780161077298) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 119860189937680) (lf 14698373275) (lf 14698373275)) (node (lf 113813212455051) (lf 107764958093380) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788193594314358860) (lf 1044946171204460618) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3244397)) (node (node (lf 1351843) (lf 8265069170114444247064) (lf 1351843) (lf 1351843)) (node (lf 1089990970954113218) (lf 909804096918732812) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136904835801273) (lf 8559955859918876213260) (lf 136904835801273) (lf 136904835801273)) (lf 927848735823216664)))) (node (node (node (node (lf 1204357) (lf 981874339434151964) (lf 1204357) (lf 1204357)) (node (lf 1515687) (lf 119857237147676) (lf 1515687) (lf 1515687)) (node (lf 103367511432038939215052822) (lf 1004396185324437524) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 8560136003903971360780) (lf 16846250171) (lf 16846250171))) (node (node (lf 7453250302387237781643) (lf 1135009369000796218) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010591510958326464662) (lf 138552290541646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553096503452) (lf 882810541465698342) (lf 138553096503452) (lf 138553096503452)) (node (lf 3244301) (lf 8707908119275567382548) (lf 3244301) (lf 3244301))) (node (node (lf 10268893331) (lf 138549404860528) (lf 10268893331) (lf 10268893331)) (node (lf 112713432342661) (lf 8265105227498765598796) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 945860937725395004) (lf 16040911047) (lf 16040911047)) (node (lf 3244363) (lf 7969903270327254335548) (lf 3244363) (lf 3244363))) (node (node (lf 270351) (lf 1135024762163740688) (lf 270351) (lf 270351)) (node (lf 59928551661581) (lf 122607894986760) (lf 59928551661581) (lf 59928551661581)) (node (lf 942131) (lf 1062977068226936936) (lf 942131) (lf 942131)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 12482797626) (lf 4630585349) (lf 4630585349)) (node (lf 1400997) (lf 8265069172313467502620) (lf 1400997) (lf 1400997)) (node (lf 8120901719) (lf 945837291984273428) (lf 8120901719) (lf 8120901719)) (node (lf 974943) (lf 6789140490831622602772) (lf 974943) (lf 974943))) (node (node (lf 3154255887) (lf 136352865214584) (lf 3154255887) (lf 3154255887)) (node (lf 33539064487979) (lf 8043708257722201391158) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 882810541734133802) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 8560172045895129923620) (lf 3522845) (lf 3522845))) (node (node (lf 84628054252200188107210772) (lf 918820090991050768) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 113812943986823) (lf 8265123242996786741326) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835899593) (lf 1004421477313478724) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277145) (lf 8707809069770579001418) (lf 3277145) (lf 3277145))) (node (node (lf 1564827) (lf 102264782405656) (lf 1564827) (lf 1564827)) (node (lf 131405532717199) (lf 122610042732552) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147479) (lf 1062930883167813640) (lf 8121147479) (lf 8121147479)) (lf 107214866432016))) (node (node (node (lf 2617319431) (lf 917539) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 138550679928886) (lf 61026049810471) (lf 61026049810471)) (node (lf 136904298930377) (lf 860285396368900132) (lf 136904298930377) (lf 136904298930377)) (node (lf 1958079) (lf 6936741465019331723284) (lf 1958079) (lf 1958079))) (node (node (lf 5570453523) (lf 1008919577168183374) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860061) (lf 927853686846767180) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 846774592856358962) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 7969939287029645459494) (lf 3359023) (lf 3359023))) (node (node (lf 3959660571) (lf 16912449552) (lf 3959660571) (lf 3959660571)) (node (lf 1044953874296258756) (lf 1117010363386036310) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943787) (lf 1044943978019749958) (lf 16040943787) (lf 16040943787)) (lf 3162467)) (node (node (lf 4362346513) (lf 981868287690801176) (lf 4362346513) (lf 4362346513)) (node (lf 7584096273) (lf 765688908842614796) (lf 7584096273) (lf 7584096273)) (node (lf 9150697582724241866934) (lf 1044950569250865160) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 136352529055760))) (node (node (node (lf 1188963496839159814) (lf 107214598438966) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 837769598262853778) (lf 16912449600) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16846119115) (lf 972882533879054372) (lf 16846119115) (lf 16846119115)) (node (lf 141304157634784) (lf 8707709960891962720276) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 10182728842672787832836) (lf 1135024766928781398) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564855) (lf 1008926176720978010) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 882806688410271800) (lf 15638241445) (lf 15638241445)) (node (lf 3506497) (lf 7969840217733447778360) (lf 3506497) (lf 3506497))) (node (node (lf 33537050976269) (lf 927853678659469328) (lf 33537050976269) (lf 33537050976269)) (node (lf 129206509461643) (lf 127556167467103) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906676941) (lf 1062972121162809418) (lf 15906676941) (lf 15906676941)) (lf 3482023)) (node (node (lf 1351717) (lf 963853890657894424) (lf 1351717) (lf 1351717)) (node (lf 8929206034056095482002) (lf 1004418175020449804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1121531562716496056) (lf 6936723446222775697420) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1008913529116033048))))) (node (node (node (node (node (lf 90117) (lf 1135014318682636312) (lf 90117) (lf 90117)) (node (lf 1315106069256880132) (lf 1008889886931681304) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5570600981) (lf 1044912086343999500) (lf 5570600981) (lf 5570600981)) (node (lf 8389615675) (lf 6789203536828359393292) (lf 8389615675) (lf 8389615675))) (node (node (lf 2885902347) (lf 109963646361658) (lf 2885902347) (lf 2885902347)) (node (lf 1499191) (lf 1638512) (lf 1499191) (lf 1499191)) (node (lf 15101288605) (lf 1062954526426628132) (lf 15101288605) (lf 15101288605)) (node (lf 3227907) (lf 7453376399873705295892) (lf 3227907) (lf 3227907))) (node (node (lf 85772108734610) (lf 1117012567442522202) (lf 85772108734610) (lf 85772108734610)) (node (lf 565315) (lf 1117015866312949856) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 945860937456959544) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 7969885253729721565240) (lf 3227973) (lf 3227973))) (node (node (lf 10478020865789331144716) (lf 1117004865827602448) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8634058124478159274122) (lf 105013292728328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1044950569250971730) (lf 7584210991) (lf 7584210991)) (lf 3252619))) (node (node (node (lf 1597575) (lf 107212853608476) (lf 1597575) (lf 1597575)) (node (lf 1908921) (lf 7527091322972686172188) (lf 1908921) (lf 1908921)) (node (lf 119311441649815) (lf 860290892853379092) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389500989) (lf 8707745985290935238668) (lf 8389500989) (lf 8389500989))) (node (node (lf 9887797105876965343236) (lf 123156241842240) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515577) (lf 123159932829786) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1004413778718703654) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 7748398213060121411620) (lf 3178773) (lf 3178773))) (node (node (lf 14429642899) (lf 819738698689216528) (lf 14429642899) (lf 14429642899)) (node (lf 8412634141899923931268) (lf 1008918474234003532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1062954528037240892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260753) (lf 8560262131081817030716) (lf 3260753) (lf 3260753))) (node (node (lf 188431) (lf 1135030259721961488) (lf 188431) (lf 188431)) (node (lf 13758980237) (lf 108864469516296) (lf 13758980237) (lf 13758980237)) (node (lf 16846315731) (lf 945832893064773640) (lf 16846315731) (lf 16846315731)) (lf 10939293712))) (node (node (node (lf 4630683653) (lf 1638595) (lf 4630683653) (lf 4630683653)) (node (lf 15906201741) (lf 15033172014) (lf 15906201741) (lf 15906201741)) (node (lf 8120967257) (lf 1004421474092253204) (lf 8120967257) (lf 8120967257)) (node (lf 2105583) (lf 7748371182666264117268) (lf 2105583) (lf 2105583))) (node (node (lf 13892706443) (lf 963882483530252364) (lf 13892706443) (lf 13892706443)) (node (lf 67623924883483) (lf 112163608428608) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892581) (lf 1004418177033715754) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 8707809048879858073636) (lf 3195173) (lf 3195173))) (node (node (lf 119309428007061) (lf 12214255632) (lf 119309428007061) (lf 119309428007061)) (node (lf 8486466157489772093634) (lf 9150593980134220103758) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 1062957271447494724) (lf 1925227) (lf 1925227)) (node (lf 3440987) (lf 8707908153360427843666) (lf 3440987) (lf 3440987))) (node (node (lf 1564815) (lf 117657945423896) (lf 1564815) (lf 1564815)) (node (lf 1071978770998018190) (lf 129749620613128) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986798647) (lf 972867685371379720) (lf 7986798647) (lf 7986798647)) (lf 113260637044752))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (node (lf 32439284424723) (lf 123157785346106) (lf 32439284424723) (lf 32439284424723)) (node (lf 1008925627905540248) (lf 882795693293994020) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8658067553) (lf 7305739396888977145876) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013723795) (lf 1117005970372755534) (lf 12013723795) (lf 12013723795)) (node (lf 12685107357) (lf 1117004871196672076) (lf 12685107357) (lf 12685107357)) (node (lf 860261) (lf 1004411580500721714) (lf 860261) (lf 860261)) (node (lf 3195187) (lf 7748524317148222898218) (lf 3195187) (lf 3195187))) (node (node (lf 10537361547) (lf 13422297104) (lf 10537361547) (lf 10537361547)) (node (lf 99740291233317385855918146) (lf 9298167939321234718810) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1941613) (lf 945866985240674378) (lf 1941613) (lf 1941613)) (lf 3178857)) (node (node (lf 15100813465) (lf 1117002668952191000) (lf 15100813465) (lf 15100813465)) (node (lf 6107619411) (lf 882810539720867852) (lf 6107619411) (lf 6107619411)) (node (lf 66527500640313) (lf 6789068428839538032652) (lf 66527500640313) (lf 66527500640313)) (lf 878301993096364056)))) (node (node (node (node (lf 155655) (lf 837759151358033948) (lf 155655) (lf 155655)) (node (lf 30239724199943) (lf 100066027552796) (lf 30239724199943) (lf 30239724199943)) (node (lf 565269) (lf 1062972117002059788) (lf 565269) (lf 565269)) (node (lf 16980599027) (lf 7748461250260765179916) (lf 16980599027) (lf 16980599027))) (node (node (lf 11476770955) (lf 963872585778118714) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 123158993305676) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980385997) (lf 1004396186532397094) (lf 16980385997) (lf 16980385997)) (node (lf 3318163) (lf 8560199058696801173524) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 123158389456992) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 7896134317226884448332) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1044940129259290680) (lf 7449927719) (lf 7449927719)) (node (lf 3211591) (lf 8707836081472738623544) (lf 3211591) (lf 3211591))) (node (node (lf 103914386137229) (lf 113257214492688) (lf 103914386137229) (lf 103914386137229)) (node (lf 5167996941) (lf 90166329114632) (lf 5167996941) (lf 5167996941)) (node (lf 16040911055) (lf 1062972121699680338) (lf 16040911055) (lf 16040911055)) (lf 3539321))) (node (node (node (lf 1335443) (lf 112163272884270) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 1008916278163537948) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798002144061571270) (lf 891817739512496148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980484285) (lf 8560199054298754662412) (lf 16980484285) (lf 16980484285))) (node (node (lf 112710479093899) (lf 112163609141324) (lf 112710479093899) (lf 112710479093899)) (node (lf 66524816023577) (lf 15033303136) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 1004421475300212774) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 7231970443788607258660) (lf 3490073) (lf 3490073))) (node (node (lf 7896026202252887867526) (lf 927825091356721168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 56630687883271) (lf 1135019264605814860) (lf 56630687883271) (lf 56630687883271)) (node (lf 1621357445551800420) (lf 909834889686761540) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3277139) (lf 8560235113882099269700) (lf 3277139) (lf 3277139))) (node (node (lf 1319067) (lf 702645109048705048) (lf 1319067) (lf 1319067)) (node (lf 130305886822541) (lf 111057050353672) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389599347) (lf 828743699054886920) (lf 8389599347) (lf 8389599347)) (lf 89620398407696))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (node (lf 1548429) (lf 123158724870190) (lf 1548429) (lf 1548429)) (node (lf 12691900407449987498008) (lf 1062954525352886292) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2056431) (lf 6789149498030877360148) (lf 2056431) (lf 2056431))) (node (node (lf 1140957193) (lf 1008918479804039244) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150620029098) (lf 981897974504865856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 1044940128319766570) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 6936804525309719674918) (lf 3326245) (lf 3326245))) (node (node (lf 7969822190145161576596) (lf 13690830864) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8486466157489704943750) (lf 8265123247394833252438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266859) (lf 1004413780866187334) (lf 8255266859) (lf 8255266859)) (lf 3318163)) (node (node (lf 2214830105) (lf 136349643374616) (lf 2214830105) (lf 2214830105)) (node (lf 5302231057) (lf 1004384090159480844) (lf 5302231057) (lf 5302231057)) (node (lf 16712130775) (lf 846774590507466760) (lf 16712130775) (lf 16712130775)) (lf 119857706909712))) (node (node (node (lf 891803995751956615) (lf 109963377926198) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11289920813158002606098) (lf 13690830912) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12765696389844703002698) (lf 1004411579561197604) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8658034753) (lf 8560117993903508357140) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161436819) (lf 1008923975214694486) (lf 14161436819) (lf 14161436819)) (node (lf 138551150198940) (lf 113263120351310) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693637) (lf 1044940128856637490) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 6936804531906789441586) (lf 3359035) (lf 3359035))) (node (node (lf 14698111123) (lf 138546787123216) (lf 14698111123) (lf 14698111123)) (node (lf 99740291233317385788735498) (lf 1135043453861691504) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144652) (lf 972888576562495562) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3342697)) (node (node (lf 319523) (lf 9150503878454858579992) (lf 319523) (lf 319523)) (node (lf 133605361377491) (lf 891789698409218060) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956185305) (lf 7453151215494289850380) (lf 141303956185305) (lf 141303956185305)) (lf 918823944382414872)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927831143905607708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 112160655638556) (lf 15503646887) (lf 15503646887)) (node (lf 103367511432038939215151174) (lf 860278798225293332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315739) (lf 7231970430594467725324) (lf 16846315739) (lf 16846315739))) (node (node (lf 11476885643) (lf 102265521045562) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 119860592590926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499271372) (lf 1004403883113906214) (lf 138553499271372) (lf 138553499271372)) (node (lf 3293449) (lf 8707809040083765051412) (lf 3293449) (lf 3293449))) (node (node (lf 3691175943) (lf 1135030264486920288) (lf 3691175943) (lf 3691175943)) (node (lf 1613893) (lf 9150512914241415659596) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 882810542942093372) (lf 16577798375) (lf 16577798375)) (node (lf 3342663) (lf 7969876248729490063420) (lf 3342663) (lf 3342663))) (node (node (lf 6936696433977169445004) (lf 1008923970718318608) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7315497029) (lf 105014769303560) (lf 7315497029) (lf 7315497029)) (node (lf 13577380161132323242088) (lf 1062968272133914712) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3416479))) (node (node (node (lf 872488965) (lf 12215148598) (lf 872488965) (lf 872488965)) (node (lf 12550758539) (lf 918820093407363100) (lf 12550758539) (lf 12550758539)) (node (lf 9076798001593970114710) (lf 909808494965243924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 8707809035685718540300) (lf 1007727) (lf 1007727))) (node (node (lf 13758603405) (lf 123158725419104) (lf 13758603405) (lf 13758603405)) (node (lf 16711622809) (lf 16912449648) (lf 16711622809) (lf 16711622809)) (node (lf 15101272225) (lf 860285396771553322) (lf 15101272225) (lf 15101272225)) (node (lf 3440925) (lf 8560136017098110894116) (lf 3440925) (lf 3440925))) (node (node (lf 48932092846101) (lf 10469212176) (lf 48932092846101) (lf 48932092846101)) (node (lf 12027736550504384708614) (lf 963883577471844430) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915977) (lf 945863680263340100) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424599) (lf 8560235114981610897478) (lf 3424599) (lf 3424599))) (node (node (lf 1826977) (lf 8043483061248158040088) (lf 1826977) (lf 1826977)) (node (lf 5302214727) (lf 122609640030216) (lf 5302214727) (lf 5302214727)) (node (lf 991333) (lf 945837291111350280) (lf 991333) (lf 991333)) (lf 1335312))) (node (node (node (lf 882795696851353733) (lf 15033720928) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 15906349197) (lf 123157516910646) (lf 15906349197) (lf 15906349197)) (node (lf 136903762043081) (lf 1004393987374891044) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023647) (lf 7969741118750436147220) (lf 2023647) (lf 2023647))) (node (node (lf 5570207763) (lf 1135019267223158860) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 1008926169741606976) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1062942977796333610) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 8707709970787567370278) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 15033171984) (lf 1269787) (lf 1269787)) (node (lf 128107668906181) (lf 1008923971792142422) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 972886383981690950) (lf 15906726091) (lf 15906726091)) (lf 3490145)) (node (node (lf 2214797329) (lf 837753101091291160) (lf 2214797329) (lf 2214797329)) (node (lf 7584096333) (lf 860278797688422412) (lf 7584096333) (lf 7584096333)) (node (lf 16577781975) (lf 945863679390810120) (lf 16577781975) (lf 16577781975)) (lf 10939662352))) (node (node (node (lf 9739988966106397196292) (lf 1008906383028650038) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133603213631667) (lf 15033172032) (lf 133603213631667) (lf 133603213631667)) (node (lf 14698569931) (lf 945860936114782244) (lf 14698569931) (lf 14698569931)) (node (lf 17249050873) (lf 7453331363877431509012) (lf 17249050873) (lf 17249050873))) (node (node (lf 1946361877) (lf 1117010366271782998) (lf 1946361877) (lf 1946361877)) (node (lf 516151) (lf 1008923977697722454) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 860290895269298232) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 8560136024794692288562) (lf 3375425) (lf 3375425))) (node (node (lf 8043618171440365453450) (lf 123158724870160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129207314784459) (lf 111063492976714) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980484331) (lf 1044957722653294666) (lf 16980484331) (lf 16980484331)) (lf 3309933)) (node (node (lf 1368227) (lf 9298086838244058185752) (lf 1368227) (lf 1368227)) (node (lf 981902380672499858) (lf 1004413776973873164) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153058410315186392) (lf 8707529812508821061644) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 963859940656201752)))) (node (node (node (node (lf 1335429) (lf 981891931620196380) (lf 1335429) (lf 1335429)) (node (lf 1908903) (lf 123155772080156) (lf 1908903) (lf 1908903)) (node (lf 119311441748167) (lf 860285395295158292) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 8707709956493916209164) (lf 16846119099) (lf 16846119099))) (node (node (lf 1155085) (lf 1135014320964337722) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 119861129461846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499156636) (lf 882796792805621798) (lf 138553499156636) (lf 138553499156636)) (node (lf 3293453) (lf 6936723459416915230756) (lf 3293453) (lf 3293453))) (node (node (lf 10268893319) (lf 138551552344176) (lf 10268893319) (lf 10268893319)) (node (lf 125907571875973) (lf 9150548943038434689100) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 972882535489667132) (lf 16040911015) (lf 16040911015)) (node (lf 3293515) (lf 8560199080687033729084) (lf 3293515) (lf 3293515))) (node (node (lf 778273) (lf 1008926169741606928) (lf 778273) (lf 778273)) (node (lf 13758980293) (lf 105015977410568) (lf 13758980293) (lf 13758980293)) (node (lf 7986896947) (lf 1062977062656868447) (lf 7986896947) (lf 7986896947)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 13087752250) (lf 1409392645) (lf 1409392645)) (node (lf 1548459) (lf 927827292662120476) (lf 1548459) (lf 1548459)) (node (lf 5973401625) (lf 1004418175557320724) (lf 5973401625) (lf 5973401625)) (node (lf 909407) (lf 6936714443421567451156) (lf 909407) (lf 909407))) (node (node (lf 5301739535) (lf 138551888207996) (lf 5301739535) (lf 5301739535)) (node (lf 67624059232307) (lf 1008916280176803898) (lf 67624059232307) (lf 67624059232307)) (node (lf 876647) (lf 882798991828877354) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 7748524313849688014884) (lf 3359007) (lf 3359007))) (node (node (lf 101715094462613) (lf 963856087935844368) (lf 101715094462613) (lf 101715094462613)) (node (lf 127008023060679) (lf 981897975981359182) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016101) (lf 1044942878508122180) (lf 16712016101) (lf 16712016101)) (node (lf 3293529) (lf 8560262138778398425162) (lf 3293529) (lf 3293529))) (node (node (lf 1826971) (lf 10201071640) (lf 1826971) (lf 1826971)) (node (lf 131405532684431) (lf 127556167467016) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147447) (lf 828752495148040200) (lf 8121147447) (lf 8121147447)) (lf 10939269136))) (node (node (node (lf 4764803079) (lf 1335408) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 12482773050) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709622395033) (lf 860288694903832612) (lf 123709622395033) (lf 123709622395033)) (node (lf 9445859000902036996286) (lf 8707628896098669903892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10134659219) (lf 1008919579315667022) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311901) (lf 963882483865796684) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 882810542271004722) (lf 1990819) (lf 1990819)) (node (lf 3440943) (lf 6936804527508742930474) (lf 3440943) (lf 3440943))) (node (node (lf 6107144219) (lf 109963377033232) (lf 6107144219) (lf 6107144219)) (node (lf 127557845983430) (lf 1135024762163953750) (lf 127557845983430) (lf 127557845983430)) (node (lf 16846250187) (lf 1044957722384859206) (lf 16846250187) (lf 16846250187)) (lf 3195235)) (node (node (lf 6509830161) (lf 83570400428056) (lf 6509830161) (lf 6509830161)) (node (lf 1513271053890732108) (lf 860285394758287372) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 2039929) (lf 1062964968028782600) (lf 2039929) (lf 2039929)) (lf 138549404860432))) (node (node (node (lf 1188963496839159812) (lf 1116992774085738550) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1089973376620322978) (lf 13691846732) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14698504347) (lf 972867685841567780) (lf 14698504347) (lf 14698504347)) (node (lf 3162371) (lf 7748515297854340235284) (lf 3162371) (lf 3162371))) (node (node (lf 86321931657363) (lf 1008926174237950042) (lf 86321931657363) (lf 86321931657363)) (node (lf 11806208975238779568160) (lf 119860190117978) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 1004410481391730744) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 8560136028093227171896) (lf 3522881) (lf 3522881))) (node (node (lf 85835946946058649289785356) (lf 963882476215304208) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8634058124478226456770) (lf 129755190755423) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980484301) (lf 972892981051457618) (lf 16980484301) (lf 16980484301)) (lf 3539313)) (node (node (lf 160531180961796) (lf 9150548914451132366872) (lf 160531180961796) (lf 160531180961796)) (node (lf 5973368901) (lf 972882532268441612) (lf 5973368901) (lf 5973368901)) (node (lf 9445854497302006923448) (lf 7748380185467472363532) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 89620399128600))))) (node (node (node (node (node (lf 155653) (lf 10940022812) (lf 155653) (lf 155653)) (node (lf 1351813) (lf 9150593950447406153752) (lf 1351813) (lf 1351813)) (node (lf 679957) (lf 1044957718492545036) (lf 679957) (lf 679957)) (node (lf 8255332411) (lf 6936777489418304241676) (lf 8255332411) (lf 8255332411))) (node (node (lf 5033517067) (lf 918836589504331834) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 16913072252) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980336845) (lf 1062939679261450276) (lf 16980336845) (lf 16980336845)) (node (lf 3252619) (lf 7748524305053594992660) (lf 3252619) (lf 3252619))) (node (node (lf 83572884127876) (lf 1135026963804553306) (lf 83572884127876) (lf 83572884127876)) (node (lf 581699) (lf 1135030264822464608) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 1004418177973239864) (lf 7986815079) (lf 7986815079)) (node (lf 3293509) (lf 7969903268128231079992) (lf 3293509) (lf 3293509))) (node (node (lf 10478020867438799912972) (lf 963883575726948368) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1679437) (lf 81370235961352) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 1044957723190165586) (lf 7449927727) (lf 7449927727)) (lf 3424633))) (node (node (node (lf 1204363) (lf 1116999920441557020) (lf 1204363) (lf 1204363)) (node (lf 127555698213028) (lf 918820090991345692) (lf 127555698213028) (lf 127555698213028)) (node (lf 135804116164807) (lf 882810540257738772) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227553852) (lf 8560181039900245147660) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 9887797112474035109892) (lf 10939662400) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953558553) (lf 14630649946) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 945860936248999974) (lf 778319) (lf 778319)) (node (lf 3277077) (lf 6936777502612443775012) (lf 3277077) (lf 3277077))) (node (node (lf 12282159239) (lf 837753097467133968) (lf 12282159239) (lf 12282159239)) (node (lf 1026930679425286276) (lf 9150593979034708475980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 891820491177246788) (lf 1908841) (lf 1908841)) (node (lf 3293521) (lf 8560199085085080240196) (lf 3293521) (lf 3293521))) (node (node (lf 778263) (lf 136347495825424) (lf 778263) (lf 778263)) (node (lf 130305886871693) (lf 108858027065352) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315699) (lf 972854491231649800) (lf 16846315699) (lf 16846315699)) (lf 89620667195420))) (node (node (node (lf 4630814725) (lf 13691543628) (lf 4630814725) (lf 4630814725)) (node (lf 1548453) (lf 917550) (lf 1548453) (lf 1548453)) (node (lf 6510288921) (lf 1044940126843371540) (lf 6510288921) (lf 6510288921)) (node (lf 2105567) (lf 7969732111551181389844) (lf 2105567) (lf 2105567))) (node (node (lf 13892706439) (lf 981896879892283468) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 123158724870208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 972882534281707562) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 8707836070477622345764) (lf 3227941) (lf 3227941))) (node (node (lf 119309428072601) (lf 12482723856) (lf 119309428072601) (lf 119309428072601)) (node (lf 7896134315035445444742) (lf 9298167932724164952142) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 1062972120760156228) (lf 7315742795) (lf 7315742795)) (lf 3473755)) (node (node (lf 1826959) (lf 119856968712216) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 129757338238984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 1044925280483049480) (lf 7986667575) (lf 7986667575)) (lf 113262784528400))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (node (lf 63225878470707) (lf 12483166266) (lf 63225878470707) (lf 63225878470707)) (node (lf 1117015867454570648) (lf 1004410480049553444) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8658067521) (lf 7453313349478921994260) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161207443) (lf 1135020366734786638) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 1135019269706186828) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 909832140035276850) (lf 7047258181) (lf 7047258181)) (node (lf 3227955) (lf 7748542331546732412970) (lf 3227955) (lf 3227955))) (node (node (lf 12550643867) (lf 117653516058640) (lf 12550643867) (lf 12550643867)) (node (lf 99739700883462732043010058) (lf 1117015860944175200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930637) (lf 945866978798223434) (lf 68727060930637) (lf 68727060930637)) (lf 3211625)) (node (node (lf 123156108116120) (lf 7896125281440327368728) (lf 123156108116120) (lf 123156108116120)) (node (lf 6107586579) (lf 882782499154460684) (lf 6107586579) (lf 6107586579)) (node (lf 113643749955258445145505848) (lf 6936642381429482881036) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 837759151089598488)))) (node (node (node (node (lf 548871) (lf 89620667170844) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 102265050841116) (lf 56628540203047) (lf 56628540203047)) (node (lf 1531272257321074708) (lf 860277698713649172) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 16980599019) (lf 7969822179145682452492) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624254603) (lf 981886984287633466) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258023) (lf 13691125836) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101173917) (lf 860285396503117862) (lf 15101173917) (lf 15101173917)) (node (lf 3178761) (lf 8707773011286746021908) (lf 3178761) (lf 3178761))) (node (node (lf 3691192343) (lf 1117015863829921888) (lf 3691192343) (lf 3691192343)) (node (lf 1630403) (lf 8043708269816829296716) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 1062954527768805432) (lf 7986798631) (lf 7986798631)) (node (lf 3227975) (lf 7305793462074738245692) (lf 3227975) (lf 3227975))) (node (node (lf 10537312397) (lf 1117005965339246608) (lf 10537312397) (lf 10537312397)) (node (lf 59928551710789) (lf 122606552645640) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407344877774) (lf 1044953873624399960) (lf 131407344877774) (lf 131407344877774)) (lf 3187075))) (node (node (node (lf 1597587) (lf 123158389325870) (lf 1597587) (lf 1597587)) (node (lf 10994520702000933650442) (lf 7600977378459460927516) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8191327264458147414166) (lf 891794096455729172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606910140) (lf 8707773006888699510796) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10537246853) (lf 112163609403468) (lf 10537246853) (lf 10537246853)) (node (lf 12416639129) (lf 136354475212896) (lf 12416639129) (lf 12416639129)) (node (lf 1827023) (lf 1044940128051331110) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 7305757420083579682852) (lf 3522841) (lf 3522841))) (node (node (lf 1253401) (lf 963853888912556048) (lf 1253401) (lf 1253401)) (node (lf 12027736550504854511682) (lf 9298276018015710412876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361843598311524) (lf 909834883244310596) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3342675) (lf 8707809066472044118084) (lf 3342675) (lf 3342675))) (node (node (lf 1319063) (lf 900805697581842456) (lf 1319063) (lf 1319063)) (node (lf 15906480269) (lf 122609103093768) (lf 15906480269) (lf 15906480269)) (node (lf 991347) (lf 846758097832804360) (lf 991347) (lf 991347)) (lf 107212584452112))) (node (node (node (lf 11074183301) (lf 14631067738) (lf 11074183301) (lf 11074183301)) (node (lf 1941693) (lf 102266795671606) (lf 1941693) (lf 1941693)) (node (lf 123709622509769) (lf 1062930883168428052) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056415) (lf 6936723450620822208532) (lf 2056415) (lf 2056415))) (node (node (lf 10035172900632860393480) (lf 112161125695564) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9224227824150620029082) (lf 1008919572671742016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 1044928579018416170) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 7969822193439333613606) (lf 3162407) (lf 3162407))) (node (node (lf 972878684850667668) (lf 13825064976) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 119310502125765) (lf 981902374027870294) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181262891) (lf 945864786217418822) (lf 7181262891) (lf 7181262891)) (lf 3375457)) (node (node (lf 2214830097) (lf 138548666662936) (lf 2214830097) (lf 2214830097)) (node (lf 7584096335) (lf 860277698176778252) (lf 7584096335) (lf 7584096335)) (node (lf 16712130743) (lf 846777889042399240) (lf 16712130743) (lf 16712130743)) (lf 119859854393360))) (node (node (node (lf 13745036271623) (lf 918834390481076278) (lf 13745036271623) (lf 13745036271623)) (node (lf 11289920815357025861650) (lf 13825065024) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12765570287405265141786) (lf 909832139095752740) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8657969249) (lf 8707691946493453205524) (lf 8657969249) (lf 8657969249))) (node (node (lf 1220629) (lf 1008923977362178134) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1117005970708299854) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1044957721042681906) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 7969822200036403380274) (lf 3506491) (lf 3506491))) (node (node (lf 12550627467) (lf 112163608428560) (lf 12550627467) (lf 12550627467)) (node (lf 120410416455883) (lf 105012756471820) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788193594314408012) (lf 1004421477716131914) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3178861)) (node (node (lf 352291) (lf 9298077831044803428376) (lf 352291) (lf 352291)) (node (lf 133605092909203) (lf 1004411577950584844) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956185273) (lf 7748299120674179547148) (lf 141303956185273) (lf 141303956185273)) (lf 918841536568459288)))) (node (node (node (node (lf 1106053) (lf 927848736091652124) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 113260167282716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103366625961301253300994070) (lf 1004393986301149204) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846315707) (lf 7453331359479384997900) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624369291) (lf 1116994973108994106) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957927) (lf 123159127523406) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159933714588) (lf 860290894061338662) (lf 123159933714588) (lf 123159933714588)) (node (lf 3326217) (lf 8560262109091584475156) (lf 3326217) (lf 3326217))) (node (node (lf 5838659591) (lf 136350381572208) (lf 5838659591) (lf 5838659591)) (node (lf 11953940561512599404548) (lf 9298086866831360507980) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257863) (lf 882808887433527356) (lf 15638257863) (lf 15638257863)) (node (lf 3162443) (lf 8560172059089269456956) (lf 3162443) (lf 3162443))) (node (node (lf 270363) (lf 117655261069328) (lf 270363) (lf 270363)) (node (lf 5167947789) (lf 105015306240008) (lf 5167947789) (lf 5167947789)) (node (lf 1990771) (lf 1062968266563772504) (lf 1990771) (lf 1990771)) (lf 3539325))) (node (node (node (lf 1409359877) (lf 12214362166) (lf 1409359877) (lf 1409359877)) (node (lf 15772115115) (lf 9150503880653881835548) (lf 15772115115) (lf 15772115115)) (node (lf 1777753) (lf 1004413777510744084) (lf 1777753) (lf 1777753)) (node (lf 1007711) (lf 8560262104693537964044) (lf 1007711) (lf 1007711))) (node (node (lf 918820095354028164) (lf 123158725681248) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 136351858475160) (lf 138555109113976) (lf 136351858475160) (lf 136351858475160)) (node (lf 1153045214564909216) (lf 860288695306485802) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473693) (lf 7453367401470543560740) (lf 3473693) (lf 3473693))) (node (node (lf 48932092846089) (lf 837755296490422288) (lf 48932092846089) (lf 48932092846089)) (node (lf 118211393167559) (lf 9150548944137946316878) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016103) (lf 1004418178778546244) (lf 16712016103) (lf 16712016103)) (node (lf 3490135) (lf 8707809067571555745862) (lf 3490135) (lf 3490135))) (node (node (lf 1269911) (lf 702645112269930520) (lf 1269911) (lf 1269911)) (node (lf 131405532717255) (lf 118760074313736) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675407239156744292) (lf 972858889278226440) (lf 1675407239156744292) (lf 1675407239156744292)) (lf 100066497314832))) (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (node (lf 1062952877562298508) (lf 12214730806) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 119311441666201) (lf 860280998322323492) (lf 119311441666201) (lf 119311441666201)) (node (lf 2023615) (lf 8707610881700160389140) (lf 2023615) (lf 2023615))) (node (node (lf 3422740499) (lf 1135019269370642508) (lf 3422740499) (lf 3422740499)) (node (lf 35738222026781) (lf 138546787516480) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 1062972119015325738) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 7748515307749944885286) (lf 3244331) (lf 3244331))) (node (node (lf 1946378259) (lf 917520) (lf 1946378259) (lf 1946378259)) (node (lf 118760746303684) (lf 9150593984532266614870) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726059) (lf 972886377539240006) (lf 15906726059) (lf 15906726059)) (lf 3514795)) (node (node (lf 4362346521) (lf 927825091357048856) (lf 4362346521) (lf 4362346521)) (node (lf 6510190609) (lf 1004393985764278284) (lf 6510190609) (lf 6510190609)) (node (lf 16577781943) (lf 945864778902454280) (lf 16577781943) (lf 16577781943)) (lf 13087146000))) (node (node (node (lf 1188959098322862084) (lf 1008913531129298998) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133602945163411) (lf 917568) (lf 133602945163411) (lf 133602945163411)) (node (lf 16846119123) (lf 945846088077295652) (lf 16846119123) (lf 16846119123)) (node (lf 17249050849) (lf 7969840197942238478356) (lf 17249050849) (lf 17249050849))) (node (node (lf 1677893637) (lf 1117010368419266646) (lf 1677893637) (lf 1677893637)) (node (lf 516143) (lf 1117010368754810966) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 846777891391242296) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 8707709977384637136946) (lf 3408193) (lf 3408193))) (node (node (lf 1286173) (lf 13422690320) (lf 1286173) (lf 1286173)) (node (lf 129207314800843) (lf 115461539487826) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726093) (lf 1062960575552520266) (lf 15906726093) (lf 15906726093)) (lf 3342701)) (node (node (lf 1400995) (lf 8043744270026546003992) (lf 1400995) (lf 1400995)) (node (lf 1089988771729391762) (lf 945860934504169484) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315186360) (lf 7748371178268217606156) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 963877532842246168)))) (node (node (node (node (lf 1597573) (lf 1008895937198424092) (lf 1597573) (lf 1597573)) (node (lf 15637880999) (lf 10469900316) (lf 15637880999) (lf 15637880999)) (node (lf 135804250415315) (lf 1004400583371014164) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 7453367388276404027404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 42333143965709) (lf 112161125400640) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651925142) (lf 123159664394326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1004410480183771174) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 6936741473815424745508) (lf 3326221) (lf 3326221))) (node (node (lf 12282175639) (lf 1135043458626453624) (lf 12282175639) (lf 12282175639)) (node (lf 125907840311429) (lf 9298122895628379537484) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 1044940129527726140) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 8707773033276978577468) (lf 3178833) (lf 3178833))) (node (node (lf 221207) (lf 119854284357648) (lf 221207) (lf 221207)) (node (lf 130305886871749) (lf 107764957872136) (lf 130305886871749) (lf 130305886871749)) (node (lf 7718199347) (lf 1062977070374420584) (lf 7718199347) (lf 7718199347)) (lf 3473791))) (node (node (node (lf 2483134469) (lf 1335360) (lf 2483134469) (lf 2483134469)) (node (lf 1400973) (lf 8043744272225569259548) (lf 1400973) (lf 1400973)) (node (lf 66526963769431) (lf 972858889278578708) (lf 66526963769431) (lf 66526963769431)) (node (lf 115457138689183988937637950) (lf 7231862348601457147924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3154239499) (lf 138551888470140) (lf 3154239499) (lf 3154239499)) (node (lf 33539064422427) (lf 109963645943866) (lf 33539064422427) (lf 33539064422427)) (node (lf 942183) (lf 1004410480452206634) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 7748542328248197529636) (lf 3490079) (lf 3490079))) (node (node (lf 119307280507029) (lf 1116978477548142608) (lf 119307280507029) (lf 119307280507029)) (node (lf 118210990497927) (lf 9150566958536455831630) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 1044942872669577284) (lf 15638241481) (lf 15638241481)) (node (lf 3342681) (lf 8707836091368343273546) (lf 3342681) (lf 3342681))) (node (node (lf 1237135) (lf 13423018008) (lf 1237135) (lf 1237135)) (node (lf 1071978770998051014) (lf 127550328922120) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986896983) (lf 846766893925957640) (lf 7986896983) (lf 7986896983)) (lf 13423108112))) (node (node (node (lf 2617434119) (lf 917571) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 13423296570) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136904298930329) (lf 1004403882979688484) (lf 136904298930329) (lf 136904298930329)) (node (lf 2105473) (lf 8707664924895688933396) (lf 2105473) (lf 2105473))) (node (node (lf 10403094675) (lf 113257214492707) (lf 10403094675) (lf 10403094675)) (node (lf 1423172670715281436) (lf 981896882375311436) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 8929278100447367282850) (lf 882803389875388466) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 7969822195638356869162) (lf 3457327) (lf 3457327))) (node (node (lf 3959644179) (lf 102258876825616) (lf 3959644179) (lf 3959644179)) (node (lf 127557845983428) (lf 9298276023513268551766) (lf 127557845983428) (lf 127557845983428)) (node (lf 16846250155) (lf 1062958376529264710) (lf 16846250155) (lf 16846250155)) (lf 3228003)) (node (node (lf 6510092321) (lf 963880281621315608) (lf 6510092321) (lf 6510092321)) (node (lf 1513262256589733904) (lf 860288693293219852) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 8121032793) (lf 1062968266563715080) (lf 8121032793) (lf 8121032793)) (lf 138551552344080))) (node (node (node (lf 1138699) (lf 1116999922186387510) (lf 1138699) (lf 1138699)) (node (lf 1089971177395601554) (lf 14362935382) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956382669815962) (lf 1004421475165995044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 7969876226739257507860) (lf 3187075) (lf 3187075))) (node (node (lf 86321931657349) (lf 1008926176385433690) (lf 86321931657349) (lf 86321931657349)) (node (lf 96718788228421268288241696) (lf 1117012567778066522) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676901) (lf 891817741928415288) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 8707709980683172020280) (lf 3547567) (lf 3547567))) (node (node (lf 10477894764999764770828) (lf 981896874993221648) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8043708269824413548682) (lf 105012755791880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135037413930598604) (lf 972892974609006674) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3178869)) (node (node (lf 160535408844834) (lf 8265123213309972791320) (lf 160535408844834) (lf 160535408844834)) (node (lf 729171) (lf 972854491702034444) (lf 729171) (lf 729171)) (node (lf 1153058409375531192) (lf 8560036924712169029644) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 107212585173016))))) (node (node (node (node (node (lf 548869) (lf 13087506460) (lf 548869) (lf 548869)) (node (lf 1876133) (lf 9298167903037351002136) (lf 1876133) (lf 1876133)) (node (lf 729157) (lf 1062954524816015372) (lf 729157) (lf 729157)) (node (lf 8255266907) (lf 8560090967907697573900) (lf 8255266907) (lf 8255266907))) (node (node (lf 9597722763) (lf 918841538850160698) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 113263388508236) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698520733) (lf 1062972118612672548) (lf 14698520733) (lf 14698520733)) (node (lf 3285391) (lf 8707754996888236507156) (lf 3285391) (lf 3285391))) (node (node (lf 85771907383428) (lf 1135026965952036954) (lf 85771907383428) (lf 85771907383428)) (node (lf 614467) (lf 138551887888496) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 972882535221231672) (lf 7047274567) (lf 7047274567)) (node (lf 3342661) (lf 7969939296925250109496) (lf 3342661) (lf 3342661))) (node (node (lf 10537361557) (lf 981897974504865808) (lf 10537361557) (lf 10537361557)) (node (lf 5167996997) (lf 122605478772744) (lf 5167996997) (lf 5167996997)) (node (lf 7449731119) (lf 1062964973599031378) (lf 7449731119) (lf 7449731119)) (lf 3449251))) (node (node (node (lf 1335435) (lf 1135014318951071772) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 918844285615964188) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 882786897200971796) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599021) (lf 7748542315054057996300) (lf 16980599021) (lf 16980599021))) (node (node (lf 9887797112474236461060) (lf 138549404860480) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 66524816023607) (lf 136354072559706) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 1004418176765280294) (lf 1843423) (lf 1843423)) (node (lf 3293461) (lf 6936804524210208047140) (lf 3293461) (lf 3293461))) (node (node (lf 14429642887) (lf 83567178874896) (lf 14429642887) (lf 14429642887)) (node (lf 1026932878448541828) (lf 9298167931624653324364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642343) (lf 891820484734795844) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342673) (lf 8707773037675025088580) (lf 3342673) (lf 3342673))) (node (node (lf 778255) (lf 138546787516432) (lf 778255) (lf 778255)) (node (lf 15906480325) (lf 122608834625544) (lf 15906480325) (lf 15906480325)) (node (lf 16309182643) (lf 1044912086343319560) (lf 16309182643) (lf 16309182643)) (lf 112161125400643))) (node (node (node (lf 10000375941) (lf 13691805772) (lf 10000375941) (lf 10000375941)) (node (lf 1351821) (lf 16912449582) (lf 1351821) (lf 1351821)) (node (lf 8120901657) (lf 1044916484390510612) (lf 8120901657) (lf 8120901657)) (node (lf 2105535) (lf 8560027921910960783380) (lf 2105535) (lf 2105535))) (node (node (lf 113259295359110) (lf 981896882039767116) (lf 113259295359110) (lf 113259295359110)) (node (lf 94905178124558541550600218) (lf 13422690368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 972870984376451114) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 8707908128071660404772) (lf 3260709) (lf 3260709))) (node (node (lf 828750302635278484) (lf 524304) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8486430125394151096454) (lf 1117005965339525198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 909835989198389318) (lf 7315742763) (lf 7315742763)) (lf 3490139)) (node (node (lf 8191210140627507527822) (lf 123155503644696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6510207053) (lf 860268902083624972) (lf 6510207053) (lf 6510207053)) (node (lf 16712130803) (lf 1062939679260966920) (lf 16712130803) (lf 16712130803)) (lf 117658683621392))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 13355901063) (lf 13355901063)) (node (lf 63225878437907) (lf 138550948364346) (lf 63225878437907) (lf 63225878437907)) (node (lf 1117015867454455960) (lf 891817740586237988) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8658034801) (lf 7748461254658811691028) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013756563) (lf 1135020368882270286) (lf 12013756563) (lf 12013756563)) (node (lf 139100906021021) (lf 963883583377424462) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 945860937054306354) (lf 7047258149) (lf 7047258149)) (node (lf 3326259) (lf 8560235099588448108586) (lf 3326259) (lf 3326259))) (node (node (lf 14698127515) (lf 123151745286160) (lf 14698127515) (lf 14698127515)) (node (lf 99740291179273090748661770) (lf 1135030259722092640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623630630988) (lf 1004418179181199434) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3228009)) (node (node (lf 1335331) (lf 8043699234030272217112) (lf 1335331) (lf 1335331)) (node (lf 63228026183699) (lf 1004410478438940684) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905775456473) (lf 7231790286609372577804) (lf 136905775456473) (lf 136905775456473)) (lf 89620398735384)))) (node (node (node (node (lf 155659) (lf 918823944650850332) (lf 155659) (lf 155659)) (node (lf 10847144912192639614982) (lf 10469507100) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1761367) (lf 738671709124853780) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 8560117989505461846028) (lf 16980599003) (lf 16980599003))) (node (node (lf 11476787339) (lf 1008908582051905594) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258007) (lf 136353133035596) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980385949) (lf 1004400584578973734) (lf 16980385949) (lf 16980385949)) (node (lf 3211529) (lf 7969939277134040809492) (lf 3211529) (lf 3211529))) (node (node (lf 5838675991) (lf 1117015865977405536) (lf 5838675991) (lf 5838675991)) (node (lf 1663171) (lf 8265069198701746569292) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1062950674377728056) (lf 6912794663) (lf 6912794663)) (node (lf 3260743) (lf 7453367414664683094076) (lf 3260743) (lf 3260743))) (node (node (lf 12684861589) (lf 1135020364117164048) (lf 12684861589) (lf 12684861589)) (node (lf 42336231399437) (lf 105014500835336) (lf 42336231399437) (lf 42336231399437)) (node (lf 70926084186217) (lf 1044953867785855064) (lf 70926084186217) (lf 70926084186217)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 13087146030) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 7896125283639350624284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798002144061571222) (lf 1004411578487455764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056863) (lf 7969939272735994298380) (lf 1056863) (lf 1056863))) (node (node (lf 112710479093893) (lf 113263121031246) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711622839) (lf 138553498501216) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450662432) (lf 1062954526560845862) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3375389) (lf 7453331372673524531236) (lf 3375389) (lf 3375389))) (node (node (lf 31337759285257) (lf 1008889885857349648) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027664488512300269574) (lf 8043744299713359953998) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361844068098150) (lf 1004413780731969604) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3424597) (lf 8707836088069808390212) (lf 3424597) (lf 3424597))) (node (node (lf 1319055) (lf 7526974227183351070744) (lf 1319055) (lf 1319055)) (node (lf 1062962225558880396) (lf 115461539381256) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1024115) (lf 882786895388639240) (lf 1024115) (lf 1024115)) (lf 89620666875920))) (node (node (node (lf 13221666949) (lf 14631329882) (lf 13221666949) (lf 13221666949)) (node (lf 1941645) (lf 12214337590) (lf 1941645) (lf 1941645)) (node (lf 136904298930391) (lf 1062972117538930708) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056383) (lf 7231871355800711905300) (lf 2056383) (lf 2056383))) (node (node (lf 1204243) (lf 112163273179212) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 113257214492736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 1044957720505810986) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 7231970444888118886438) (lf 3211559) (lf 3211559))) (node (node (lf 972878685320454294) (lf 14362001424) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 128106595147973) (lf 9150566962934502342742) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 945864779774967878) (lf 16040960235) (lf 16040960235)) (lf 3408225)) (node (node (lf 4362346525) (lf 819738699360550936) (lf 4362346525) (lf 4362346525)) (node (lf 6510206993) (lf 738667311078342668) (lf 6510206993) (lf 6510206993)) (node (lf 16577880279) (lf 972878680487821320) (lf 16577880279) (lf 16577880279)) (lf 123156241842192))) (node (node (node (lf 13745036271621) (lf 927841589735833654) (lf 13745036271621) (lf 13745036271621)) (node (lf 92487031319406406267060242) (lf 14362001472) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12765696389844703002650) (lf 909817291058266148) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8657969217) (lf 7231970434992514236436) (lf 8657969217) (lf 8657969217))) (node (node (lf 1677893651) (lf 117658683834454) (lf 1677893651) (lf 1677893651)) (node (lf 532543) (lf 1135020369217814606) (lf 532543) (lf 532543)) (node (lf 827461) (lf 1062954527366152242) (lf 827461) (lf 827461)) (node (lf 3277117) (lf 8707691962986127622194) (lf 3277117) (lf 3277117))) (node (node (lf 14698111115) (lf 113263120072720) (lf 14698111115) (lf 14698111115)) (node (lf 129206509478091) (lf 105013293342740) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788191944845590604) (lf 1044946177043005514) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195245)) (node (node (lf 417827) (lf 8043708241229526974488) (lf 417827) (lf 417827)) (node (lf 133605361344659) (lf 909832137485139980) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303956054201) (lf 7969660049559096819724) (lf 141303956054201) (lf 141303956054201)) (lf 927831143637172248)))) (node (node (node (node (lf 1138821) (lf 963877533110681628) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 117658213859356) (lf 1368229) (lf 1368229)) (node (lf 103367511432038939215151126) (lf 860280997248581652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 7969840193544191967244) (lf 16846250203) (lf 16846250203))) (node (node (lf 13624500363) (lf 1135009371618508858) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 13825343566) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499271324) (lf 846767995786592294) (lf 138553499271324) (lf 138553499271324)) (node (lf 3178765) (lf 8707836061681529323540) (lf 3178765) (lf 3178765))) (node (node (lf 5838921751) (lf 136352529055856) (lf 5838921751) (lf 5838921751)) (node (lf 125907840344261) (lf 8043744298613848326220) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 1004410481660166204) (lf 15638257831) (lf 15638257831)) (node (lf 3195211) (lf 8707746011679214305340) (lf 3195211) (lf 3195211))) (node (node (lf 270359) (lf 1117010363385823248) (lf 270359) (lf 270359)) (node (lf 7315496973) (lf 105015708942344) (lf 7315496973) (lf 7315496973)) (node (lf 942163) (lf 1062972122102333528) (lf 942163) (lf 942163)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 12483584058) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578863022218) (lf 8043708243428550230044) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510288983) (lf 945860935041040404) (lf 6510288983) (lf 6510288983)) (node (lf 974959) (lf 8707836057283482812428) (lf 974959) (lf 974959))) (node (node (lf 1171471) (lf 136352864952440) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 1008916279908368438) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1004403883382341674) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 7748515306650433257508) (lf 3490077) (lf 3490077))) (node (node (lf 84628054144109948558278664) (lf 85766202163216) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 127007486189767) (lf 9298122896727891165262) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257865) (lf 972885278027612228) (lf 15638257865) (lf 15638257865)) (node (lf 3539287) (lf 8560235117180634153034) (lf 3539287) (lf 3539287))) (node (node (lf 1269903) (lf 100065759117336) (lf 1269903) (lf 1269903)) (node (lf 113813078204559) (lf 118753631862792) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 1044916484389896200) (lf 2023543) (lf 2023543)) (lf 102265520603152))) (node (node (node (lf 1543577607) (lf 15033983072) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 136351656640566) (lf 25841409253391) (lf 25841409253391)) (node (lf 136903762043033) (lf 1004396186398179364) (lf 136903762043033) (lf 136903762043033)) (node (lf 1958111) (lf 6789167512429386874900) (lf 1958111) (lf 1958111))) (node (node (lf 3422773267) (lf 981897979403911246) (lf 3422773267) (lf 3422773267)) (node (lf 68723839311931) (lf 1135043453861691456) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 860290894866645042) (lf 1925283) (lf 1925283)) (node (lf 3309867) (lf 7969885243834116915238) (lf 3309867) (lf 3309867))) (node (node (lf 1946378251) (lf 16643981328) (lf 1946378251) (lf 1946378251)) (node (lf 127556839325892) (lf 9298167937122211463254) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943819) (lf 1004421477447696454) (lf 16040943819) (lf 16040943819)) (lf 3539297)) (node (node (lf 6509830169) (lf 963853888912883736) (lf 6509830169) (lf 6509830169)) (node (lf 7583932433) (lf 860280996711710732) (lf 7583932433) (lf 7583932433)) (node (lf 16577650871) (lf 1044946171204288520) (lf 16577650871) (lf 16577650871)) (lf 136350381572112))) (node (node (node (lf 1188963496369373188) (lf 100066497790006) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 133603213598867) (lf 16643981376) (lf 133603213598867) (lf 133603213598867)) (node (lf 14698569883) (lf 1004418176631062564) (lf 14698569883) (lf 14698569883)) (node (lf 17249018081) (lf 8560136008302017871892) (lf 17249018081) (lf 17249018081))) (node (node (lf 1946329093) (lf 1135024764781297750) (lf 1946329093) (lf 1946329093)) (node (lf 1564859) (lf 1135024767264325718) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 882810542673657912) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 7231970454783723536440) (lf 3440961) (lf 3440961))) (node (node (lf 33537319477261) (lf 136352864600080) (lf 33537319477261) (lf 33537319477261)) (node (lf 120410416439435) (lf 118760074371160) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484325) (lf 1062960569982378058) (lf 16980484325) (lf 16980484325)) (lf 3285391)) (node (node (lf 1466531) (lf 8265105198911463276568) (lf 1466531) (lf 1466531)) (node (lf 1089990970752647314) (lf 945832893937762316) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315055288) (lf 8560027917512914272268) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 1008895936929988632)))) (node (node (node (node (lf 1138823) (lf 1008913529384468508) (lf 1138823) (lf 1138823)) (node (lf 1515685) (lf 136349911810076) (lf 1515685) (lf 1515685)) (node (lf 119311441748119) (lf 860288693830090772) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 7748515293456293724172) (lf 2072701) (lf 2072701))) (node (node (lf 9887580933094851559428) (lf 113260637044800) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 14362214486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 891817740720455718) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 7231889378995314442276) (lf 3457297) (lf 3457297))) (node (node (lf 14429659287) (lf 702645106632753168) (lf 14429659287) (lf 14429659287)) (node (lf 1026932878649893058) (lf 8265123241897275113548) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781927) (lf 1044938474623066172) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 7969939299124273365052) (lf 3211601) (lf 3211601))) (node (node (lf 221199) (lf 123152819290128) (lf 221199) (lf 221199)) (node (lf 112713566560397) (lf 107758515421192) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 666609712007053320) (lf 16577880275) (lf 16577880275)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 548928) (lf 4630618117) (lf 4630618117)) (node (lf 1941675) (lf 12214255662) (lf 1941675) (lf 1941675)) (node (lf 53332287348761) (lf 972882532805312532) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105595) (lf 7305649324896429572116) (lf 2105595) (lf 2105595))) (node (node (lf 3154239495) (lf 927853684363739212) (lf 3154239495) (lf 3154239495)) (node (lf 32439015923739) (lf 927843785336537146) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 891817740988891178) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 7969939285930133831716) (lf 3522847) (lf 3522847))) (node (node (lf 119309428007063) (lf 1134992876326060048) (lf 119309428007063) (lf 119309428007063)) (node (lf 127008023109831) (lf 9298140911126400680014) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016073) (lf 1044957722250641476) (lf 16712016073) (lf 16712016073)) (node (lf 3359067) (lf 8560262143176444936274) (lf 3359067) (lf 3359067))) (node (node (lf 1564823) (lf 112160387203096) (lf 1564823) (lf 1564823)) (node (lf 999912930287337614) (lf 127558314950664) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896951) (lf 891802890870751240) (lf 7986896951) (lf 7986896951)) (lf 112161125400592))) (node (node (node (lf 4765048839) (lf 1597552) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943849737030778894) (lf 112162668904506) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 136903761928345) (lf 860290893927120932) (lf 136903761928345) (lf 136903761928345)) (node (lf 8658067577) (lf 6936804515414115024916) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013707411) (lf 113262784806990) (lf 12013707411) (lf 12013707411)) (node (lf 1423205656265465914) (lf 1008918480139583564) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876069) (lf 1004410480989077554) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 8707691958588081111082) (lf 3506479) (lf 3506479))) (node (node (lf 6107389979) (lf 1116994970222805008) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 1008926170815397978) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1062958370959122502) (lf 15772246187) (lf 15772246187)) (lf 3309923)) (node (node (lf 10805813401) (lf 1008916277895102488) (lf 10805813401) (lf 10805813401)) (node (lf 1513271053890732048) (lf 1004403881369075724) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8121032761) (lf 1062977062656868360) (lf 8121032761) (lf 8121032761)) (lf 878287699444989976))) (node (node (node (lf 2885787659) (lf 1135007172595253302) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376418857106) (lf 14631370842) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101288653) (lf 1044940127917113380) (lf 15101288653) (lf 15101288653)) (node (lf 3195139) (lf 8560172037099036901396) (lf 3195139) (lf 3195139))) (node (node (lf 702645114753925252) (lf 119857707090010) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11806492703664705601568) (lf 1135026966287581274) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15369543845) (lf 1004411580903374904) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 7748515317645549535288) (lf 3178821) (lf 3178821))) (node (node (lf 10478020867438799962132) (lf 1008918473160097808) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8634004080183119200394) (lf 76972189384712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 1004421478253002834) (lf 1957999) (lf 1957999)) (lf 3277173)) (node (node (lf 1315106069256880132) (lf 981868289167409176) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5973368853) (lf 1004421473555382284) (lf 5973368853) (lf 5973368853)) (node (lf 2056315) (lf 6789167508031340363788) (lf 2056315) (lf 2056315)) (lf 1116982327987077144))))))
set_option maxRecDepth 524288 in
private def p26506 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40741f1873f0e821e643c9874d0e623f940cb8416a03f19a4221901503a21d5c0bf86b98dfa1ae2807c1dd201d40760af860907c611ba80dc6110595406625584a708c127de2238443087227da80bc2f9023a0a623c2c7870f09405624f81d1095d0fd62d383f4a027058c0548192a02312ac2e9833b08610fd607583f4a01f127c33884af0ee20bfa806c15b07c611b2805c30f0abe13727c4c04b1f110b3617b82cc835706ac0da8146864f0e6c1935009836607040a3500780a20c9a802c0e107ed400e25584a708c9147e25484ab07e1146e28f851b0cb509ae0f7826aa003077c0a34fff862203841fa4ffd8c220b327fdc54703da1a3a7fcc31107e93fde283805b0a5a01dc7fac7690d271d2c3494ff381720972167c2f7059d3fc617b8611059d3fbe272852c845b07b403f822c94af07b403f82309397110421f8b02936f26dc4e58a4f0556295a4e5c2a5055229da4dbc9cb136e0a9c4dd4fed8c9218fc2fd46d7860e153436b8fe89fd706ac0da81489fd307b404282308e0b1d2c3824fe7835606d40a746a78e961a9a30ec4cd099e18727f2c443095d3f8e2c182f50172096a7f0c66505f93f7e181839309d60c527eec395019625fa7edc07f1f893f6627486230add3f5e276854703da01fc7db822f1eee1b027eac60d0ce6196a370c30d095a12ac1a541518f1a1b820a6c14d035a05427e9c0eb07f13f0e01c831500e63ef62d587009f7700e418a4275805e048413a829c9f7302341be4fb387b20f344bc4fa98de61b663cc86d89f4b1d3c358c7930d613e7608f814e8c1b183430584dc9f37155c2c64f95811a0dfa776c08d07011dc637c87538eaa1d4a3b2c60902be0b12384c04f06451b362d380eb04f91a3e2608fbd0add080627382008d17143c02f83328d0b07fc33ec0750bfb1b0c2d5c78f0d1d109e2d584271e1213dc78084f51e160e4c2138f090d921a2c38284f71e0213e41818ea9008a137c18a45ab884e3c2427b8f0109f23e9475444278a4a16ac1128dcf1f523e54782842709f63c2c26f85ab1d5207fc36286850ee2151433e85fc8d0304b403b467d9b9e16ac7548fa909be109c27d8f0b03fe1b1434286991f2a3c143118ef90cfa092c706467d81020e447e145fd8b2215a2213cdcf0b563aa47d484df03fe17f46e78f010a4a16ac2808fa91f2a3c1418384df0d921a2c3828315070a0e3c20584010cfa38347348f07008e06347d984270202053c0f18577093517f629284c9098617f433ecdcf0b563aa47d484df1f2e19f46e78f0300b63ea47ca8f05060e1c241d98f728bfb01a41ae83488b57373c27f8f011f523e54782830709be13f4785838d062a1c0c34287710a8a16ac36685668b57137c6e78fa91f2a3c1427e8f0b09fe3c04183838d062a1bfc33e87590e021a043b28f9b03d614247dd85ab0a5917e62fe86410bf11b367e984fd1e16373c27f8f011f523e54782830709be0e3418a86ff0cfa1d6436684cb098e085c7ce8ecd0a4e01641078fbb050616647dc827d1dd93f4e0f58f9a9f3b137c6e78fa91f2a3c1418384ff1e0213f4785838d062a1c0434087651f3a14b27d4c039006e3ea47804f9589be3e5478084ff09f63aa478581ff1fa3164426f86c30d8a1a0434287650ee214ac29884bb1f9f16c42b44fcd9f561b127e5c047031a02d27cac40b080239a478380e11f293f260ff8fc78d8a1a1434c8fc49f2713242638f929f8b00cc1cb8fc38196028a7e0c24f1c193e5626484c708023e527dfc4c11f7b1db43c687589f770c1c2a284c09f73165c2cc8f0701d63bb20fec1e903f93ede0f4803d04053ed62a2856a9f6703842008f069f63151c2b54faf8c4615b27d6c3150ade1c0c7d5c7830ee13ea627f8ea89f4f16442954fa5808a3e7a7d1c7050d163e8636481fe9f3f137c0ff4f9d8a123e6e10b8ecc9f33175c094829c8e2b1c5433e8f978d8207fa7cacf071f2711cc1fb4f918e2a1e3437f4f8f8b2215aa7c6c7150f1a1b027c5c4d9098e3e261d483269f0f169430d827e9f0b175c094842e8d4b1b1c3bb86a49f071c543c686969f03187c2b985b50b2a13723c4c04b0645042635587550f11040e0848019020512d625384b4800f0e2400345eb8bd6196a2b8c30f1f0115b62b884b90ad93e062af809706fd0c96185835306493dfe30c82ca81bb12ec29540db81ba036c0e3432186160c827b6c067005d001e00380031ed90f0625683c09ecf1b44388c74b0e211b4e7b386d28efb1df47bec78d0e293dee18583269ef319f43844f778f1a1b4a395c70b0e2d1a1e343872a9eeb001c0008f738a0e0cc27b8c3a7064d3dbe34087648e171a043854f6d8a8a0d9a7b5c30b06491b3e367878f0dc51b5e1b3871b0dad3da62b787151ecf1e343b64f658f1e1b3a7b1c0df020d1c6e345871a9ec31e3436646e58dca1b563c186d49ebf0384083469f8ef21a7a7aec123024e00ba090c125024200ba08cc11b023200ba17fc2ef05fd3d6e06f827c9eb3111422189fb886e27ea592c9eb164a10fc58d4f5783be04740a74f5587323c3a0ffc1e903fd3d4e323863f04660b3a7a8c3e311853d3e56f83d912d93d3658083d512e93d2e0308065038d3d1e0258f469e93011c0834da19b423d2401980371bc13d266d08da9007a367a6d0c035007601046d04f47873e0c9a7a2c1dd05f9) (q (ReplayFast.packedGroup 6 0x40d60ee9034a14f0f1c1ea896ea14b05947fe50a382860892850c1d91fc619bc36c86f30601427e02c820e8ddb1bb40bf4f878c923e1c14e509d8166064a84dc0df04f142660948430a12f047c2185095822e17147c046ed8d6e1bb2849c14302053eb602c85091f591e563ca8180a123047c7a2508f82b611ba838d07106d141de051905d8d3a1c1a7e1c52d151f3dbc3804a1f888a40924abc957143e2a3a55ac04b1ee12ac617b9076943f287c246905c955b39d42058f1294ef3f0c2574a1f943e255c53b8a8e954f070c1e04a778916423c5564a1f956a255c8478aad143e29dc0e7904b0df21adc37882db154e2a3e54783d71561423e1ec8ab0a11b1ccc3a8508b889a0fc2844c0f302f9421e3a0874ea10b1314776508385fe0604840c6b70df141fe0b08163005d41f60b28ff0a0f71a743ba50798b9e196a83bc615059a16862d0865aa0eb14b4839cf6f0d8541c638d86bc8abb157411b506f8c320b3a836c67b1f2d412e16d904a8b0b0b642c2506b844e3f8a834c66520cf0bfc832c6250efe1bd2831c0fd01f600ba830c4511f394176558905d1559417e7b7876ea0bb0f644ab505b80960c8282cc6cb0e0d11c6304836108e1415e090829ea0ab186c23e479d8b8a045c20c45858c060564178866303a2127c3a6874f0dd61ac43bf82c7058a05fc0c086250f3a01fc2a3859901a202742b5876d1eee05443ac822f04d6170c2c2875ca0a7011c05a47958e7e1aba35cc6b90f2941460d781bd0291413e08e829ea09b13ec18f504b8cca0bfa553c47f154e056c300846f080a05fa824c5210691411e0ad860108e141162769043a0623f342b7504186e2026281fc335077d40f6079817ea0770cd41e1865108611ab609b86ad0e9140e60e790378cde0bfa81ac67105fd3e967d281808ef71bec3bd502183c6116c25a46ab8d561be280ec13d038d40360ad86011fe70f8c2374fe58c0211ba7f0c1bd029d3f0e3bf874e9f77043c09c4fad80261af27c0c1a90ebd3dce1a784309e8b0cd421847a18cc612ba3cfc0eb0b4e09fa3cec4e90c491e6e2bb8f8084eb0be413a479986063eb23c9c5b920411e461818fc28f1f00dc342478d894240323c3c6691fc91e0e250901c8daf021436b4327861e0c9a3bcc2f51fe51d561778fe08e970c0c7dd4747860a3dca100c1e9040107ee0f481fa86030bbc180425b85ea096a118c1ed046108be0f6822e86d70c1c1b5432d860a0cb2199c30506650a4e1798292841f07ac107425d85ea09721b3c30706cd097e17a825e84df07bc137426d83de09b2134c1ef04d11bf61778f4485fb0bbc17e42fb85de0bea18ac30306290cbe182832e86630c1419843e986120fa2236c4a108d911c6250847088d7128423546bb8dfa1aea37dc6fd0df51ab637e86ac83531d540d446b78eaa1ada378c7550e8d1a863aa86a08d571d5435546cb8de21b2a34ec6f10d391a5637886948dcf1bc437340138e96004a39dc74b0e751c963a587248d371d2c34d46dd8ef21b72397c7870e5d1cce3c387328eff1e4c3c847418f261d023aec7990eb91a263cc86888e7f1e6439f46eb8f321baa3bbc7770efd1ce63bb87388ddf1ddc37747218f061c8238cc7830e311a663c186988e3f1e3c38f47598f1a1d6233dc78d0cf51ca63c687288c7b1e7431e47978f4218f23b0c79b0c791d7e3cf863c8ebb1e5c31e44c18eba13023adc75b09811d663ac84c08d7f1d8426046bd8ebe13020d4c6bd03511aee35f81a88d131aec0d440138d12004a341c683002519fe33f80128cf719ec009420383d213a41015033809e3dea162c2f105890b1e17882c688df128423744138946104a20bc4a3082d105625184148833128c20c4365860e0d921b4c30706d10d8e1838362895f127c2574f7186163dc2812c1dd2049406e17b901a9f130c2c7c450078616401a805c1f520153ff617b8ffca00b0c448024fe98a9a3fa27dcc30f1f713f4e2d38fd29ddb0c3c776503189da3eda7c3c1f71f0d1d9617887649f2b0c3c7ca468b860a1a2a7c5c04b1f151c2618587088f130c2c3c4432589ee0c927bfc2f71efd0f1625683c49e8f0c3c7a3432386160c8a18fc30b063d0e0e187838286fb0c3c1be437b861e0dea7adc1f71eb50efe25683be877b12b41de43c3895a0f0a14dc2f905350a7e17c829e85430be415043f186220fc2168c2f705a10b2e17b82ca85930bdc164421583e6085213cc1f704f109f60fb827c87f30c441fc43f386220fca1a4c30d069110ce2558432886312ac218442f895610ba14cc2f905310a7617c829c850307dc140427b83ee09ea13fc1f704fd08de0fa823686970c341a54347861a0d1a1a1c30d06850d16186834486ff0c3c1bf4381861e0e021fbc31107ed10ae255842a885b12ac216447d895211f2813c30d204d147e188851e9f0b12ac7c246cd83ee1b327ccc2f91f3140be09c87510d531e1c35446e98dd21cd63aa8734a05b05940c9502b848e064a7b8c4fb1ee140a60f1845b029d409e03485210695409624f8671095d3ece1e98fb29ea705b47a94ed58ce2111407990151f4a408a73ece7d1cf70ff420484071cf53a3e16a900e9cfb3a3c20284011cf93a3e747840b1e510fd618883f49c9f393c728840b1da9393e20284011c9d408e0e782d502b205fa795c40b080a3caa810c6690946) (ReplayFast.packedGroup 6 0x332c01b8547078607fc1bf86c11ade3df41d9808507120d9a660c3050b3207bc17b82370a0e444c7bc8759215e1d1c66883b10a8a0dfc66051138d821d8c29591110b22320a888c037040142be2838305215d32fe17b82370cb2070c6ac8c671aba32fc2c880370a8e0f0c100837f0d8a351c7d5910f871215aa857cf790eb21d1c2a6854707620dfc6ba4b9597822e8c5dd8b8917262e542a383050a0e07a42cc87590d8207f2592d0730a55145e2a3875887ff015c59285170caa43fc0df843508620be47bd80150032013c10a8b83099e3fe41ff8bae93d327a458c90af13c9441610d80568a2f2c9402b82f9176a441428b8353042a443600a8322a20b2c9402b9105177643fc5d181c30cb20f0c17b82f9200e3dec5c48015002e00c4025821504022df426686c106fe08dc7be8ba917260ecc04091038a9a0d9a592d10500ae443c8818b24a21300dc01a8c0c99cb00647bd4b25a1fe06fc17b86590386191c0d882f90caa0f0c25a8b250e121e241918149002a005c00c803100a2085426684cf0a2e08dc1bf82812212339410c85fb13d2444c6a94b25a1fe44324f4c40f164a10f422089e8a207015c87f865903860be41e191031ef6005400b8215099a0dfa881c05721fe070c32c831f07860d4c887840f220a193c17b81b905f2401c7bd8015002e0064018804f0096085426684cf046e0a047fc910308fa33948898d4d01960f8c4be510f80ae443c0df81b11ef6013c10c8146a21f443c882805721fe0bdc32c81c305f2401c7bd831f002a005c00c8031009e012c1a9821507861334267837f046e0a048818ce52222114c10c89b7038619641e18cfd2227032c1d98978a223032c4bd510fa20a195402b90ff037e10c45445105a20a015a83ac4e720ea0802886c21b06b5442e385867e9247248c1538926a2130bdc11b8c0117d22df45e6910300b60dfc10083b10d823de43a35107881e3fe46735105a1fe0bdc32c81c305f20f0c8038f7b063e005400b80190062013c0258215099a133c29b823706fe0a04881838b19cb30c46a38cc1175231b4672830503da01fc02d80d12202431a881cc01178e2fa45ed8bef16fa2f345eb830503de034402d80850402440600986c8a14f429c57483cb12e543fe17c90fd8a4201a410a50fb8aa63bb287cc01f016943de36581fea1eb1b0436486c51efa1a6c7d5836701460f442b550f3a10205fa878c4f7206543be34d80a4865b141c19650ed88e63bb2875c0cb00e9435e0408fc4a1a30bdc2aa8f71002e08da815c353063d327e1a98c9989ee0c7a64ac2f705f2324607585a7050132262a9857c98a313dc1a987889827012c7bd4325809e0c925c7c1fb17a6028a374c3ab06451b96001800504621b9413640578dd2304c64c8c9500ae31440df82f7036206e410f8b8f028e324409789bb13720b5481589a88dd3015c62886e919120bdc32786470ac6326464a862d0c4629e4646ca2105aa299a644c05718a21ba417c82f72136323464f8c89031e158c32782f70c8e325431690cb8c460ae45334cad80fe0292654c2b9194b151c52b4c9f80ae08e46284c9980ae09146284bd38d321b12282c3c10695015e6528223194a43446468cad09ce2f4c64c804504021b2436386c30d261c143bb8f6f00ae0bdc17c8a5114ba09942038ca90816304c0a19093056a063c2ed8c95219616d2149c18d1e91015e64c82a305f20c5464f82b5025a2e3c03b807b00ae016c65682f906ba0f5c1ea843508b611542958a53153a14141494c9f862a32b42ed8531193e1164657c3d307ae254a64fc6470caa17ca5e9cb8f17a632bc86b8cad09ce329432381b105f200dc10086c90d861a4c7b790e90bb60ad4096807700b6327c1a68ca9096a16442218aaaa1d316442984bd39ee2013c0258bd3049a32525e9cc1317a6434464682f7036206e416981790326283415c823f1911439e0c9817921cb283c50682d71441438e2ed82b4a1af435c870c4fb074e0c7a86fc50700b60cca86bccaf195a16445414ca583f2435c6528c99044a433e0df81b1219e0d4c0a750cf89ee06fc0d890ce994b435c0df81b1194a051a851c5071fdd32960fc90d721b22e3c851812d1949437620d8ffe994b42f4200805500b6329464f90db88360d4428a8348a1b306fc0d8814ea1af324486b90d585f226dc29f90d4a1af07e411250d585f2434e52889bd054a29a2868c2f705f21b3484d8ca5080a304a374c249195d0a4e14986e90831433e7b5804f028d42d622090b4a19b0bc4301875ca13b06bc0db909ca19729a416b8a5c95d71bec3cb496f95d625bc57483d112e525be1ec83cd12dd2bae4ba8aeb079e2c021f6c3ed086516862d285a0a193180c31250c7808207ea862c09d039a0602861c1b508f9430608f8148a17f024404383aea17b00dc27890bb80ee17f62fe81fe9edb071c0728f6ca17314941ab50b78cee17da162c1590c060b12149c5c5022e0a4a85ac10f0b72105a859c6cb0d7d3e960e8815b1f4a12ba4e5c9df13962bca858c1290865278e4f18af5089227724f1c43d087e278a0b0c161032542be2248b2481cb03a407281c6a15b0bdc0b281c6a157059416749a5888a403a4d0c9a116ca26941e78b46934326841ec83d1168526864d083cd131942a60b19041818641027e1c5091f860c5283ec2e720f9))) (q (q (ReplayFast.packedGroup 6 0x12e40458c311896150c1c681ff0d8a3eac7ec4c1f80ae0bdc17c82b9149a0a142058c1f0446093c6228c4b1a9b1644532478b8df61e2a615cc61185633846308bcd1fee353462d50ff80ae07ac327864705f2188c3168a470d1e083452c4d4d808e10042038c7318f203840a18d4ca1db0e8c87646e784da1b9c35f50fb8cd60c027fbcbcd18b2092c62f8057050a0bdc17c8a4d057208f462a4a0b85ee0be45268a4f05aa282a7e6c0e105253576127862c9a8f087c5ee4ce1959e28ec2058c95080230da567ca3b184a32542028d3094770bdc17c909a8f0343dc3c0408b85ee022a38ac71500ad1d1e02c80768e2b0824112456b8032009405a43a5874a43ea25cc2f70aaa022a1d5cfcd0ad50a0602d8ff680af1d1c25c84e70e2a015c0ff86c31ede3fd451d828119c20e7c1d58acf1781015e51d828119c20e7c1d587150e8e12e4273838500ae43fc6ae8d470b22151482cc56b1f8f43dc3ba4ce199c21c543a384b909ce07fc3618f6f1f8e3fd62838fa69f8f1d1c38a84b909ce015c0ff86c90d361a4c67090ff17462fa4692cfc50196002403a4ce19a4a1c543a384b909ce015c87f8c071aba33845e04d598d921a4c8754d2594760e9c1404ce180b61a160658684996701d47fa852a959f12e43a3805721fe35746598d750a0e016c1d98f7906611cde35d8737216928ee38a8a3b173a12e402b90ff1a4a141c3a384e700b6338251dc7150e8e12e427381ff0e8e12e42738281070a441a38ac747008a00f401b8b7d173a0a041d58747006e00f402284b90502015c87f8b9d16fa2e8c5e0839f000e2ea225cd1050e8e0a045dd803709722b3c38a8d990756416238ad105177612e456787151a763f1c38386cb1eea1d1a38ad105147612e4567805721fe35645dd8747006e0a041c2839f1ade0ecc8978ccb010a1c541b3512f847a12e238ac7150e8d2b3e3a381f9220a0a0488d84ed0756366225cd105177630045678d99225e12e4898512fa20a2b3c6cc8747177600dc140912f047e332c2a68d6f073a416669d81ff20b23f1a898d10500ae43fc6ac805b0e8e07e41408385096e446c1ce8d6f076602048968330a25f44145678d9918021d1c5dd803703fe441402b90ff1ab20a041c286c10d923df43828fc71a760e746b783b301020d9a7e3c747006e0a041c28314959f44146008bbb159e35bc0408fc70e8e13b47bac03703fd2b3e8828747180213b45dd8037172a332c0ff807f1f8d2afe34d8fc49477151c2a28ccb172a35ba3a3c74722691b9615c86e48e8f44c43a340078766001c3958f748e8f44e43a38001220a0a0402b90ff05ee19640e18c7f18ce354c630912f073e31541e18c6d048216441d980b318be2afc56782d5147544e63a38281226244d46a99138a26b1d1c8988bcd00662e22894d129007200cc5f15129973a00fc5be47478502015c8948747226a085c89ccc610756320a89ac057042e1d1c894910505020e1402b90ff18fe319c630839f22691d1e02b82170e8d2f5e5eb8b9517dd44de283852a8e8f1d1c6418281070a441463f805721fe319c89b8c552267151c8995137a20a31fc02b90ff18ce0a041c28b95226b31b42a2913389c2141c2c8852b20be15aa3a3c747226208fc62a5131842e015a3a3c057042e44a48828281070a015c87f8c7f18ce31845e6839d00fe31b41d9854d06ce1c5c385874700b62e22897c385073e0eac6368c830a8a0ecc0428747225b1cac1b3512b802a3daa894d10500ae44a410b8c7ea2531394140838500ae43fc18a87011ede1c1c34a86ff1ef2085c6338b891983016c2838cc0970701048848b82a24f0ae465c428180ae086c1404d53808a354a892c0d101a6316464a8c72a24701fc0408cb9172a34aa140c057042e0a02890c7110d792e5e01c87070e021a547b7807705523fba140c281172e446e88d84e709ca318288dcd3b09e631fa5cbc281172e015a88cc4cd0af93fde1d983308213042409c4d5380722e226a6c18d020133f601c8ff6976b11cc1f84b97972e318463f82f9176a255c2ee85df18f2316c15a81431857102c6064b97a1fe191c17c8655172e3564692804519fa176c2f985f503fe1b0c7b78fef0802102c2818d4d185608540708143002a041267ed0ff05f2255c2ee85df1aa633f415a8143081630aa5cbd11b172e2ed488c804503fe1b24349812d223e2eea88cc2f9136e0ad46854bb58c8e195410c85f4972f2e5c5da85db008a44640ff4bb5808a0be415a8957025a07fc3648693223e17742058bb502862e0a88fc05b00ed2e5e28380450c8e19542fa8957172e016c0ff86c10d921b0c7bc87051ede0cc418a83c90a552e5e2ef8b96a23b010409790baa23734ec5ce850705f200dc02d81ff0d921b0c3498f6f00ee14b409685db136e0ad467b50e3825a438a88cc6c31ede428a88bc05b025e01da045c08b046d445603f80a2a2273dbc29551078d921c1418a50af9f460c52670c1ff0d821b243618f790d263dbc660c74700ea32fe1e8852a996700dc3608200972b0bdc1ffc55f012e08da140c05721fe0bdc17c83ff0986137c26284c709fe13dc27d821500aa007c010823705022e5417b82f9050208dc65f8ce118b233ac6598cef060a141c0f480370a8e07fc3608f790eb20ccc2cb9106997f0bdc11b8659038632fc6608c7f1b32) (ReplayFast.packedGroup 6 0x13ac2018d73071a15148a1840b1892442c6c283e3177e00e43a586ff0e0e3df434a8369001201da351c40b0802279c624432b8c9a191425384a90752124c4f08494807700ec6c2914307c600ec6c284031ae61a8c32284a70ca612a4256840507fa31246c881430bea40641a68d5b07662ce459d83d9130d00ee2018d73095612a41f9851f0042133c26386e11ab600ec1d989ff080635cc89a8f89180900ee25484ab07e6008428f84cf0dc2356c26380191ef6442c624830b1fa633b4068859903de27fc27484031ae6151418391430e361c6435e832b07523014040803b0d05348606583b3130d27fe6ce8d21221636144ff914f874e452e27d90329f93125c0ba80a49a43281c6244ccf892a3efc0c94a07895612a420584051a7e36147b8801907e5280625584a9095a0df41bd802509a60fe2201c4ab0952100c6c284ad14020e0c01283f29403100c6c284d30a3d100e25684a9080630144f9c3a31f71100e2018c491366129c25489f3031e12541cd89ff880234fa4f9cd9d1a4227cc4f68ccf00fe151c25384a90926125c1c2839b02ea34fc01f80a50d3a1dd47ec49f38c9a191431649ed895212b404b855f070526ce1d08fc88807100c69f89b187362752498c61f092d1a8e8a186a31b0a24c425384a907c626cc4fe4931895212b41f189ee9257032c1d9892a8d4726c48858c490d4630141d48a068d4712a428f84d3095a12ac1f98025070635cc18384cf00421b846ad910b18920fd467681ef019e129c498861f092e05d401d808101f21a8c33d805b177d279e8858d8493670f344ff49b19262187c25384a9092524c649889b3137e129c2548493092a36743268645136234fc4ea8d73072230144f0c1910c59275625484ad06fa0dec00b84c51ef526c68a5838d1ae524c68a184a7095a279c62489310922102c69f83a9073630146b989e1136227c40bc8437201e27524f0c4a70766356c4f08a0307a224ba4f0d143086e0f346c8834d13c1279e8a184a9221636144f683e3140126ce4d989e7126227b6248810293cf129c25484ad13da27f44f783c713cd27b64d9914322160f8c6c249b3895212b4624914f1f9235cc4d98a0113e60d844f649b39892453c7e48d730c5626cc55a8a069367348462481b3037612a42568c05032605e44d789b306c226c28a7c3a7140f102c69f4931894e12b44f98a07079e24c28a2c4ab0952419a8a1c4ab095a450c8a2514d8c9a1914819818f09f618b28a5c4a9095a3ee47e48c05073236724bdc4a7095612b48a5899312f60f1c4c2514b895612b48a583cf07aa2c2a8a5c4a7095612b459883cb1631452603980a10d231a64348514781461a643415145894e12ac2568b3116a60f444c95143a2860f341ec8984a28712ac2568b33079e26528a0c4ab095216542cb8bf901c20fe2898d13108162f2a898d10b08022fe2885c4ab095243d607083f2a0cf0c447e9504997da409c5ea4fc9895212b47e3c55306f53efe25384a90c56124a7d0c61b02e20b3a7cfc6650c02419a7c7c06920913976547852a9cb702042a290f49cab14541a34e478d363e8271fcfc7115137ce7df88a89b6f1a74656437f8aa60dfa692c55f070133062708ff520e607fa14ac04b00a2013c0188019002e005427d831d063613dc202829491530e5c7c74469872e164457040a7872e032c053433381020e440514295852a3a647238db71be240c436486930d3634946f84295852a36e46d48d9f20621b143618fab1ede37ca09fc145027e071a14ac4c7098a137c2618cc1052a0ccc26284df115239041c0837f08d20ec42cb84c31caa37cc3b68e3f0ee539561d887630ed238fe7bc87290d3644f471f8349081e44c41f44df389be0e5c2c8856d8ada16c42984de98926126c6f0c16708f922a60ff86c90d361a140048fc486673924746859703fe0e041bf86c10d9211a41d88f790e521a4c89e8e870692103c1f480cb001601d214ac3331c92165c0ff86c102a222a425d854d1cb60a5472e80d904da0adc11b42959c9207fc3618f6f0d823d8414a913b050609f214ac52d1caa177c7368295042922a60ff86c11efa07a42cb808106121d642838e87068e0ec41c5836687cb19ac7c043339bc20ccc7be876d221d0cce1c8854501020c2489a836907620f8c1f283471c7e141c02d83331152442a6f0c0811f91330626284df098637cc6f083fd1f3e37bc36086c90d8a1b0c7bc86931f563dbc8a08cc11bd14506394859717962f1c1a38349081e108c8878deb070211ec1db8469038e0fa42598591001614c403b85db025a119a887c5450b22443a89ac0810a8a44d289fc175093144f6283805b06610a062838280a277142484f51398a0e14b289ac39106cd44c60078fc4a163175c8584f69810215141c88f6906cd44be119816d0591441606c826d220a07fa841cf650d8530c623990048117022c6189082a20f13c42cc81ff04d644160a886c0a107092c5f14c318116092c6184ff7871a301a6a6c1cf2105308e279804503fd022e0458d130816308a045c08b17c630c62058bc6983f0e342a2856e9837015c0f582f7041a082c35f867b0a8601f411b408b985633840458ce119b6015c17b82f9047a32e415c8a4d050a33dc12782231a82353469d44b9801e09b2045c08b0816306a045cc1f081613cc0228c17172a)) (q (ReplayFast.packedGroup 6 0xfee46e8c1506d20fec01d89ed18ae151c27088a90ee61a6c7ed8b8c87f700ec46e84e106d227b44d8910b097e322c01d836911ba26c4547910b13da26841fd8cc2934300ec62988dc897f12fc4d08ca2951f442c4f68a8f1946165c6298cc29947442c2cb8d34951f442c27089ed151e322e65e8cab1a6a07b42a383091be52a3e4f68c5319922a3c2ed90030286177c65b4c53873200fc27083e7862a151c03f8399007e0f9a547c399007e138410b8fc3191527565478fee93430e6401f84e1062a328c38148dd86d200ec46e84e51362351246ec03b06d2313c8858d8b13da335468084a9095a23741bd854313aa351401f89a10dfe0e5418a49a183da333a46ec8dd070a00ec1b489a1062a0e6c6a249a187361c047b78c4f1a02351429685db1342177c6cb8d3f1a21305601d8c1518a633c2680c4ab095a14242838d2099e300f45e28d731ab20802676c02501fd333e18485970eb132c602c878e99473eac4544c5398a6151c01e803b09ce38fa629c36913da305460c89ed19aa00ec62989ed2216330c651839b080232f2651c4a709521252629c175007a139c62986c90405314e4f6869b0e0a314c1c2839b062a32f2629c9ed095212b41be837b00fa13140529033073232f260ac9b306d1268625584ad0bba3fbc85185091a4126561d9832a8d03417405243e7894e12a4651436987ce3054340899518a60e442a289a1007613848858cb10c3e15bc3b9869b0666032c1b44cb187ce30544ca8681007613844d08c5301020e4425384a9092e05d4052869d0eea443a629c9a100761a042708c7103fe00ec3618f6f19da26762708fa6932b26745d683e7182a1a042a28081221626544ce8ba10732268401d84e1094e12a46298ca38e0e1c0c34e8fab014a15bc0ba8930933b0f9c60a899513421a04885803b19460c1c1c88cb11a6a00ec65584e10b2e091411c8d17133a32f2658c03b07ce305434083910a8a02044d084e1094e12a43a587990e0e187c34e8fc8994713846768d2f07321d2c38387010d2a3dbc10f8d011fde176c2f18d6d2006085c0968747194526763118ffa932b01344d08681221600ec25584a909fe3dec1c283691962359c2c880cb133a0f8c4ca4cb181021384887907b1f890da627084a709562eb45d980810a8a1644887876d0ee63df434d913506d20ccc1e783e316a526860198bad007a00cc01f8681171a2e84018803b0c8a129c32984ad09fe087c7b58b99000e2e9c1a68bb90bf6178c4d046818d0223760198bc48d032f146b98d7901020c1c01d88dd0dfe1c1c34a86cb0402321c0268681019e037c33d81ef19e123765e28d79007635cc04083070c9a07040dd8653199e3d8446e8c87009a087c10b8d11053e32c40f5913b0cf60a140678cf1020e426c0c78239059d23766b98081060e07a4273867b03fe033c36486930d02013c46e8d44999f1b046c28d73009a087c10b8d11196207ac6c880cf01be004c67886d1199d364634686819ae61a040824d858402321a6b9c4ab095a016c02c8d219ac2409c6584ccf850a44ea60ac3e7199e09248a7910b1829333e885803d0076139c6678fa318a5333e01d84e703d2333c8a78d2f1a6a32ac66f83070b3a278436087590a9a08fc65e4ccfa29e00ec8a28249047e30540f484e7007a278436086c90e0a314c6978d35195632f418385970a9a1d62629c8dd0802359a60acc65080231da4bdc5090a0e24a6629902718d523761c783148d7b077433883010ee240921f3c03b186a0f9c35e8c2909ca00fc1c783150dfe3de41d9913d170d1c6e25381b3037612a466746bd860e00ec6ad84ad07160ecc49483a7189e13842a28591226a237438b871b1ede1af42d6852892532e1c25680cb12f10f9e61a803b0382129c0d98c2f1a4235cc6148b8707ce313c27d83a7182a0d34621814901960e2c494897b087e25fa60ac4ab095a44341a243e7895a12ac8138c15170e016401980ef187607ac04083071ab613842a283e70ec63e9a1f3c67b07ce1d626b9cd731869348661781b30376026c69081931b0a30a46b9c03b170e0e3c25684ab185e409c6b98c149b0b12b42559027182a07ac04083070076356c0778d8518763efc62784e10a8a0e442cb90709a43129c2548d21185212546c2cb87007612a41d38c4f019616444ce4d21807634842038c429a4312b42558c2f204e30545c38d2118520e3c6b9c4e300b200cc18a87070d2a43aa6adc4ab095a14242838c15204e30ba690c4a91a42356c5c34d21895212b41a68c2f1a422e1a5dfc645094e12ac3299019177e118a6adc0cb12e1355e2ef85dd1a1134fe0a1900299db12ac25685090a0e328c8138d4a995712ac25685090a0e312664e90271a51301625584ad1956409c6ab4bbf828617d2503c32906b527862738fb68d47037c13f432b80be143c19840f580963dc419540ef895612a41f9851f0042133c370403b8d4634fc185803b025a129c25584a913c2312407a8405081203bc6c28d911fa6147c1f98463140e33b42638f8b00320d346ce81ef064e30146ad8bbf1ae60c1402d8081076627fe34189e78e3244d24f0c03b025a129c255910b1b0a0ff46c8914f08c60cac1a68c051ab62efc06589e1076626c46b949e1895612a4256898507c6261a201c10f03ae10fc331902f095d00ee4ff803b1a7e) (ReplayFast.packedGroup 6 0x3840804e179c2e3c641c78f129413282485790a3140542be224844116a5428e21e89f8a133106c1ab50978a320d2a838ca6f14b61e0c538504ba09629d2833c05b0f1d3b5e02d80591dad3f0e2518fc293c714641a149cb93c6272a13ac12504e9418610385009583056c0ac8ac0a0bb13ac67e504b943a0b5453250078cb2192c32b8643200d41260448087038d40be00a8017018d407e1ab835d08aa0d2a80cc455212d401e28d82149ff7136c1fb4109821217927fac0f3203d3fbe26784d30b1911c625284710c121bb20abc1cb05fa1bdc37c86a90d6e055a7e9c1ad085d3efe325865104e63efc1504fc9821a3e8a7e1c5b921993efe0da82d08ec307cc0fb829a82af055c09c46ed8e821d82162c2c505b205643764f1d8a22150233ec0370cfa444260ec58b18393c5e0948fbf2161338e78e8ce31e2d03fe32c865701fd3efe2d382a09f7b3e948584fb9808e04027d3c311061a10aa7d2c1f70622169c26e4fa3888a075c079902f20293e5e304815f08dd38562188e1508553d6623e81b508651ae635c817e94ef29dc864418381e6060a72ec1290541045e08b84169cb703cc50e4e1b8c86194470d4e4780b6437c2b3c56700e938fe1f184169c3711642f94e1582460fda709c1b5054119fe2d5867e9be7409c1ab412b81b604aa6efc3350b19375e6ef8dd70722369a6cec17102d20fda6c8c129053d362e02290ae9b0b06b42184d79835a12d23aac1cf05b61d525b2c7410de9061601e8e472229060e0c181950309055e0ce817e8027055c0094a0996ca282421f8b589acf2a5c4aa83cf1555248e4ab89230552250a6adc95714aa0aa44e44d5987520c826a8c17105a1348602c8cfc933f116422d82b49317262c4cf83c7130134460338423069134062dd810d1f0103fe06d80fe8ee340943b886fc99fb00e403a8cf19f7a1d2a672c3a31f290e3670a838d1c25338e1c78e1a99ab397418a45fd806e17f2667c59d220928161c48e5a84eb136413a479989d61e62053c033014d1e4e21e879293ef27dc5024cc989224532661c4e11fe9307e2758c1e994f1384887447182be11c23c3c49f0f0d321e2798ca6824b049464343ed8b9e0fb2162c2d905892e0e0fc8b82996f073c8254cab83c6418237ec6710df90f9e07683e6994f011418a4ca389ca1d2a117c07f0a8e08ba650c47307013276026818f020d0dc61b880c3077d324e2eb9098991f1444289865a9917018c0e34c8784220a7a2fec5fd00e1314e2d0827e8feb075409c47f38fe61fd426e4c4f839e07640ea891e989323cc21f890c9877283c07989ba986b0b5450b4a059eb228147ac843b16a930762c484dc9833025423d8380982b19cc2f94bf983a206025f9c3f3098e33925dfc4ff200d2e462cc826a964b3ee46b64a8f8cd23e924fdc3a70e351ba63748c8692531c4436448dd806a445a28fc645094e12ac329851e8dd3032c1d985911315147e80488dc819f1ba465080cf042e147a374c0ef12f61494067851f080a0f9a28fc4ab095a24a2067c0cf0a3d1b8625584ad1891147e29283690ee60fec25584ad221625ec28f9027080203d4694451f8a4a0fec885897b19420ff42008c05193a0d345df40cf951e00dc067840512f50d168958344819f033c25584a906223f4c1f9851f0dd2008426791070dc20a0c10a8ca0819f034c06880cf12f6169c37449a1964a07fa067c4ab0952033c06983f912f51ba625584ad13f5140e28385090a0626846028b9119562f5465082190dd12f5625584ad069a0d0a5c8c40b0a0e142429283fb221610044bd49a18a0e142429283fd08122e444bd46e98a0e14243748c0513420ff44bd4ba7831a12524d0c52513422e4688583fa93f7338c8138c8e934307040d986e901da052c2838509180a22a409986530a4a19142fd85e3094e281425589fa92f712ac2568ca7204e3542374c5090a0e22a45478ba7228a12dc28185250bbe2f541b483e70ee61ba44bd8037025a07fc4d086c91a021a4c55a8b91195610046a84bd58c8a194c29285f5094e12ac076900908c92f2e25384ab08c52e9e5d3900912f52e9e0e08653053a142428384b70a06149407683e70dd225ec0968a8f006e07fc36486931722328403b805504292e46370805500ed2a3e25584ad174e409c5c849a1896e07fc3618f6f21d125ee2928645094e12ac32988dd8bea1192454c4ab095a33fc8138c928dcf07a43738759000a3e5a3b9c4ab095a4122374c4ab095a25ea2b3c6950e25145e01b8059217512fe27d804b0dd10fee1b48bcb097e313c01d83e718220fec55a8c2887f70fec25483a5186a0c1c27381e91ab601141c383150dfe1d642a68243183112fe1b48bcb095212b425f89f3186912fe1f38c1103d200ec27385171ab60fec183875b1ede0e242c884bf0a51145e2a28547186a27b460c44c180963daa25fc4c11f5616c42b343fb895612a42cb85991876419c60e43e7848e0da45e5821f07ce2fb48858bf9009a10041fe8be717fe13fc1a68f6a87cf0ca45ef803b042e2f5428481eb07f6302c270910b17f20c2432286530bea177c8a0914308222ffc801812d07ce14b44d8876317e615143ac43fba262453c5f341ed83da138428b43e798162f9c5c08bed09c233f21b4c36913660da401d88dd07f627b460c84e1136230a401f839907cd)))) (q (q (ReplayFast.packedGroup 6 0xfa4364800f0d8e1ddc34d8f77007a137c8e085b1013e0b6411f8cbb14ae12ec83a51c18942128c2cb83e9080a16d40078c270bbe027c67c817521253ebe1b28faf19a613f463184f51a7a129424f91c113c13ebe1b284a5093e350c7d791c70e3a1db41ed85911a7a13e463191c90746472a8e4d1c70eda1b048e491cb9a5a15141258fd91a29468e8dd80b5080a468a8e4c4c509be02348768d33237602d401881fea38f13147be8729235234b404690ed0746034c6994faf86ca350c252849f17ca471c69e85010b220f6c38f876f048a3ebc68a51c1a3821b228e3c4f918c646f4252849f07ba471639386cb206130c620483fd184e30c469951c18e4a0f748dec0cb173d468e0238c26a0c324a41964cd3849e2f925b9c4a5093e0e4c8d1436599a6131c26f84a5093e2dcc1b28395007e101c20083150dfe1c047bc8f7d0e3e0cb46c583db0b22418427e8c7518d231bc80e8c7aa0c336246af8d771b2a4076239841b07e10d962008cd316e6407426384c509be1294250906109fa31d48768c6f070e101c63d91bd18d20cb4001c70d1ef21c6437f836500060c528ded0dd0816303a830ccd30a4a418280ec4c7094a127c5e784fd18120e4c2c883db0e3a3de4196840b080e10048de4b7399a614940fc8501238210042638c230d82101c2058f79065a093c8de4089808e127405a856b011a021c044810116e640728e1c4a1093e12242478b1ea383137c0228395062a1c1c8d3c6cb13c1362e25284a1234d334e26391c309ea13e48e286ff0e0e3df43658cd317862e2c1c991a908022eac5d88473200a431c5c24cd38e021c7c37f8f7d098a129424f840119a60e4c8d483dd0196362c5e78c7521da31ba6c5c4df1b1546f65fb8bc917d643745fe4d098b3209a2669c4c5094a12848de91c11a12032c60491bf06ca021411e8cd2a38b137c8e280390e9610047ef91c0a38b2f0c5c580451fbd470e5de84df0802360c2638ccd200a102c6234ccd894a12842398d71070e1d2c37f8f7d23520d946cd8081010a300c1218ccca37b46f46cd84fd190147061ca8387098a46fc27a8c031ae243b46c151bf981235dc8768d88a37b13d427c8c84a37706348dcc405184d46de8638103184d034e2cb84a109460fa40698fcb184d46d60c48f18a3670e1418f51b1819646728d7c0171ef546b62a98ca0a357021c04683c0a3531294250854506c50cb625284a30659469e0408364a34b12c42279178a34716441ed4d09894a127c6438d0907b946867bb80830462057433d4071a2020bfc0ea8070a33f167413545e38bc614c28cec03300e92e5e28480590dfe2e5c7b0909e8ad3188c27485689a4b0f641e88a94812f025c6924f4b9e9608528cdc5d3086146668ca8a84a32f0e9c815486790ce46562d889568b3f168c2cf865a9a131c84381455f9dda18642af82ce9a0f342468381c6a32705fc35886f505f546462e485c709b9463e2c18778a22b18b42b991149e0f3c1c2008f00a31b0ac4827518b866a3d1489ac1bd07853e0e1998f8322694626087866b06021bdc35487330fea101485a5187889a1aae19a835a8a731aac8ab45338a6614e28c2c64908a6305229cc5390c19460e0138380a303172c218407b85b6353203cc3ef08f9000603d800100f145fe025917d89ee3daa4f1c34313c645ee28e865aa2f3323c2a0517789f63daa8b3c4ff1ed544ae1568f56a203076417f46a5808207fc35280f8a1ff013c19050a58ab60dea4bec48f0922266c1e9897c9edb078c22e8f278cee12d278bc1e900b244040fd4f1389f60e9c2be47f3861a1fca56ac66d0cc62b5275bcb05158a0b6c5154e23831a3ada70ec1d3225536462eb8f1687db175c6c8412382460fb2173c2e72149312627490fe8fff0c347b647f79e262c0c21b8af48fe7146426e44419c460e4c1cb83891c3910f621e8c490ffd10f621e87f7088223aa21ec449087a1fca789c44322cd05ce23b81729c5b155c1bd4e239c460e2c1ca8f269c47388c1c38e2c9d633c4c8aa8eb08a2314442c64c93866a324a70fc4051c3d390e200840b1c85274e16a89d293f310dc4fc5175849218b28b9d0b108c945c62739066a2df03cc0ab4e29872e0e24714516d821e1052881c08522053a7e74f84011d4545ae73084011ccd45a6284899c9ba7102c2028efe9b5f374c6d784011b65374e20584051ba541761c9905c9d6f011c78c4e3d9d6e101471e516788722bca8b2ce45025e3aa27cdc3b51f35443e08c814e8b4f169c8874b8f80fe2e3a8b1c763198545865638ac322bf0f4c562515d88aa3e7232bc6590cae456e07283f29a4313cc690515989ce06128abc66f060145562798d8a826f075409b51538262397a3bdc50920e9164e33785930ef640da8a8c5b908254536186830b06b1377e186830b06a91ae630181590c4b1ae4312496b8a32377a4aec93512d524de0da81bd0132046202fc05f041d24d649a893705b2257249ac2d705b624d28a1c3cb168145068088f450b1944ae0ea81cb126d445e2a7857c8027004c36851158aee1372848c45521213ef62c483351f79443e07583f6a21b255c4a382ab124144164a38957054e250a6c2cd85096943e64ac82db12650d061a0806aa1d7078425a50e98036009c05a50df867201aa857c01521f1428e2a387989eb3192c3288f589e33) (q (ReplayFast.packedGroup 6 0xcd45878b0d09022c542d88b130cee1aaa56dc31d0a4a01241ad831e863b01247bd8bbf209a2ad48a58031069a1cec56d840506391cee5bf8beb179e4184888431da09a0d340248f7b002e452c55a8bbf094a127c39d831d171631a4065832d07ba1cb6390870c863b0124252849f063a0cb4396911101961b2439283dc95b7128c5c28c2d0196391a39dc73b15b60e2c19687130d96431c61c91ad18652b6e5e78c75071646b4637473b97d6353c1c591ad1a911cb618f834d1749112e06583dc814f02840249033189a029c2048d94814f2efc18f8f89190a029c3968c088143138c25084a301421cec56d8395007e101c2258401062a36546bb8d890dfe3de419684731abe106c58b4adb81421cec2008c0916f612746c484071b2a102c6268047031a388c0a0813d209202d239ec35f1b1246fc23984d3200a102c626473b8e760e54127850501a6154c39e89e188022fda39ec4731942005c0128091012a1cf42038bfc8e7b2db424e83f30816107c5e481c7028246d239dc73b008a00fc124824f179d1cee27184070a0a034c20083150dfe1c1c7bc86cb065a093c124873d17fa2fdc39d8bea8e7b1cf456d873b13c231d239dc41b0e752b6e4f08c7a8e7b2784634473b8942128c394c473162d141612784e3070e112c282874b16fd141637f8f7d06d608fc5ec444b807e362c7c8831481a7093c5f884e3072a00fc18a870704921b2c4f08c6e8143350c050824f17ca034c693832d0e261b2c1248c63007a07ea069c24f0a4a0d745f28b9f0066032c25084a3049208fc6318cbb22222e3c069838b1a6634b420d847313210dae25284a1010a15341b5431b894a1284251849f16960cd459c40a19a8609246a18c63173e4444631803709c6128c36086c90d863de43498f6f065a349c0508d3701a634cc20d8adb1f1e326c28480590a560f5c03a40d38d921a4c36087290942128c2cb83e9001601d40658cd281431b0c7b786c90e76138c251849f0bba112c29681350a1233e410c8c9a8093012427f84c501a6028418d85910a0a1cf468f8e1b18de43b463a8f93031a10146074f939a3e31bc0468f75809602d270dd1111fa20c6a393c591094a127c1ed87270d96444268fc4a5093e0e248d483db0e3e1c5a39ec591094a127c1c2839f07b61c743938f7d0d9646a48888c6e8a0b012406985050e791aae2e585f28a0b034c2ee843500920c6c2c880a109ee130c25284a3093e0ea42828b0116a61aac5a045058096416c1ad8d1f1c363c9c33b81af03c217cc05a90af0b9602342824d1f894a128c5a3918716b11cf6050873d063534561a683208e7b164439e832d1ef2458a39ec4a1093e2edc5d2834d0e792f0e39287690a611cf65808afb08fe416a18dc4ff09f6321405084df063634546ca431b86361cf43658f751785345639184ff09f6321426f834d1786357c01b832d190343dc38947238752416a1efc02102010c6e2ee84a3093e112c1fe8409025a36247118c4c814f128c1a68bc31abe00dc72340a18636029c2c880a107be0e1439143df8942127c27e8adf09062b72050c0a70b2213ec60484ff190a02846af832d063b469c38940a189f6029c2c88c0909fe321401e831b02ea0d345e18d95019602841c58d7713c21b24349800102620ff46268d8901c23e4a050c0cb094a127c1ee87270d2a1a748ce80090141029e18d84fb09fe137c252849f063a0f7c1ed871d0e4a3de43b4832d014e357c1a68d950bba14c2053c4a5093e0f6c393869d02ea1ce427c80a717150f7e1ef83970e7334545e743df894a127c6428c0913c21b24392872d07bd0c7618e8ae10e4613141cb838917e20c8400b829519422fda391c4fb18120e2c6bb8d1f06410c7618d831709f90c6e27d84ff094a127c6408c85179e16441cb83db0e3a1c8c7bc8f7d0e720cb46c58c6918de0c6c18e839b15c10c7627f84a3093e0d345c58c7b0bba112c096813107fa303c78c8c7486370c6c18e8ae0990313ec26384df190230242c88faf00320a545bf8bf71ff2444436086c31ef23dbc196853117d6177420d8bfc9f5f30242c884a5093e3454190838507b61c9c365911116fd34565bf803704061b043618f791ede0cb42988beb0bba0d345fe4c8193c213e4640838509f60e2c6bb8d151a3f13ec2628017052a32846c44d15864213ec3608f79065a357c3648693069a2f0c6ca80cb00020ff4204812d1b123c646264c8189f613e4252849f13c21b243928b2787ba1cb60658bc289f3129424f8591072e47141ed40d3809213dc0698c0309ee13ec27f8c811b3640c427b84fb1b360e5c252849f0d921c9427c83dc89fb128424f8487091a2be227cc0cb1779034e02483a9009213dc27d8d9b098a034c27c84a1093e06448e18d1f0c462c842418b2689f30e246b890ed031a0d966c18405188d034e024804b09ee13ec6cd84a5094202d403e808d1ae215141c4836b1efa1db47ec824b1a3d012626283651f5e0e1427e8d43072e0e245f28d2d011a43b469980d30e5a1b2c8dd80491a7a13e463190c720a6309a024c3651f5e13f46a1839717ca13141c48d2d21da34cc1c2808d237614942808049016913f626384f509fa34f4631824f17ca0e2c696824d13c21b047bc832d1862349c69b901d1a6646f4251859709fa318c27a8d3d1a2a278436087290942) (ReplayFast.packedGroup 6 0xc02481b7012a0e041c1839b074634f40f7841d089e3c742a08515078507be5f284a1093e11342ab8b9e809b00ac05084a103de013404a83810bd6128424f802b15451076250849f15f107be01584a50942127c0d681af09662ce40f7841d078618d618d8af8883b19441da843283df00ac250849f09662d7c0f78049000600ac25284a1093e12cc59c841d035e106c1e186430c96102c31a86ab08a62be2355c4a1093e12cc5b085b116c612440f24635836212748488457028245e4623404d8056028425284a1093a127c026841f0c6a0e0c59c837b002e0244228848d08163c645b781c68c6b013420d8635038619641e146358056013420f80a10942127424f81c70122328455184a10bd711342b6c44f0916108e57f85b115f9013601580a1009a3bb420084a1093e2fdc1ca8b1f089a2b72026c04d0056028400180490942127424f83a30802360c5ba8bf708462ec42abc0cb1335108e187844d08a2113c246851300360e0c09c83db086606f478e83c287b7108c1db81c6809b10042058c388057000c23984790056013422684b1089e0f6c024849d22f20dde2008b74809b155c1bb802b009a11cc20584011872127c7e58bf71fba2ec22abc0a1005601342398f950aae0e544f0404d894a127c026402b894a127c015804d88fe0db454a402b88f211cc0018049093a0d9469e8b71009a11348d2401b803600ac0804513802e33b2026c04d065a155a026c049000611cc1b28d33080a309c5b88d3d08f20284187849d093e0ddc28988b30ada013456f456d861e04e47ae84330a2a0ed42f58540809b2dc40018d3d0092127400d8031008e01345f28c63072e13c46a1857d0c5245e464785db0f021e6a1b2d03320560d92289c3350006012425284a1094634f46998d270b2e10145cf8c2700b60cbc389870f0d2a1a1c1f480d919ba07dc09c84331eba011c8d88be4865b129424f8b4107ae262209cc5130b9e1372050c553014211cc1b98375065a155c1cb839300060124252849f0ada04e4312c45315d104e621a84a50342066c0d2849f168616c45a284891472429c22a89f101e6422435986a902720aac566456d899a1134227831f0a8234f22abc4a5093e2c3c240844f09f32c542d88b12865b000c0248d9b1b1240ac2008d428143155c2a9855b09f2028402480031b3640ac6a18b7b093a0cb4258865b083a14162008d88865b128424f8b1f092a0e542058c09031a3132050c4f90aae156c26680030092128424f80a1065a3e2418f902b089a300c1cb8b1e89f31294250849f06de2ce4227848b08972cf42d88b3e865b000c024849d065a1134258844f0a822de469e865b083a0f6e2008d82865b128424f81ef963e124c24a80d387ae25f2050c4a1093e2d7c05084cd0092113422785408143155c2ad800300921294250849d16f2028422684b10cb62cec20e836f1b060c7c053c4011a790286250849f16bd02261c98d3c8007128424e849f0006164405080a701a607bc5b8832d070a0e241cb8d2d17ca022421083db0ab6155c32d84b108960cd41ba8af88897129424f8b4087b7108c5b8849d093e339477683b7066a11ec0e384b316010226696808d07b634cc2258eed0946127c5a984b3090602248dc444b894a128c24f84cd08960dd41a58b31090642ba225c4a109462d321edc41b08e6328426983f0865b000c2c884e3094a127c1ed871f0e4a1dbc3b4856c83df034c053800300920d347c4831f1ed60e141cd805103de164468f84f918dd07be5bf8727179d034e00180a10b22012468f81ef1a4e35241cd80d3177e13e463441ef8006164468f80a109c60124252849f060a141c196870d1ef21c2c390876307b614a41c2839703de034c18ecd331a5a2f9404691a283df138c0698d2d17ca11cc87685a70a8633742d681ef0eb5034e7c48bbf0e75029e00180a1014e034c69b83fd1a65034e05380030b22012468f80d31afa35ac1cd9033080a3102069c0030b22347c024840907fa30e46b2839b2065029e001859109c6129424f80a70bba034c5e183da81a7000c2c880a71a3e02841cb80d31a5a2f9487684d31861034e0018397070a1644271804901a62efc39c831e81a70e140248c12814f000c05080491a6e029c1cb8f8917f9029e5db8003014234dc2c880490e4e347c63d8d6b00a20c9a050c59109c60e4c5b98d1f080e1c7438f8f790e020cb47ef874b007e2dfc5d58bb708021d2c5d28bb10836128425183a30e51000e27180a1070a029c0698d43080e36542058401189a362418e841b1abe0cb47bc80030dfe35dc18a803f0e790c7607084a3093e0fcc239847f090a0ebc5798b571c46117c2d88b5481a7093c0694003894a128400140d3814e02841c2844b063a1414069444b8742028218ecbe51a5a362c38b871f173e129424f844a814f02841c284a5093e0e9c1d4839b181235dc6c587170e3e2c9a050c0a1014e0c743128ab522962ff42048bc88c4b0284053914b0a4a0284053831d15b601247bd904d0d560e2c00b8b85019618941bf8d6b081230ca312c4a3093e0cd44c984a1094625944c884a30906120449d89990c6a06840cd862f094616c44cb8f6d05b624b40798624970b2edc2048b848d5718d4250819b0946127c3558b19162e2b242418481145e2c745b6c2db20d11aae25284a1093e))) (q (q (ReplayFast.packedGroup 6 0x69c18ec261063a19dc2d88b4e863b128c2508ad121d628f416d831d0d621bd465b431d8942128c81089f50342066c81e41a7800a01341308003094a12840d0819b06f60cd42128acb034e069459f8f271eda42dc0f089ef054628dc07982db2325069e25084a504c201240018005009a0c741bd833511ae2b2c21283e1062212740d0819b034e18bc24786750c1a28dc25a848b130e06c40f18b0d0cb627bc04e8e2d01e6422420e86b30d6a1ac4397869f0dea1034066813506010dee25284a107d206b40d781e303c210c48c0865107862b2c59e89ef146e03cc223837a87d33c9c25a86410c8619d4218913503490c76267831d096a19041f8833b1c290f6e2b28d0e863b129425084a3035a06bc8088b2f066e162c1e1431b813a35320f7c1ef15f509862508a7e83df2b741eb897081a7101c69e404d893e128457c849f0942001402480d3093e12842528b390636128c5a588fb06220dc40268f5d06320d52026d19b1e8a19442e783bd06de1372002c0030942128c24f8435009a00145a58b5f15f2115422989fd03de2d82015cd830802101401540a7877a0efc3288089837a10ca002c00500060224130831d014e0ef41df864b036e11f218ec089000a0fa41de808906220134024849f063a12141ed83eb183a24243e783d711910f6e251849f07b62d4a1f4c26100060d441a68d3d177a13bc66643db8946127c4c9848507ae2c6218ec2610112013402484a3093e2a7418883eb08a6307448685b112210b16307847c84c30134130849f160a2c042428adf07ae25ca130c04d0946127c5798005063a01240268089093e0fa4186826110a60f6a130c00501120c741f48421061a02542d8804d0092066c24f864b1bc222cc5818a2b1576307422b85a913be098407982c4863b0124002804d0112127c18880a108360fac1de88b318390226252849f009a128c5988089168a16c418e4365940a40c204ac17120a90226252849f009a128c598800500060124244860f090a2c3c044847d06ca05ac04a8455214d025624f84a5147227c420e80f31a5a309c1c58101008e2f92044c4a5093e01340028485161e122451c84a31662022422a845113e210740798d2d184e0e2c7118be48113129424f8ae8809b025422c8f6d0112128c4ee8089012a116402684830896128c514444b8092025422c804d08fe0c7c2418f6d0112001425180f31512040c20e8c26809b025422c808900990256044843500061284251844b08b602545a789f50b622d442478a3d01e604241558ad0812b0224251848108fe02542114451800a000c02483531ef6012c28240958896116c04480050006012404a8481083a11447c4902b0a0b300c1c58d7088a3001400180491a7a34b41a88389077a445c6a1444b8112013424084510b62112a228c4a315e9112e2518af688472c6c2d88b1c8113113422780890916128423f8422834b1294250844a811311342288049063e022424781a50942120456e41a5800a10740d2447b8712350a20ec401072a0e1c2058bf11866388c6b241a5800a34b41c4838b1a8606945f243dd84a2465459643db877a0f0420d833f036e0e8c23e42518b622a420d2c2510486318c65d836b1f1a46da044c44d089e0f7425281a50942108c024831f000a12c40448aa707b50f7657185b115c90f6e25281a5000a10741ed804907ba022423d83bd0c2e0cfc26e41a5834a2bb223dc005093a02241de84210cb51076188830d115e0fa67ac83bc87bb12742e786130112196a1edc8bb0b6222da1d1c6130c2e1372044c003009212743258659222e45e40448d9a86f70aac084431d8c4a2d0a0d2c5b115dd042631c819b034a18bc08441ef95a618e40cd862f055617943c59156805734f4623804f1ed5001625084a3093e00ac00281ef1696122c5a885b1169e116457841ef894a128c24f847f06da2cc204ac4a50946127c598845909022cd42d88b36800b0254024800303de11cc1bd902b014e129425180051a662ec46a784ef0072016c19787131ef21b2c37f83151fbe0e546c48bf704a207ec63a4005800602540f78473014e01241bd902b0942128c2cb83db07461c4c38786950d0e0fa4200800500162e7c03a835f01960c721edc4011a4d0e8e25284a3065e016c2008b9e86f7029c1b28356814f0d341a880a683df00ac07fc4a109462c5c5a683d71321025601584a10946028404a8af08143128c24f8af2812b00ac25284a315ce00ac04a847300920c7c0f784790962120424180a109660dd41bd83b91e3a15f47b683a307260e5c6998be5080a309c02380fe874714146a1437b893a128c1e181c30cb6179c57b85b115e90dde4cc85b1132d07be00180a7814e360a050c4a31511025601584a3093e0254579847b08f211cc01580030092127425984b1063e02841db83b503de34440e3837716e107be24e85150a3a2de432d40a1893a0d0c4f1851516f10256015804d8942128c578402b80060124250849d093e0284015804d012a07bc1bd8381002e02441d183231a7a2dc41ee83c307b612cc57c43dd8942127424f86430c9645e42278af88747128424f844d01a7125458f849301a62d7a0f7c04d00061294251849f070a0e6c1d18d3d17ca07bc1a88d27173e032c02d83dd0e5a0cba0f7c02b0942127c57c84a10ad90256026802b0142) (ReplayFast.packedGroup 6 0xeaa008c37b076e318417b8011057232e41ff823f047a34ac6a08be30a8a0e4427690312246410c36482d921dd004600882f905da015c5b883b718c20dec15d8cf703d6344c11d824b049a32e45f18d410582448c8188fd70d821b2412c869304ce0a34105867b107e088c69d8b9d10ba163c575807084cf0edc630824b17c6448c02b82f9106a0fa2008c2f905da015c5b883b718c20dec15d8cf703d600441318267147e0af4689823b0496093465c8be31a8208ac27690310d821d6428482231a750af61bd82f904c6293c327864705a60ae416b8cb914b208fc31642bb850a07ec51f8a4f0d823d840a8894314aa076405c85830cde0af4135800b02ba035410781a90d76143437c87970576440215ec0b903b212f4302859b041e18f43ae879700ba1bcc36e86bb22020af412d437b85ee0be466d8c9121360dec69843e99e2e2e721dbcacf19b6015c10f8cf7050a0bdc17c83b714990f6e2cd8f80876f091411c83aba24e344a1bdc40518490dde27683ab20610dd60ea81d9125d0dce2a3856e86d71424142852d0ec63d840a8820f001609aa1b1c05122cd0d0e0658184867f41dc3a5432d807a1a1218ec4fb19110bf61cf8f7484c3139c8889073227107be3a08730834b14541a1416f82de0c720cdc11f0273077c0a4408988ce119419a80890785034e11e8fa081430cd40d2404982e202541fa8048809b05c4024c61b059900ae2e584531e8900164b983d71601000e0248003000a013401580a101a612d423f8481035a06bc0cd8139065a0f041df86510b16162488b830d066a10bc13083eb115613720cdc02b000a034c25a81b1035a0134240847f01420124252849d0336172c8c085f303de11d432d911705fa098429f8ad885fb0d3c18f426180920014026802b01a611fc13084b503c60d8a130c47305fa40cc13040d3894a00ac33b867501a6013423f819b89f20cfc1eb819a867f2d242d88b468337263c2d8898c81ff190c320918a81a701240018005009a0284321802b0cee11fc09c83bd066a0cfc18f854101a50286015804d094603fc050867716b211fc58d83d7132d0286015804d094a128c23f80a1130a2c2c1eb8b32814300ac00284b503c606bc026848108fe43ac001804901420cb417e83c10b1215f40cd8363883a11ec696419b8342066c2518ac9145e279416d8cb7210240f2196d033063e0cb41b5834f077d0286015804d090211fc251899901422c7209cc32d05f903fe2ed802b009a128c23f84810846176c2d8837701430f5c5ad402b8056028407f83350946127c54e40ff800a03fc1aa802a81ff04e40248005009a0284196830b0056000c1b1836b069e0ef41df865101fe06f406180c51e8a0284185802b009a0124251849f11d630745a983ef005e0f5c18c8b1886d7363c2048c4686c7013c7bd80e1009e121c083432f866a424432883bc81ff128c24f87cf13260cd41f580fe8273012400280a10056000c251849f1f1204e41b183fd1b060cbc5d84363814200ac00280030946127c6c78bb7065f0d3c06581a513250cb61b68f7b009e11cc130c261081210146be426198820ff461c413997ee0ff45fe40a180560dcc29b826100560dcc1a784a5093e01240018005009a128c59888d911b604e425083a3065a0fac26e8543014235545db8d6b00b60cbc386871906c60dac1c48cc70aaa3652050c049009a0014015826106e60dd40508b8486eb1024252804909460134015826102720dcc1a78f8901422f246168c330716362c02d872b065d028624f84a5206612140508b4486e712940248003000a098409c8d8f177a35c42048c471f12453c6018d9b019600cc7c1432d88fa06d4216834f1b1e0ff46c1431d82d600ba09cc04d000a000c09c8d8f07fa11cc6c14139809a11cc024804d005609841a78f47094a127c46d88d909462cc4002842d0856047c2e5813913e226245a183732066111c5c280cb17f90bf617e840707fa11cc69942fd9a6e10042398d7c84c3129424f802b000a0d7402680a1168a12141968b0e8143129424f80a081a7034c6c740a18b6214fc5a1402b894a127c574804d000a000c024863b033618bc24f802b062202841f588b3183a03fc19f83a309ba0dd4525897316020f5c56f84fd090a2b1475b85932202158c37985610db241aa07fcc1d077a0f0c1ba81bd23361372015c0a1009a00140d2802b0ca2192c1da90c3085d00ae00281a5067e0c340268049093e00ac45983a28057000c024802b000a069407f8429093a06fc32d804d037a0f041b6811f067e0c347c28049093e09844ef8ab715be15045808fd50bda457c5828c89054a0f6a130c49f116503fe00281a5067e0c340268049093e10bc32485cf01fe0f041ba88b309b903fe0db83b708f9013600284a50942128c24f804d01fe2d2c59c8635034b10b421581bd0ca20f0a07fc0050942128c07f81a5063a2d420d2c0ff009a0014001804906f607bc0d28335067e150401541ef9e4e172c7e941a7a0ca0bf2084d18309b903fe002804d000612842478675096a122c0d681e301fe3e141bd842f0b96042419a81ee821312942508acb146e27bc55c8b3d01e60a942238108809b1284251804d04c2069c1f48b51091e19d41f98a3d2042006401280e1091626444fa80b5162e03cc04e8bc887d3001402684a30942)) (q (ReplayFast.packedGroup 6 0xd861868435062210b40de830f1f4e19441e281b50c9211f42c7856d005a007422384451206238c487848f0916040441288d10fb203cc04e83611bd51c3e0e7815b02fd163e18683110b1d1c2e3208d788ddf173414d46e3850a0edc3718f6500bd1b9e0b282c88da707a401e808120d91ad60f484ed0a8a42cc0ff46b3864e3c022a5c54b19191aae014801d01691a7e01b868789da4162342c38722a918e65cb8ca28c6b377c421462f99e201da02fc50f00bd18ae18583111cf918962fa86218c9218b230bc881216223e2162c30f06220b12302c1d10cc610dc8069087095d17b629f914c8bd721d485888ec8bcf179c487866d122d179e3338669121516a61e783d911bd166e40490b1102d164e1ea83cb11b5163e08f842c8adb172c7d3455b861a0c442abc11f08aa10b22a7c1df2159152e16d90e48a9318a4313865a8a830e841e0451d85c640b2285c2d7219114161cc838f1ae913f62a785510cb513e62bc857509b9135672d89c8899f18fc2d444c98ce617ea075c0eb1f0912f633b90ea897311145a942ed81860bb224ecaab07aa255223dcaad0812101c737447587fa3bfa228c40b080e3a5a1f2c395007e0c521d2c39307123c921bcc08101450dae0f184b4864f0e4c785430389ca142466a4231857212e411842ed86f20f02170c3a119110a561908295063d0b7e2cc836a84db175c72e426993aa328a133c55b08f20e02129c59f07ed090623983f6845f117c0a6422d83c60474156814e840717348c6417788721792038c2d5207100360068d1b040608b46c9817718f201c401e822f198a01fc12086c90d360e5c052424182ee31e411690311b2508be006823b1a3508b6006824d1a35080e1258bfa82ef0034101407182ea01c45fd82f7001a346c175862b1b2613a430f8397048a08ec63c8cc50a8e410a038c00d0496346a006c071187e0bdc17c822d18f20104278800d03fe1b0436581771b26188c2028a6710ca29645238d7b192a33a40688599057209020bbc00d045e05da006c2d3001a004432786470c5a13ec7c4864f05a6191c3168071187e003400882f7036206e45fd819302f228342028d7b192a33a486882b9198908b6169864f0c8e45d4123817780e230fc16982f7036206e48738bfa80e30b4c00680110c9e191c0d8804f00e231e427f914f02ee0c9c6c9862d17f635a425a862309d23da455983cd155d01c60068011045a35ec07084f105ee0be484d8ce90b320b4c3278647229e0a4c6c9862d17f6188c533803d03f601c44328a59148e098c36086cb0483306c662422d85ee0be484d8ce905a6003400881bf0c9e191c32a83e1085e453c6c9862d0c46299c53c8aa105aa0f8c1168a2115520ffc6f0422f801a2ad4008422d9a36331415c81f9001a004418580570c9e0bdc323914f1b2609547c48f8b09da151c26184cb09ee44546c685990c46142444c86e682ef0ea4819400d801a364c1248c79045e33a402284f3001a364c5bb805705da166412082531a3607ec36086c71eee05443bb86ef04ce187c2da83030b320ae41348a57045a09b417082df05160a342a4854b04ae035c0bb83e484cf00346c98267060708fc6624267808a07ec36486c70dde1a6c36081511eee08bc6748599001a364c5bb805705da01fc15c826914ae08b47f4826d05160a342a4854b04ae35a406b82670742114489f4253801a09346c9424198f200346c98bfb0482094c68d4241801a364c1218cc5045e33a402281fb05721b047bb8fe91ad211441d2422f992a10046bd407180e232a2101c2451a35003617b847518f2080c68d800d198a0ffc1208d6905762fea006c47518f201142058c3f080235ec0708c9519d21664275830300ae07ac5bb82ed0a8e07fc36086c90d8a3ddc0a887590d363eac285822f1722342406b82c11f9a2fec1cc8cad001a15ba117c057041a08bc23d420388ea31e402284011af63254674859909d6158c181805703d6193c17b864705a6188c101862d0d821b140a88fab183e35a45ca8cc50a8e0ae41348759041a292223ac4011af6102c61f80e108ea11ee1498bfa88eb102c61f84011af6038464e8d1b0c46325467484eb073211d46b48b95198a0dcc3698ca888eb102c61f84011af6038464e8d1b0732158c64a8ce90b320c0c2a28c4888a310042398d7a889712ac83c442b898e15f2214c1b1037e0522134c599057209a2212c5cd0bf5108e237846d0c0e0d9a20ec47507e10aee27682ba87df374c8b543e98fda1fac01743db92ae0aac4df40d5870a0c2c06a8440876f03648cf43ab8aa60e021bdc5350a761372095c12b038d0b760fa81f104a903a60748ffb20fd027e01e81ff17a6027a15ec3970726388215dc03d06c909ae7148e3707163cf2107c20f163610ec4f5420f8872111c4f240d589aa13242be405d80a213fc191400d807a07ec3608f77045e095c2a384ed0d8a3eac0a88f610d9607ac0c28fb1039a198406a820f001a01741ed86be81ab12f4286826b0ebe03540d4426785c2027c16e862103b23e02008c3b718c2015c0f58b7105ee0bb417c837b002229045268a5b10720a14146828b041633dc111911b173a251453281fd006e076405c91570b06428433786c10df21bcc0d4875d0a964682038cf770d8240c2008c37b076e31840388be3007a0042038c23d0496) (ReplayFast.packedGroup 6 0xc3418783111e52103423280ed076602dc2f282a3028e06bc1df85a90f8902de185830d2171029e06a88468053008c01484610c6900a6011830d061e0c44053896e80470c34188802310ce19d4014844d0e2d00a643380d5091622b2011c86701aa122c24783c7016e230401185931159008e06a8811005a008c014801d07d20404079859a816f219c245831b01aa123c408815b078e230c240858f00f600b40118029003a0c3418783bf10561f0405b82f5039a22b42c983e9021e1cda1e3c0d51ea20c6e06a80bb061e0c444438095118d0bc6065914881ab217c17880d501760c2c1878441047e09341e483d7061a0c3c18d8ff1036e0efc3e2431b87ae1ee2178c0bb01aa0e14014801d016a08f4247907d11220f643dc40d580f616c41c280bb061a0c3c188889b012a126406a81910792239c1de864b047a42aa05dc07b0b6202ea162c11703de1e0a05dc0bb058a01ec1868311104e0c6c85888f905e2235424689130f26121c48342f1858a0c34188831b216223e425180bb104e15b403d847505e20c3c1e389070f061bc448d8667094a1d7c38988e6878f0b1405d8827090611241e38912894b0bc433385e686370b1405d88270636120c489848711aa11241e3c3c711cd112616280bb104e0c3c1888de10c960c341de431b858a220405d882700f611244898907094a20c418d84a10ada11d417882f30ebe1cd408b88f90c6a113445e4449858a241c25080bb104e15b403d847505e219a43c988f90b0211243a645818f0e075c401855b117915b618783110bfe18246f089068177210403d82c50b0e02ec48981d105e619a4257874d0eae1bec2b685ff061e0c44304890708fa1d3c35882d51daa1bf48118803054603b40d5456d8cd2127c23a82f108931d74418831b8b06246a05dc07b058a0c6c2c3844901761296333891a8893182423f8906817701ec17882c50636161c23a830d061e0c4405d88e708fe20c448d80a70b1e241c2c1844911f102ee162858712360b142c387dd094a01ec162858708ea0bc42c08159039a02ec7c0856d100622f42c9c45b1bbd161e2d8807a86370b1403d831b0b62235218dc31b058a035218dc1750d550b1618d8489090a1204162881f10220f543d844718cfe01da162c31b090a120417982c50bda232a162c31b058a06dc240830d061e0efc2c987d1078e1f12224c6ed0f050f1633582ab22dd0c6e224848b078a233c1e28449091e208c1e2858700f6210416a866b02be210418d87d4878b01ec33384490916123c2c3860909420bc4186830f062217ac40883c50c2e1d7c23886f1102a1e0c05388168c2f0c34187857f0b020ef440a45eb9082161c0e782d50bd61be481b45eb8c121adc3789023080a423a2f3c58108e1161e224807b1202199c247881b0916231c0ac88410f9a0b5418d444980f60c3418783110bce112448589010f2623c42f5882f0b0e029c46f45eb861a0c443c988f1216221e42dd8609093e0bc43ae874d0f0e076c3ea4449889223f41ec87cc8893179c178807b0942182430b85eb08921d7c378871d11b60f443e8411787c6045a38ec30d061e0c44053878311d9185e1ec807b061a0c3c18887930f920f3405387c48bdb3a3c420407b80f6243c48b83d90fb1166e186830f06223a241d98e8480f717b41c2873908fe240c245891d0c020c2c18787d9039a01ec1d7856316da210203dc3850e7211fc481815b091624742cd809b00f621022f6c91711a20f5c3ec4475861a0c442dc84748bd70c3418885b90b7617aa2cdc6610cbe245a2c7c4a3094223a22b6c30d0622043c086861688eb16ec30b43c5861a0c442dc85bb0b350bce393873d086e17b41e2838505e600a4185801d062202d40c68e7a878b11d439383c50e7911d6393873d05e6026c23a88d10e7211fc2458903108224740ad81cf201a0b6c3ca44758e4e10e439e4361880e11d2179c2f3086a0d8421b856d0b1e11143a0456d888623d21b0c2f3086a15b41b0843711611c4e2bf83bc85e70bcc2f643c59eda0f122f6c4350bda23b42b6858f0e4a243a117c2b3045d17b621c890f06c222d2224c58310590bce21a8ddf05e510b60f1873085e70bcc1e284391eda22e206ac30f01a90f161e2843b0fd10f1621c872d06c310d42f642f3886a1cf42b6858f0e3a0bcc1b087210e710d861b0844708861fe21b0c90f088a2002179c30d086a3e9c328830f062210b40de83c5036a192423e87130b1e15b40ba83610e3e1d6c2f382f3121e238c1e6891685e7072c186830f078a0bcc22488fd11b6242c48984a102b616043008d01018220b23adc7f90fe20f343fe4361886a163c0168023005200743ad848b06c20fa23adc4350b1e15b43ad471d8e7a0e1438e8435061a0c4421681b5061e3e9c324847d0b1e15b43b7471d886a1c7439e4361886a0c34188842d036a0c3c7d3864908fa0d8424c476f89261d6e1b087f90e83110c400473d886a377c458473b8cee408239cc825091a2342398c67509691cb621d88008e571f241ec88f08e5343cc88047278e4e10d42b6830d062210b47d3858f100206b43208445096a243a393c4430e3e10d42c78725888e1fe2390c4350b1e111c0168023005200743ef848d07d11c7e21a871d9f4e190418683110e2f35e42164713886a0c34188858f0ada42c43f1844710f9))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc12b80bd017e02e40cc819504de0f4c42d426f905202e43df419583e607c474d81f71d92020c30f81e703ea0e142bd82551da6026c2a384ed02f61e8c2b780d100823eac341415d810605742bd8195113a0f543dd41958ada07dc0f9826d201e065421e82ad13d106562b681f703e609b480783d3087a0ab4504415d83e207d412a809b02ba065424f81f703e609b441482f503a2060434486b102161bd414c9035055a228408787e682bb1abc3798bf9206a20320a9c15302ba228c40e88290f9e24247f18fa900e105760a9815d04c31eec1ec88a482bb05740cac7af07b220820aec08310520b540ac90350de61b6437582c70c66182412d80b90fa61f2c1e984850f7d054e0fb81f50106406c44787b707b2224a041c1f703ea065415182230106229c48c87db0cde0764180800307a20f6445d88e51222461c0ae889705960b2426b85ff02a6164c43f415d8106065411189190fb6229c41485830cde07641e888e507b2244445d918711ee0f5c469847f120a000c05c82f502be182484a8289055a21fa041c83d010607643d9408383ee07d404185ff0c02180c165888d11261edc1eb83d9110a11fc4474083907a19940ca82a30602088c04182ad056620cc130815d0f65098606b882882bb216c379866510520bd4001875d0b1e16ec2e2826111e5020e41e8665032a0a8c18086f3044620a4041815d04de216c2c18289905202e415183010df20bd4144800307a20abc0d487e110d621bc085810f005621c2144c82901721bcc37c82f503ee07cc00183d107b21d740d485b702160a8443d886b10de21cc2dc918710e109be41481f703e61f4c3da858304da135c2b687c70f6e3f0c3eb415d907a19940ca82a30602020c37c815d0f660c04379882905ea000c2c7875c8343000c0d4415d90520bd431d85830fa61fec05c810d0351020e414808301af160c42d408383ee07d40a982c90342067c37986d9107a19940ca822310520bd412e825b0eba1434041815d0b8a16e42de830f01ae09bc15f8dcb213e420c144426f90d215b444a40d783ee07c46de8ea5213e1b3c15f80d704dd0a2601b81fa82bb1bcc36c819f1052096c0fb81f502a60b243e3888b051223ba041c6f30db2067c414825b010609740fb81f502a60b240f8828b0f461edc16b815d057e3a942be8dca851707dc0f9826d0de61b640cf882904ba0bd433281a10eba14340fa8153059207c41308877112616ec14682d71d4a372c779803720e9098637986d9033e20a412d81f703ea054c16483d107b209841448883230e2222144c2d7057e372c77980cb0b2238141278ef484c307dc0f9826d03ea054c16481f1116623644478873066a0b5c15f85bb1de23a946e582611de5065641e8863032a20a40fb81f303ea199418787b31092216c0ec91010946160c37c86f30db20a2c0a9828905920a6c26c8836851720a43d980b905ea07dc0f9828b09a206a20cac86303ee07cc136883d0b360b740ca8665061e0bfc37982898db207dc0fa8153059220a417a87b31066216c41b8fe30b06180c15f875d0ef20a24775459b83ee07cc431830f19b2325c67a828510650b76431883d03ee07cc136830f05ba073c65b86f90de61b64145c82905ea07dc3d9883310b602e42c181a904ba0a2c1438eea85bb20f4187866503ee07cc13688290f6620cc42d88052202160c16e86f30b1e433441b45938de620a417a85830cde1d742c785c50f8d163e37986d90df20bd405c81d90ef20a4614881a88b0f19948808cb70f5d16061eb889c8afb00dc78b430f861e0b7416d88048adb07dc0f982af0ddd156e38c91028a7316743728cce89af07dc0f981f505960b243248e1289a3042c14c443d83ee07cc13684db0996135c26890170dde10f226cc5b721991296160828b051a3e0223ac4430f410c6e18d87ce88930f641e888d8881f207416a888e87d31eec3db82d50f5d0c6e1e687c2862307648ab430f907a218c16b8836861b0b5c880430b87920f5c3e142c58b8a0b12179c60320d10b760fb81f505c61b9a168c57b01660b7205bc171016d065e0798a1282ef13bc01c8059050a017c36887110d261c14195807507960c5208bc6510c8617ca06ac2d914f102ee0e881cf039a259a05bc1f703ea186c16840a788fa183c24d407b989e0bea016c4f50af9007600e88428053075429c87f48047171408b401d861a0c2c00e853f06ad007603d8807014e219c1738029025a008c26c802d003a0c34188810504fa45cc31540a7817620ea03dc07b00522104155807b01aa19a4014812d00460bcc185830d062240543a887851f46042c31a846708ca10cc2db90b90bc900a643380a7092201ec01480d505e619a43c3901503b61ec2014c029016e219c053848507c6213a014c197004600a41878176832f00a42ad884a816f00a401180b702ee065c187c7ad07b21ff20cbc023005202dc0bb855b0e5505de3fc855b11d902de05b80d58046215a05bc867014e1214427875105e61ccc03d85b9082e06743a6873f08da0c6c20585b30cd204540cb810b081e1d3c3588785005218d406a80b702ed0356011846505460354016801d020e0c3a1e3c0390c5d0c3e186830f0622166c6d981470f2206bc06583bf02fa205218dc07b0cd20bcc39985b9082e042c209840f0f0a1cbc01480230616) (q (ReplayFast.packedGroup 6 0x6a616b8770816f1ecc05b88290172009c169886305d20b9441e8805106e076442d85830cde40e41eb86f90de61bec42286d90ef206a4242884c835318240d440b78f660bf416e8385105202e41d8802705a6216c41e85830cc2076481b86f90de61bec37886d91fc61de405b82e3106e180c0d4884d08fe0f6442941a990520bd40fb81f30942057c3ae81a9052216dc08582a1106502de30f802705d6201415b80b70dae411c42642fd908a0f5c42d429185221e5a17dc5cb0bed0bb688880370d821b243618f610d263dbc89d828305d90b7642d82dd06160bec3df87bd05fa122c3ed42fd804e0b4c3dd85b10fae11647b684bd0f561ebc2c3847f01e61be43e586b70e1d0bee1e888bf09162394330889f0916239401382d322021be435b82fd05f61fba17ecf6d0b62238217dc02705a61234409847f01e61c3c46b42ed8a5a438c03b42dd88920c6a168c11902910b1e53e843715010b0e0338c8a8357077c0d581928583031401742bf82b63f945b28754851f13dc025839f069e0c8a146d12106610a2e307862c8513194432185f4850f14c425b852e84eb14648bd401d803a13e2074c01d01d109be00e837a84cb007488a4109803a0422131c01d074505be00e816e84c3007483f4259803a14ca12bc01d232108b600e9056845700748874229803a24da106c01d1839082e00e906283e300743064121803a048208cc01d0231079e00e8f5c805f007401741dd803a13720ccc3a11f8d01c603883ae8183074406041958cca0c320c0c6650a1502f626d80bc82f7168c20e416b88b608b20aec1dd06e9023604682fc82a70e7418e407982d601e2089c4fb232d04463388ad481af162417640cd85b21ae2060c66314ed02fe0e5903c817b174413a40bb8b163ef2041c0c521bd01c62438382804f02f401387d30f7e01c41e987ce804f009c04180bb017a233424783d5121102f601382d1010502ee01381f5010607c403883d907ae2324059857b04a901c6013848f0105009e03887af0106009c41083d70916203a038c7b3017601c40418027017e030405e81f71052073405c808303ea406c17a85830cde40dc37980030db23f8c3bc80d70d12056406640d79052160c0fb81f305060bd40858299054216dc3ae80d703ee07c41608ea504463bcc6e5913b2106444206bc1f703ea020c80d80cd89022232060c1f703e602fc1368829017601c40e680b90106009c33a81f520360bd4250815b0182160c33790370df21bcc0d4810b054216dc3ae86091116043c3f290211105030641480b903ee07cc060910105f619ac15186ef122903060fb81f304da23bc250882905ea1be40d4810b021e0a6415687fa817f02ec0388027017e216c41481cd0b0619bc81b86f90de61adc36c86eb1fc61de40ad84a1039a20a405c81f703ea020c80d82f509164314442886d094a1d9205fc0bb00e2073401381f703ea020c80d80bf206e1be435b848b090223144468159218902fe04180bd890223fa05dc083004e229405d848b21d102ee04181f103ea09542bd858080e307dc0fa8083203620dc16a883c804f009c05d88a2804f02ec452802703ee07d4041901b00e102ee01381f703ea020c80d840f017601c441040bb83ee07d4041901b004e0b54207889300e30f641f44027817a01c4013887707b21ed2013c071004e07dc0fa80832036224c0fb81f50106406c1ec87b6804f20a406b81f703e60444764815305820afc414822b00e2033424f82f5017e009c12e80bb0dbe1b740d4828f0c79009e0388083105202e4013857b02ba2272013c1f31052054c06081f11d36020c30f802703ea095476984ed022615bc3b687751efa1b2c8818c231da20bf4767411383e207d40ca8254817f07dc0f981111d92098c132815305820afc4148229045601c424f82f503e207d4338903502261be437980b9017e1adc3ae85c302f609547698181032b0e14874418183e607c474d84ed00e203340a980830c3e079c34787a5032a1e9a0bdc1f303e23a6c04181e70af6093c6fc803d02ba1e9c8a3415d87a61f4a089d0351f520972088c153105208a41158071019a127c041861f05ea07dc0f881e704b2095c10681131d4a098433890350de604440ae815905860e142bd87a50eba3bd42df84ed0d1d044681a86f903ee07c475288290416033424f808305ea079c0d4810d02220a1c775817b0af6093c7028223007a3bcc6e584e7222217f436083d50f4e19ea0bdc1f703e23a9477a84ed03ea09548748dcb070a17f41ec869e822720a412b8259093e0bd415f80bb094903360ee81d1101902ee338866d114901c605e887302a620a40fb81f50106406c4478229103a06040ac87a910520bd40f388a30f9e02ec484807101721be400186b70d4206a40bd80cd021a044c088803508e1060604181f103ea026c12a857b119202743e740bd817a1f3c05e88a3103a060446483d7121106060fb81f3039e07d4041901b111e05640f8857b04aa026c3e781810df2440417d866b05461bbc48641818d6e060205ec1f703ea020c80d80bd02ba0664405815f090a20620ccc1f703ea020c80d815902b61214446415d83ee07d4041901b02ba22140ac880e82bb0f540ae81590f5d05760fb81f50106406c3db40bd9052057405c87bb1052057405c87af1052054c0ae90350df2) (ReplayFast.packedGroup 6 0xec005800f0546129c25580f508c2400c5c0835305fa402201dc03b0016003c15186450ca617d41a98ba100fa442c2058b8680fb002c252403b894e12ac231800b001e0a8c804910b00760c94252403b801e0a8c32286530be9002e005800f0546129c254807d0926125401d8c9f1992147a01dc03b001e01cc00582a30c8a194c200840b019e04b480184a30be9033e61186c90d2613cc01b8517223e25ec88580ef185d00ee25484a700fa124c30f800b001e01cc01b84ab05ba13c40ff86c90d8e1a4c3bb85b50bb6177c232803b025a069488f8d2880fb01cc1c2915500fa13c40a380cb019e0eb45f341478f1e32c402d86e0819f003c039838522aa01f401b84f103fe1b147d586c90d361a4c0058d45019e136c26c8d2f007615140d28fd91a52345c88f88dd032204b40818c28819f35145f3850b075d01f6005800f01ea0e9c1cd834500fa03d415184a7095604b4097846306a60c3a03ec073006e13c40ff86c90d2642f428b911f1ae61dcc15d8d4a801701cc005838500fa455469c80f5074e0e6c067400b8ca6003c15186450bee07040d9814f00e6129c25584a913ee124c24a817509e2051c1a38c43217a002c3524147a21633246bf84011a71033e6cb8d6d05762ffa03ec00f026a0a8c0e081b3029e127a039c00f05460f9c0e081b3171a01cc0a78c7d026a127a039c3e7171a003c15181c1036612b403980ed025e051c18d834501ea26c46358bd1125631c2039c3e718220c74039803b064a0f6a039c3e7171a003c281852501da0da45e880f506fa31941c285df04d1003e1f384ad038a01f4067800f171a2f440398c6508920d144d8803b06d231ac63880ed13f61ba2039c0cf07ce003c5e8807d038a01cc2f8840b06d101ce1f3800f00fa071469f840b1821003e0078073072a4552078c0cb072a1e42039c0cf2262003e26b803700fa0714007807300760fec281814309ba400a039c5f1089234fc614400f819e01f407681c509ae003c4fd8be7095a12a40cc8d2f01020c1c01b81e90e36032c0dd803b034a17c4694900300b604b4178807301e219fa0ddc4e707d1003e0dd800f17ce302c224834500762fb407cd11120e6330a007c00f1a8a11241a2803b08223582007c385006e129c25590310d921a9c34d84f902ea029400780f9025a11942ed85f109a113e681886c31ede13e4224803b0a06267227cc385094e12a449884f88a1727b47ed8cbc89f340c43628fab09da0dcc8228cbd0a8a27b469741bb81da129c0d981bb0952124c24a82e90325135e0678b8109ae03b427c8ba113622eb44fd82bb178913e620584d7819e2e0403e81c5170e0da40a184d689bb176c83a437d894e12a45d3431b88163192067c4db01ea0f9c18d8bad1a5e31c4279837d0076140c067911122aa1e3c36183d72225136e25484ad13e50c6e07a837d0076140c1f384db171a319401c831b070e139418a86ff0e023df47b78cbf07ce440c11e8c5689b71a1426cc4e70a06129c2568ba107d244443618f6f133a14ac6a283d907a20f5c1d68b0e89af17c480143e987ce2e8463280cf0f1d0df611181c4863713941c380cf19f901f6163831b07d234e45dc83e718fa00dc25484ad09ae13645ff80cb09b635b44d9839b06fa365c03e80a317a640c226dc0cb09ae12b415d8d97074e25e41d984f11962301226cc31b07d203d469c44d789ae03d45ff44d7895212b41cb838b1b2e06646b643e997720f9c63e831309e60d541948c051962455406583e917fd12863618f6f226d0fa625484ad070a0e1c592431b894e12b44b742c7858e0c6c4ab84a709560ede221843915390c7663b910b18210c6e29f86450ca617ca163c4a709560b1a0e2c1b3038212840768147038a2f2c1db41c58366070425080ed028e2e641f38c5d038a06ec18d831d1a0e0fa41a9834501ea00ec67f8bdf0823032c8b8431b838a07040d981bb081633ec20885ab0d86444401d83531a0e191425384ab0ca60c6a208c0370822447c45444a1838a07040d981bb1842128468384d909ae33ea26ccc21064a03d41b48bde89af442c2008d0489a300ec28190748943070432284a7095606cc3298435029e0c6a1dbc1c50382191425384ab036606ec32985f7076d0d1e09a834687cf0f9c25044a38c8a129c2558653094617da250c21f0382129c25581b3028e134425084a3200512860d981c1043e051c3268645094e12ac0dd8653095217dc4ab89f7068e16c44e289c7138612844e687931afe26e48a282e50599134610f86450ca600ec2fa851f1aae255a1f3c22107cd12de29b81dc894b2ecc2008ba0894714fc23144a1895612a44e283e31385127e25384ab138e10dc4e142f1895a12a40cc8d2f01020e141784471831e424a224c4a7095617c41a98460868b12ac2568bd5069a130c1a2443d8a7e27da20ec39922a9104601b8746881f188c3cc43e9881633ea1edc40118c90ede4e58d0687470a141db43838a2a0d2a1a3c1c5038206cc0dd834686f70ae429c437588221a2a19fc0cb067d069625584ad06a206921a3cd07177204bc621431d826204cc5cc431b8bee27da187c645094e12ac32983690bea27dc8018bfe861b2c3c1e88b2286170f6c53542fd81da0da2067c05900b6033a16ec5970b3234d48a28cde856f110c80a429186420c7c00a84c3068d))) (q (q (ReplayFast.packedGroup 6 0x40bc06746af81960df2355c26d0d0642c2353c5bf1912098a301d041005d001630191610d7a0012352c0cb171110062008bf48d43100475e468f8802389a345c94907ae29ea344c439088e270a343c22306b9169684d8f5b05431694855412182420a82306c49d0721169e0e08ffe8b47183453942cb9f42169c16582c90b463672342c9cf13a2276416289d688971924328844a8d071a0c2d344f99eb613e40a446839f421e7a19dc575067625ac0d9801c8cff17746fb44b9885612e424c467b9ece017a32dccad014a020475045c38c92194432a844a89733e8413f443f893a170a03ec4b9087e01f41ec89c6893b32bc24e462f92be0b5449e44d18cb606aa23ecf2b1d22100473f426384c611f2205c4d10816387a26dc1b70386136a0a3c95714e60a9c5294021828e18bc010408f811e05020f8c1f10c59198e00580cf011e00ba330c4c9209d049e0938bc08cb702b405481192001024e0478092815f255c52882a714d100860a38020815702bc0558118824f0d045c9404d809a124a062c1270189194e5cd862317810d062a38686818b03141a0464da1f2251a048c091070114ce0de85328c8b42ac7d090a48c7b255c53982ab138d18ee2b58fb886c30d84783463583820fc2317c23503b918ae00a8348876f0edc4ab461f92ae110c22389c68c3b3c048aa8ea88c373bdc8aa8ea68c3312041c046179f22440a2c2c5850b3511e6264829e82e711e430e4021a0de077200fc01f004205cc00543df802a0f7a021c039008636aa30ac04f22f9038e071827e8c2708341de460d94c60b5c557460395be1af456142bf94fe2a145348a7d14220f8c15f45fd87ae450a2fbce431c7917d62738509134117c61fe84091d2117b61fe84091ca117ae21d8b588bcf3afc2028e448bc33de4195451b8a3645547868f0f1d9e1434770451b9d5a3a747558e9b0a363aba298c5311c3117566f2838b1ce5174e5358a1305b62a422e8c40707fa3c422cec15b08d9062e0da859c8037009c0c5801a89fb194427e457d84fe3fbc0e240e381c615f2212c6770849173632a86470be910fe4a98921087e253a120cca109a60902186c30d1f6626041e78b108b8b17141eb83c9129917164aa83cb152d0f366b38d25129a0f344a9407d887601f22e1ca8d12960f6454545bf898644622decbdd073234322ddc577094d136617c84d884cf099c077430f899a1314269830e83532b1c5838b0103522af225cc4b913f2280a25cc43b09710c36186897e8b6f025c02683fe8b5306c40c945a1841a0f0a116c4c9045910ae269842a8b3f03442c7459d835a064a2c4c1af1fc107560ea858889f306fc27c425984b246122cdc1d10f410ade33482b680f3184c03c447388e60e6c2628381004a131c1fb40f5841203d22c9c1cd0e51163e18386d28b1310e48c443c5888e0f12167ce0d07163c1215ec2bd1e5e0e5471b416982d20b3a2c3caaf14e60b6c50d429d804e082c25441f3853a07cc14c45819ffe11f2116c76104590fee53989c7054a294a167c02707f60b3a2bec0e7019d0cce199907b1f6915be78087091cd1069e53989c7155e298c0ea82d70cca069a1fdc23507f60b3206ac0d514b5079e0f3842e8adb284453482db1509112e22580ee81830b640604561839e0c022a7cdbd22aa374207ac05701e9136e13a84da8a930c1c35a453989c60f9a299c1b501320482298c38b1e3514be1ab8275203d14b6033811f0695147e1c48e2a8a370e1c286c54d010a0ecc89689948a170e1464c439195161af4535438d871a0e447aa429d89920a7226ec6cd09b909be30a861904dd03ae0758f9889fb192427e450384ae17ca27ec561099113e6071831c89bb186c6a844db80160d2226cc4c901dd066e22a819a8897112c2e981dc8553271c1548a5289af251c49082a5128503960728ff889a3379c2008dec899317542e881dc89773ecc1ea898a895b114479744ab8bd217bc0774449826a1122252c4a50bbe178479144a983be064a253c2570be9050609e8141019d129677d85dd1df10b7e2ef84e305bd128e2e685f4893f177c70c4449825e39d220acdcd22a63be214bc20900ae06cc14b82f103b9104e339862c8823192431f85f487f709dc0ee43e9878225ba1f3c0590a1232ca1edc261019d0eb63a8874d0e661cfc20984150c620674237438f886e1e1c846915086fb2484079893286f3256c4bb82a712c50da6153895686cf02640174347807a0de21a2c6550c8e17da19fc54506ed0c760d9827c863705a4017416789ea0b82074c16701d10ac615885cd08be14fc264430fa01615541d7406580ca018406742fd80720e5419f42c3804a0412049c093019d04ce2e584530bf504c61618133026a04c471c41339b7604cc6d442c3a2ca370a005c00b058509d6005827485e3002c27e42538016094a16ec00b0a9d0b1e00585488257002c095413f801604fa0e3c00b22b507160058c528383002c2cf41bb80163d2a0d9c00b0b41069600587fe8333002c85640e5801603920a3c00b156103d6005851a81b7002c06d40ef8016196a067c00b038d027e25d836680fb111454e407382f2027a01dc18d0205003e4ca83b313ce1c32005c00b001e0b1c5dc400f801601cc0078ba100762e0426d8685175900ee005800f174201cc8aa8385071e12945008bac801f) (ReplayFast.packedGroup 6 0x93c11f80e30aee15cc08180b7044a0b0c10981dd018e172207ac24901ea116c22689b701c608fc12782c088f70d5c87e82248583040c4ab82c30d6a0fbc165904b0b1a140a07ac45b136e038c22685770ae619d47bd834d06a6005400b8225042a401c07a860f070211ea09fcdef080a38ba071c005074e04fc160800509f60c7c071826d88b212f20c9c9cd08762a82071c13f05820784126824f000a0a8c8a581a9031614740c9848f037210ac2a082b501c6086413686cc858300141d382c088ef257449a896105aa24fa160c2c1209a0012160c005074e04fc11f824d049e001427d82a305820d3422c844d133e116c849847702a6445c23dc3bd089511de05b847b08ee0b0e4ab86b509760b0c26cc09d1bca0f5c26a4477816e172480d8273041a112e4ab85c5058711dc54442c1858604fc16081e30856001427d80b720663dec00c8feb21823fe4163c6a709310b06161800509f6445c0a9813f058e0b0418642c7858608fc12682a3056a0864163420f92ae083c2ee8530858f136436642c3827e10b400284fb027e15cc05b82c704460b0a163c00509f63dec00b8573027e08fc126824f05460ad410c822306b6186426c84fb016e132417c8f7b003240cc24083f3058e1fcc7df85c70896083a2e3c5c70b93412c4ab85030d6a16361eb8477937e0754535444b8b1a11dc1eb844a8b8f39d42028f1e89b706bc26d413f800a0e9c00284fb0b8e40cc88b8153049a093c2e4813e8ba30cdc2c583bc8b9306a424d45c78af610fa160c45905820f022c6c4090ba9152e1c5850c8a83078c22d81488a27394c2028ed8861b1714186450394c230d453744dd94b629c452782c514dd12ee50b89a903aa283a1eac4f10a2d0f4e27884ef09c63ae2088c11107a60f544d344ab8d12255a24ac2f704f1079e2898f1903cd11f60d784b488f715cc2bb82f909920b1a23bc477124e111c4b444778c5e111c48f82d51249112e22584470bd5112e22589b488c70044203800c8183254c4ac893301822512090c273024105c627a8167092e05c426e826284af095c08c80828897274c4ed40cd924224cc4ac894506fa072c32f80cc880742742a044018b622aca1ddca1b12660f6450e401f803e3d341eb83d312e50e464ab83878b6225621b3c45b06b90ce622d8358861b2a1c54683d112950bc6246856c858719dc28142c1835e3c9a133c4b104cd0afe2e88e16855b02a4056825783be082c16841c994ba29a416a8a1083130c3425d8188824344bc09041c188f639f416580d4835306dc0d78192834f0bdc06a41a58106180a06ac54b01aa43920c4c5fd13120f244c5417b87b21af453a411193460f5c5b340c381860b02063c2732035007e7a78ae0800b001400f82ad049a009c0638223022219dc2f985c70b92007432b4111856a0dac3149198818f007c0954005800a044422e801f018e4662088c01f086a0a8c2fb4005855a031c15a801f044608fc124824d04320014088844f0cae123423f82a3057d0446231841b086a0a8c23e817b212601e62d286e6800b0a8c002844f0cae123423f82be800b10d41518005070a0e84088817b0dce0b2c03c417b83522a041ec86bd12c504ae541894907b22a02088c56d0a35031e00f868a80f3169423e4005886a0a8c002401f855a08fc124824d049e088c1ae8357133e007c0ba8079037206c40089129223605140c982b50586114c0638111070a0e8418a91550e0e30ac34e865a822310ac86e801108020e541f291550e0e36dc74f40c7837206c40c980110cb2070c2bd857309120e0487a83c102f60c3203cc01f055a088c1ae899f06ae0ca421a8219047e0924126856300f2069424380c70286115408840c7890e0d744cf8357065210d415a85ef0bd2114c0638111a13a0a8c23e83e10596071c0e481110b462abc5518f9f14e5044608886bd095e29bc1d68a70818f0a8c07682c3031216940c3800b0dce04ac06383bb01de17fc0d386bd0d0a29e42018a6e834b0d744cf8435054618320bdc395070e1a3a0a2c143095101e6156822306ba267c21a82a30af6183200fc2ad04460d744cf84350492424c00f81c30cb201e41d0813f87820f3203cc08b00220a8c1ca8390803f0924127822306ba424c029835704320ab41268027047e01e424d84970af215d47d0813f08be114c0f2847d0bde05ec00f847704ea12ac1a590410776069209fc49706ba424c01382b50cf211f41ae8455028a0d5c0bd801f08ee09d4297813f03ba0eec0e040798492093c111835d2126014c1ab8219055a093401385770ae6189c31480790896095c13a86510bb2070423e407985e20934013823f049e15dc2bd82c70b1a12541dd83b5041a0ce403c816f06cd0ab615682af23321a2e2bd86568d0706240c380ce8caf1a2c541458d8c4e0b1c13a858c8bef29a435e8a80855b0ab434344d984da1a0c7c242ad855e092410c8223055a0d5c2fb844d096212cc11f8249049a093c15186cf08fa0b2c26c848d02c2123c2158ff889b3255c17c817b04ea009c00f834b0d7205ec2bb8573090213641dd86568d9f0a8c849848f0d9b255c35cd19514f22a840ea89cc8d6b24844a381d5129d0b0e00b82c28bef0d5c17c846504da04a420d83350d6a11f6727847d1b5e17dc176c50900b213c417646b5a126062406f8187020a)) (q (ReplayFast.packedGroup 6 0x3ba138c0270ce614d429d81f084cb1244247801e84c715ec826422d8c8218820dcc1b90b51084e18f8321098618aa072c2470449033e07280ce841f030c0a041e1995a41ec1b940ff83c203fa106c15b1fe507de21d8e6881ff113419a80ff08fa0f0a0f0c3350c8619442268d8480cf019c1ae41dd8a0a3fdc5f741d5806e42ea047c0fd01f607d40178261011d074e32084ce838314647cd41ab8b220f9a0d2c5cb1829062e232909908cd039620f80e4809b0b9c02641818c86192c316417b8c2219d431641718ada3ff40e4416d8c22104a074c0e904f9058e53a900f1555058653a836914a903a67f780e882bb0e34671412589c613a476341238a8e0dea090c5dd1d8903d679f84051d2903a624a831c81b7251c35e89528183313c4d5401d849a0072058c34d077d0266164912f0635019e1c1835480a70cdc2d0402d9cee38ec72c8dad1bca139c1a1402588520ad200ec0e3004a0e9c016801d0175009600e80bb005a15ec124824f003a02ec012802d0af215d411f80b700a608943308537016202dc01683551fce0e142c490d9029a0e8404c8067018240848148643078214b2033c20b00ce1a0a060c49702e2098c06a83eb076e3ac205dc53f0bf1014e06d801d80a6117c22c853f047e158c05b8121003a125c7d0843501aa03d4060900f01d1007609180530a7e0a2422c801d08060f3200ec0530a7e104411f90ab0246121c05b85750af2129c32e83a707420484144845f08b2114c2ed90f504920f4c1c28435049e08fc2b180b7079a0ec42e883c1003a06f42ca82250176082401880f502ba3a7c0b08eb5024a1df48814161862a185c350415d83fa1b1c3bb8125824a075c0ae89ba824b12bc3a6874f0b6a1b6439f877f20e206045208a65231e2512091c05308b210fa090c5730c5216ea07ac953138e074c5578a7314c6168c1794053849e014a073c5710c89033615581d4818f0c1414640c583ee0a5a05ec02704c9014e01683a7004a116c002823f049200b42bd8385074202f424b8fa101aa014c1a8821b0a35014e0298956817b00b4012845b000a08fc22a80b7035603f407d8187027a02ec10d81a5079902ee11f82490af211ec11280bb2152058205dc57508f202f4109801c816313d425b4025804a00b41d381dd047e00b42bd83a7004a02c42468103038102c6016802501c60e141d3861f01621872029c61b03c245540734025805a0e9c012802d00a61234081405384920094002802d0af610d41c280b10c36048400282490af608fc05b80530dce0e14058861b0b46255c1c883d9080102c64ab863d221a0f6407a405381be08fc0298f5b054209e2029c579000a15ec33c824900a6136400e405385f2037c13981b30afa02ec232402581620014062802d0af60e1411f8249004a26dc30d848d018d00960028249049e014c10d80b70a6e00741a884b1004902c6124800512ae0314226802d049e08fc2bc85750af60e142b180b708f60d5c05884d9099204941a5801d017a41040b1816d01aa153c30d849f01960332062c249018900962bc8575004902c60588052824319340bd858681d30f6453a40c5805a15ec33c824f047e00141c280b700a61194090853706a2086c00e83ed024626dc30d80c7079a0fbc0c580c501d20692090c00508f60d5c17c833b1f31009617c822d0992048401283710afa0a6a0f0c5df1e290776110835c8353298c5518a9d058a294a0b3c6a31eb6047416e4161843637ca032c03f0d020f92016c0e30492077401680b702c20194268914b016e134407e823f049e40a41b3816704510196016816103ba06a433c80fb01fa077c0c38493229610ac2df80b722ba3fe435384f506ba089409e820900ae033c0dd806501863e1c29741a9816e13420b0c02d087e120c25e816103ba10ac8a7900506c211343664161805a093c0d481dd085610fc0f08483202605841d583f7097a0fbc27d911707820c320f1ca9114d60b5c52f41dd805a03be247843e81d713240ee820d0a6e084c19b852281cf177c75940db84360d72016c02d087d031e06a82cb07dd00b601680db089a038c063842b016e08fc12780e709f60d340a98613097a112a073c44d05820b0c1ee402d8492031c071802d047e039c4ab835d094a3c4c7bf80d481cf03bc01680e3018e036c127823f08560d740a984bd03c6035413f8ef901d6083a016c0c701de038c10d802d05361c2c14c402d805a155429e80e703c709c425c40e7816e10ac13f879f01ce0b1a077c0ef01b6031c4db80e30b7e078c11290fd042a0d6400a8f7083c7038c21585bf0a7a00b42a885550436078c7bf80d5082a3b2c75383d51b99078e13e816904f503be08180db82d6116c0f180c70856038c0a68cab0b1243647f380db04fa408431f82cd01aa162486c814d01b610ac7f3814f016e255c252853d005a32242aa858107f2093c114804f057e0f72063c67501de031c1b540ef8ae615dc06380e3049e12f44ab8675016e040c25d85c30cea12d431381ad0362450407744bb8d1212ec7068ef902f239a226cc53704260892063c4d9018e093c11f845b01c6113416044d988b612f618582c3a21a255c1eb80f594ea0aac4e440c78492093c11f845b01c615dc2b980b701ea11341a982c306164434112821303ba031c08183d7143a412c26c42c38492) (ReplayFast.packedGroup 6 0x15c62c828518b5001601f8005002209345e04011807e01145c48065083a0042032c045007e022c00d8b7c808b0914002403f800a0914008803901e2015c17c911b007e3384615808b003630045ed82df0a2e1dec8718bdc807f0044078911b000a00fc0a880570a12016417c824d03ea320c1cc826921c60f1a01fc06500ad001600880f1007e05140b38005049e316c6858bdd008a08043648705025d059e0a282a302a303c438a4145849200fa097c4e507c9019615f8c7e807f00fc67080f100ae01941238c0117b60b7c6a3406599c2004402b8c2b0116354c00d8c0117b6301c12a85090b32089c2a48bd6807f004417b809b00ca0ffc11c81dd007e4554641403f8022026c0ee803f22aa31b462f8545081d019604d8255002200fc07884ef0c8e193c3168065073204bc5c98653214504be1cc803f05ee04bc6658d1d0c4607840ba80d4825f0e6401f8057194618e4381821f19e6029465a40658136095427786470c9e18b402b82f71b32348c668807f01aa05d40dc8065147633bc16f821f0b7903c611080f100ae04bc5c480590446316c0a2801105f21a9482e8379003a320a078c12f0446316c17c853f21a6015c0978b8900b20514008812d09de03c20a2c12f044230aa097c12f028a015c17b82f902a22f846708bdb04462f741428a0b149e293416b80ef14b1054600884f318461b2438283e5002104be008816709e60114097822303fe1b040a881ef028a07c420e817683eb0afc02b41779476004402b8b7d17b62f7420383a302ee00345fa8be921b6063c1ef41f1825a004420e801109e6015c28b8b7c83df00440a28167049a015c60382bf1781059e1108011028a2f3411d82211712315403f84ef05f904be0b382210116088c0088057181a2e2462d8059025e093464184eb07320f1a0b3c24d0022088404581450446455427980570b7a0e645e08c4b00b244720a2c09b0036088404541238cde1582088c1df028a0a74005835a820f16440658332820b188c274854706e61db47bb81510b3208c2073c58304b903661cb838501b22efc6fb40d982020e1406c8e3101bf11cc7bd80170032090206cc0d9080a37c206cc101070a013c81984c308e638c406f8e0701b2039c0c781051c4a041c71a84711b4e383c01b805b217a441c371812d050637f41ef8214820f0e14819810108e60ff47184105870a040487f903308e638c41a683fd1c69039e7038e1901ce16dc70040e789da048a06fc4cb098e04041c280df1ec60414351818f01ce030c0b3410187120e141d281ef20b60e141d281ef020207d40838e8b03e23c6c3118f8b080a3cdc2048f3b0222080e241908a820f012c0c6856b020d07d612581ee83e307c42048f3a83e30e940f7810100960e141908f8b093611342028f370ad63fe2080c389074a158c080824b03010406077804b1ade0e142b580b523560624240867504a6416c79b9021080a040474541ef872e147a0f3c5590a21075e0fa86628043009c01041cf804e07c20e6c60108d5072e33d832a833311bc0f790b482d3075c22287a082cb0acc2fc414b8a7a12da07ac1cb039a073c49340e18b221a7a06ec03703fe32c436083d10bc1027e1cf8483210a3dea042d111008f1b0c7b78046805f0214017404789ce16441cb80dd06ed00ee0658538805f3df47bc805b0766027c198401b8136006c017803b0036011c0a18462808f063400d801118461b040a8824b19c2015c0238f5f01ea038466b83a319e5038668c8ce700ae038468140f58c9e191c6ae81a681c30a14505402f848e30aa00dc0f50036050c0c683a90c75006e00d8f49075215aa00dc1b10c8e12d400d80b702ca015c1048047016602a412b8188803706c432384b502ca00340a581bf0caa011c00d89f7085e079c21880e1067a02a40174165808e35620a5c0f5056600ea0a0c0b3031103d607a8345064a173207ac057041203940df864703621954192800d096a053c30a8f7313ed03a625a801e81a708e41238dfe817b255c52c82a714f102ae05b82ac812b17c407a40799fd612a2038c2e302d101360ef8071009a0acc0a581df016e0b8c28e9013015a0462038c2b300e201347ab82e300f101c60ef804d01fa08cc030c0b7045501360b282f7016e117422b8071015603ec07e81410186063c02680e707ea0254249867320fa023c030820301d102ae038845708ba077c171851d009a0fd405580e7012a124c308907d0486104a055c0b703be0b8c809851d015a046416e845700e2117402683f508be030c13b80ab017a034c24940bd82ca19cc24486110abe0b32055c6430c96162c1dc80bd1bd101c60ef80b700e208d40cc80ab0a3908d603882e3213901c622f816505ee077c05b813d028603ec07e81410186063416c808f0126018411a823f00e20d8c30a822485b302dc1718143215609bc20842d59e5a101474042cd89b60ef2165c43707c60eb481242c987b224e2163ca6b14260b5452f42c5821e072c10680f30d590a7e29984fd053d0b063618f6f13390afe1ca80cb1a410a861a3869b0d92431a14dc4e70942444214cc69123390a5e01981ab89c2032c0d5428d873e1e22052c07f0daa1a647d58ca5014a0b641b9428989c214ac82f8fb084ff151c2a28ee484fb19cc251427b803a007a139c3bd07820d3482840ef8922)))) (q (q (q (ReplayFast.packedGroup 6 0x18d202fc00503ad002e002800a80af001413a4051800a071a027c0050389011600281ba806300140d9402d800a033a012c00501f603f40c3820e803700140ef83da802303cc4df4001803639dc10d801b1cee0094737802d002239e40008e3b09da39346d6803700b200c41478e71047a39642a381ff0f1e00f606e86c10d3e3de41e5832a8063393400d8e77004a39bc6d680011c7600dc0088e7909da39cc018834f1ce232044ca4031803639dc0128e6f22fe00b66f28dad000238ec0088e7920621b2434d80111cf2000471d8fc5001213b4196401b800236b471d80111cf2006c0428de4803700040088e790b22006c6d68e3b006e0094737804b040233043618e711ede0a1c2ee8d151ce9006e0008e3b004a39bc0088e79070a0e6c1d48e73067e3792000c0251cde13fc0288f7b0036004473c80251cde36b40168001069a39c402d8cc30ec61da47bc8693050239cc1cf91b11bc900060088e790b220094737821f1cbe36b42708e750892178c3b486930002032c1d48de4805b00941b18e6e804b36b401c80111cf23f7c0168e3b044239dc10b8e4d172e0092016c0111cf213ac61186c90e0a1d2c00883931cf1009610f8e5e8037088473b4011802239dc1248e3b1b5a44443648705047e093c00e801b09f646cc016401b9bca04bc73740118022093c6f24011803639bc1ca82210021006e00e90e08033098c0a94011a2aa38ea007c9cd05b626a2006c2e502f5001602b8209001e0044112800d06c60012008c21f003213c4008800f00362eec01b80251b3207fc006800506421b2434d800f000a0ea41cd8c0121ae35ba012c00f001a001427d823f097e00941918ccb18020e140c24025801e003400284bf0196300200dc0190022006c0128b7d001a00140189177178100c601e82f70ac616441cb82bb024e0ffc5d4402580320bb402b40198032006e0068723000900665e6800f18fe015c0088b8900320a5c6414019801a45dc0024011800a013c0258031001e015c0f5801101c6006464a804500362f345c48c0d190631b463f8125224a316418380810a8a16647d6401b808a325400d8025000a012c0078057180e36645e08cef1aea138c02c859e808b0e6c002402589e23254002804b001e015c0128c01177633ac02c80d10736163c6b74025800a0e6c06a401b800a013c018800f00ae311462585090582080200cc00501c6013c0188017001e015c0f582f70032311461b8c0d189613c428482010612165c360875903da150c11b8c168033038c2028005009600c400780571b0e36045d781ab17e900460088005001a413400b82f7063e131411b804b04aa0064241848105d50066002800d063e131c26284df052a413402580310032005c1fb83811b0e2fd463983651ac50046002800d0cb2070c008839b07d10046006801e801f003c0028011008a006c5be8bc1004a0e6c15d8ba8804b00140068c988037017c007801b178e004401284ed00ae016488e822317b9017e008802509da015c02c832c804b0114007800d000a301c2858024808b003400286470362044c1d380e8804b004400d8005019600941d3839b18960a846ba4025801a25b200dc00d0c2a0012008c00d000a0d8c008800f001a001417b8bcd19061a941268c5f04c611dc8a781b88023003c00284f7001a015c0f586590386191c0d88011096a0c941b18f6b003630346d08bcd171200541e08c6d224a016472a80250766319a012c307010227fa008c1c30cb200441e0801b800a00341cd8c98802300344b7400f800a13dc260800d801a088c007800d043e009402b8c7f0a1201146418591133a092c11e876718be31547d585470ad10036012800f0036001402b8075069e0d4c110800d02622e246338059221201dc3468f791ec20dd402f8c73192a004203ac00f00ae0824072402583620014012800f003606fc1a98149001a19541a78431011610f2012c045001e092c012864f0c8e18b2012c1f900ae0824112800f00362e0c02281f9000a015c17c807509ce1dec2ed82b5004a04b41a68517018101d6007824b011634740d380b3087d01160078ab50009003e00e800f0116015c6038045180214242708591133a1d9c7d58ca717ae12747d84045801e00141a9822317ba436486a400f801e015c02c8033003a0114111821f019601d434a85ab0ed61b0c06f8d99206231fa06fc05700b2142433e899d190501160458005037e1954022834f06a614fc218800d21b227da022c00f0196003c02b803300b201d434a876b003a191c17c8655008a44142fd845f09ad011602b8d0b22d23432007c00500ae0bdc007834f17762df4284801d17820e5c27085910a560a243b38b931f560ffc6538ba8801f2df417b804507fe08fc02b8ba31752003c5e0404597462e4c0e186590786001402b854b175201141a98bbb01be2f041cb913281bf001427d839d235e0dfa022c1bf0caa0034218835b0116088c29f804513ed03065c48bbb17822e8c5c18cc08117022c3238005036212d41a9845920420be44cf80c081ab015c28484e1133a1dac3b386cb1f5607f46538c6c8183001402b820905ee0be41128bbf091a122c4db80d519e5022e3238005036212d41a980570412022c122822481170be432381b1133e12d2032c0f51c3a0302022d0cf000900fe1cd80de8023) (ReplayFast.packedGroup 6 0x32c02c8f05059e0a641a340478072088478440398a4a00e402d8f0b09c20d742c880471c1a00cc0658397020e3c141cd8980808f091c02d8f0b0a4a00e41ae84271d5202148888e0d0d8a3eac65380468073016c785842700723aa401b80852222383436486c50e0a3eac7ef8ca71e020a34782403980b600e41c2805d0d6500e601c83631e0100e602d8f0b09c200e46518703048e08e41228e0d1dba029477c405b9f82007421380cb049208fc1268ea91dba3be4273915901be01fc03983850add011e7a38f0480830db41974035936e0ad4021402f8cd619945b5401f94ea27240668a9e802f03345444007802e001c24c8f89156a005412584c51dda06041de830c800f005c00f8191031a005c7c484c51dda137c7c58ab5177e416c6288015089a1164101848f008e00bc02080351b7e371c6e280071b81011e00080470c46016c0808e9116420f8c58e405b8c46164402d8e411b620a6c741405b87122caa023ce8d1c923a646dc8e8700c20a02017ceed080a08f40178f391d863cd47a18ddb1dd2153405681e922e207ec1eb8046805f09fc01787630eda016c0808fd91e41016e13f859100b6141c7e78528805f021c0808f371e6637640178ee6810f09fc2c8805b060a141c04381ed0eb207a475140878b5e16b45b5405b9baa3aec79880a91dc5011e3618f6f0d960c1428385290b5a1afa016c0030e91007e0778492802f005c241843e802f3e242658f8b0096416c85780b5011a15ac0b780870162005c01680a708b212042e283dc802f12cc0538ff908aa079200ac34d20b60d3406280470642005400b831f052a0a4487084c30692108400f8ddb1c66016c1c58f39076a022a00fc34d003d03161a6841b0425016e065896c808f0d3402e905b063e0c8414a90ff193e368426180150692106c0238df508d23b02023c05b018a368c0239030818b164404291110d8617d47b78dfb050e177c10c8e0a80b738c40048dd88087010c73080c509ee016c7c48de2818b016c6f180431cc22ad473680d5018a38e47358e6d0b22016c6f18dab047a00dc1a08e56818b03a402dcdab018a39b402d80091c71016e02d80d6818b010c730805b1cd6032c1108e39003a086c1318e4b02a60164732919d07161a441a3405b81960384736805b003a25d202dc52501ea08940218e6101c239b427d80cb006603e41c2838b0792399402d855305c2398c1268c1901de18a400e852121fa070472f80c502e103e607a8e3909ce03847368343047e395a07ac0e1049239b2070c0cb0066164404284e11c720f9c0704043808639b46d5823f049e092472b8de301be38e2021c3130ac60e4c0218e6b0442455471c40e9848e378a070c2171c95037e03f84f305f9035e1108e6a808739b406b8e610726164410b8e4b00860c0a06bce61072638e464387070d96035a06ecfa503e5035e71c8c231cc103561c280d501ae399c01f83891cc9035e5df8e39052a0ff47348353069a39ac6d580f91cc503561c98e60815b0a041d9855b0e1902a62a6838901c1025e04b80a91359002606584ed1f6e1e3c3648009157d02ae0878e3e805300a406a8a308053289401480d7135e02ac5178a2702d6288c21c80ab145e02b4014866b01ae26bc49c81d906021bdc3c28a2708b61ccc2dc85e50f3a149450340d7805202ac0668a2e815b289401482ab135e035451880ad144d035606a89388157289c49c80ab146203561ec8a32819f09bc7f6402994660b2401440ab81fe033a014ca3514623db44d78a3301aa0abc511810d1272289c014843b145e03fc0554029854628947b689af032e00a206aca35144e14fc22c8f6d135e289433b8133084a28bc51182a5135e040c0cb81f6815b0a9c0b58a2281570f4451640a981e626f204bc0f31421025600e82548007000c35d407981fa006a033c11d00350186494911080ab2fcc1f84053843e0952005c24904490016002845b091e11748cc400581ba123c2468005045e0f74002814d044603740b5800b091a001409c819b023602ac24190fd03be0354117801d025a0d745df809509c602544ab80530bba04fc28983970a2e3772029c1210bce0e5c33f400b81ba00140a6822306b500160c780dd000a0814029800b2041014e0ef80b720260b42005c643000a081410380dd02d612340ef80b701f640cc241821f0b12053c7ce8061023603547a9827900ce0f040e980d700a60422002c005031a02dc00280ad0152046409c400580f2123406e801d04aa077c07e818700163dec87884c301d2001406f8092800b037424681df01fa061c00590f1016e0014115400b80160374246848f003a0954241809702ba1cec1ee400b81ba1234247801d04aa061c241809700aa002c119844103c5002e07e80dd03be02dc115820b0446002c19c405583be0374246801d04aa061c07e8f7b098603a407d8483098e0fdc26f90f1012e089c24680dd091e00740ef80b702ca0894151813b0126082c02a83dd025a03c407a8ec307fa3b1207ac1d512ae375c2ee8ddc81e3188c53c8ab3148e42844ac40e982d60112072cbbf06b9037e09d822481bb123c7b6919881ab43d4828805081a3039c7d4812280b744f402d8566819f24e451683d114650016002811081270014049408f800a023a060c0050b4d022e002826680ef00143414075800a)) (q (ReplayFast.packedGroup 6 0x442558007085a003433a84b5035e123c01b81030b8a195c1e083c300960d3c041801509a900460068007007600442fc403b891e02dc003842d0206120401b86750446069408b80750432005426a808307fa17c42f68db3007637b200ac103002a0f5c1be8082802b040c1fe807307ae0df2008c53f193100362478037000e10b40068011014e123c33a8037000e10b4006801106ba0d5428a824b0a7a073a008c103057a011c2038409072e379a006c007091e10b4006805914f500361858a7b0d0e0042003c05d006e123c02a806700a22efc0038015193e12040458a83089a123c006808b12ae2a7c5328a1d154a27240ac860907c60662045c10307ae022c1be8db91c923a1c278906680a3123c033810300ba00dc24080510ad6025404883f2812b123c01b805d00aa019c081848100a219d404b82470cea0b0c1f7824b056a029c316860b0b8a027c2808094812f1334262824b039d01460288091889a195a033c6752042195a02ac055091e3db408180370902113c02e80b700a101562478f6d020600dc240844f08b2019c14a80551506025c0394051888212cc05f80a900a2134c04840bf88160e541cb82d4816f092c000405d816e29ec22c848f016a120421a803700ba0a8c4df848f005200b4032817b05a60f140ab866f165102de33a902114f501964df802901e600b416383c51652260c5608064816b122c02140ad938e24841ec89c8806f007401b80ac811f29944a283d914c5023687a90050b9e406203fc2d30002174a032c66f0b2500b64a38a7507a229d44a383d914e600b41eb8a6b0916465453c402d94ea251c1ec8a7314da0f5c535847f14e229a407f8a6f08b23db4136848b009e26ec507806514f230ec087815b0c0210ec8068c3d005a01fa034c57f04b9019e27b808c807304ac01c845f08a610d400082d300ce10fc24280b500d21372033c0af00cd00ce17480018ce600cc15180e3055e0a2c209822d04e2184460a84350002267c04780b589ba1af40d440018066038c13284130c220acc0004033806e00ca046c48b063d00f6262803c8097012c046403d89a600f2057c27b0af602ba012cd5b12460f6401240af803a02b62b18949150a04ac32b8a6903b211fc53f82f11f3d02ae559885910ba28742c28a6480070bd405c800281532ed422040a78496123c00680018392000201ec0b70079029605b80ce813f02dc0a54099816e0a7a04ac0b701d5024e05b80c2811f02dc12c408b8b220362043c35f0399020e6f783971d2d01e66d283971bb90006081800080ef10ec7dd406b87c21672003c3a9000d01a680783fa8003025c000406785ca05b2021c197137d002600484090085018e4e380f31435017e6d48d9f1b620aec6dc405b88a6324a02bc45f010d014e37c9100808b047c015402d819200b2019c67304e21892018c5c10a1e1062013c15b00c100961548956804332dc5b29046803708343188084801708bc05b80fb01fa002c09d80770186061c149818f0286008400281df01c6014c02f835b12dd002e010800b02ca002c22f8005016e00944b7401994ea0b5c532400ba32a03bc53c80ef000a2abc00c844300161af200cc00b01de00140ef8b0915ae2da48ae8b5d086e1af2005c00b003202dc07d80fd0422019c06180050799006607791950179002e0108005044a08e4122801900b60084112800b048e08e412280190036009c708401981f6405c00c904e804f008411280ef048e006c11c824501a616943738e092196380a00dc02101de0894005817500362efc11c8245070a16943738027006203c476d4031811613a408286231b9200cc0f040279dbe3bbc77e82b9232a299a00dc1df004203bc00d802706ae01aa00dc0ef03be006c013d15d2331006e00d807901fa077c08e8521016e01a41308044803701ac077802101fa0014112800b048e19e400d813d004e08e405b8119036a41040724027823a046c09e824701fa077c05b852d212e015c0188239048a08a40138172803700140ef80b7029e006c1a6807700c6082c85f818880f303ec07e80b700d201e4813406b800a11843fb912b00d501e6061807880d702bc00440218132077c111915d004244ac002853f076e002402dc05b2209008609e80990436008400dc0fb01fa02dc0618083003500860c780990a7e04f419284550442027c10d83510a7a14dc00281df01de025433c81e70126023c060806b036e008411b855d07fe0c3c6f4409f800a050204cc0050255022e7658efb1b9a0a5c77e4087856602ea027c48d009d00e61578038810b10ec0554031806213e2025c04b013d00ee019803a80ff10ec1624027804e0262039ce930b223a42030ccb705b6420405f405d8616004601481030022010a02dc14707b20582017c2ff206e00ba02cc53f06b9013e7b68102808f12b422884091d0100f61b78612807314fc13e4037803a1a2a00cc6410c921944855804e8013373c00480391e1200648bf8009006e093c78540379e0200e478482210726187200cc0391e12088400c8037008e3c0201bc0191e16002411e8edd0a8e00e478482211d5213b401b834f04363c0c76b81ff0f1e00f47664047864e187200cc24f0013002400e800900723c240238ea91c1a086c7668059057e00647804009808e3aa470680091e15016670680471d52) (ReplayFast.packedGroup 6 0xb4c4d240118ea60ada007c2d300022acc16d8019009a2872006caab0007005437c800d0de2000a006c00d0256003c4ab80570025000e00680030776003c4ab801107b200b41e6812b087e0d7c1b68aa300422abc2ce80390035004e00883d9001a003c4ab800300c6271c00a86f30db21bdc39986a90df20eec01681d905de214442a83cd0256290c2c180b90ef2009c54e807d021e01dc018813703420a94037806d213e05540094015801a000c1dd801107b200b40078957196e40e455782d30001000e006800f12ae00441ec802d03b20f34095843f015e0f441eb80151486002c01980b3138e2abc1d7848706320c5c55186010006006c00e846b1f2e1b5c85082a3017500762c180af0e8a1d2436e86fb1fc61de4188822704120a8c04c83fa800710fc05780b3090e2a8c09583af062e0c641e68a430ba2114c058834d153a024c1de810f0c9601c4047878302be000a00ac00d001e255c00883d9079a04ac21f83d106be0db45518033155e180452185830016007421a8453153a0f8c23587430e8a1ccc36e8023002a072c3bc401d801e255c006812b00220f6452183cd087e0db45518033155e18041af802d03b2006c23587450e921b7437d8fe3032a0c4481b822714c60a8c16980a52155006e1f083e301422a7200aca9d138e01f48b6400d8022003c4ab800d005900460078957129200444ac80070ce600e421f83cd12a61214248866d12a20eec00a894f0056011417d810b015a0a8c7d14015800e254c21b90150ea21d34399873f0046006c4a182b1124100460078957129200740088951002a3db422c826d12420df4081847f129617142b280ff1d2e10ec4a74015802225444a4800f12ae10fc1e6836d002a009e01581bd207d005621f801112a20f344a9836d129e10dc016900f05a60b5c024894480232524007895700220f344a98015008a253c302800b0775005e229802b01420cd40de83e1010e0efa00ac01112a602b40b4874d088a0f341d886011292003c4ab802d01b6135c1528941002a016c4a740158e7e1b641f182cb08de072c0cf80e68023252400789571eda09b40168921004e24ca007c00f0022001c1c34011801e199c2ed801112a2005c1c8812b087e0c5c1898953088612741e680af0bb603bc1dd82b702b607443a6874f0e7e1ac400a835f00522a3c0be82d301da0df40c0827280530d7c2e882b70ea21cbc2218081006a05e4014840d0c860f8c1de8335129d00d615b874f0d621d3439f81d102b60ec47fa817f124203dc19780a3129e1a5c1f18f7d084500a616981ce802f005c007843f0bb612441c84017801e254c0088951088612741e6812b087e02bc33385db07760adc0ad81d10ea21d343a787330db21cfc358801506be0ebc4a0809b0b0605f41be832f129e16e41f1838f082e0ca40d183bd00d2143412d401582b6254c1e6812b0f1a11b44a783e1066a155c85880ad004a3f244a14011801e10fc2ed84850721003e2ed83d9001e004421f848500290046016800f07b20f34095801114860cd400b83bb0052115408f85572076023482840298172176c4e3810300c618f41e2803521420344169822704121aaa00bc00f087e124400783d90bb60052008c3d107b2003c21f83cd15462a742ed83b700220f8c05783d7002e0eec3c6900d0f060d7c36b8aaf14c60b945218fe30db61ccc8a8832903020ef200bc491002b4654557401187c616e43a187450e661b7420b802322a2068c0e580e71485003e2ed8011002a003c0164015805a005c23f8015000e0f442ed8029232a2aa2014c007005200dc0ec86670bb600ec4308a21154216e41f18439007e43ec37b86f90b5a16cc39987850de2105c8a885e5041a04542938607018d00fe003816b017900ee2ed9194806f16c44e64029819a285c55080271535005600383d10bb600542d88a98802b03fc008c0072331003e006895707ae001c128400d802e0f441eb80071eda00fc00789bf15222a1c014807f01fe32dc54486f70df2043c35486b700860032007c47f007e3db400b81d907a2001c00889cd001e26a44e089c5206e03fc30086f913861bc41064011809e00fc22c801d1eda005c1e8800700222a6451080ff01e6064c74b85910075004623f803f08b2007433b801707a2004401b80270a4a164450a80ff142e10ec1f180151e8100fe7b6801707ae001c4de8a7b14222a1423f802714fd005e1eb801704da00fa00bc00507a20f5c4ab8047091a26fc54380ff002d011e1eb803f891a29ea01dc103000e2a1454c8a2108b203fc07981930a7e3a5201bc3d10022009c50a8a110cee116407f8a1708760f8c29f8f3f002b045c03a4011943229fc5498cb705b603cc03080ff0dee1be40ce8a9b0d521adc006c43b0306032c09b4009a32a2aca001c0030e91001e245800d000e123c2168103090200dc0048029005a02d44df894b002200040bd806480232efc00883fd05a600546d9803f0496017a00ac0cb026a060c840807a802336d412580cb1bdd00260088007001a19d425a81ad091e10b42408037001219440c08015085e092c2558103027e01e43578082802b00fc00a826b0ad63e2c1fb401592ae111c4e483d712410026003800d0cea12d40d78009007e0f042e240098022001c247842d020600547c289b7056a002200ac007085a))) (q (q (ReplayFast.packedGroup 4 0x2452a89c9021a00042ed8025001a19a42d88fa31566005450e40098002176c1e6812b087e004c004800f066a324c09485d7007a10cc0c58537013e14f46c8821d01b9003e000800d002e003c50e40098026005c26a800d0002110c50e82b70ea21cbc2ed800900160f340578313081a0f840c0822d01123e1400f40178002100400ac491087d004e00083cd025610fc00a8013143a1244200401588aa324a009c175001a0004007c44300160f3421f8955153e003c008caa506da012424280aa801f00042dc800d056e1d3439f86d90ea21ccc2218955079e127410687830f1a0f8c31986d7082e068c12d8a44800300b4005895700022acc4aa800d079e12741e6812b087e004416d82d7001e287424389c9154a180450f84450ea21d3439986d90e7e005c54f802307c60b2c042846b1fca072c31b86d7033e097c522401192ae002c0008ab3079a04ac00690350df21d4c4aa81db0f42269421b89c9008a2a7a005c3cd02560034169802d00160ba41728a1d14ca00444ab8ed5139201140b18437153d0046006802d0ce20b4c4aa805300160ba450e80110019002e169800d12aa076c559800b12ae004c37c875308e9004e017802c80172acc01682d3079a04ac0068013008a40d454f86f90ea6002c50e84370b35004e4e4800d005a) (ReplayFast.packedGroup 2 0x2c4ab8f6d1391002e000800700061002002c00100160034136895701fe0014001801e801b0c3424680008017000c541400980062552000c003001a10fc09583cd001600040048a55001e005c50e82b700221d3422a8041065e028439f8aa506be01aa008ca9f088625540ba82b70ea21ccc0118010801f)) (q (ReplayFast.packedGroup 1 0x3435b8a8d013a060a007c001000e2acc0028cb7143900360008005143a001c559800b025a003423f8aa4801b1be435b82db09aa1c3a005c0030002) (ReplayFast.packedGroup 0 0xb4001800b000a002400080071566287416d800f0df2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26506 : (runProg 6 (evenMask 217) (s26506,get4 s26506 0) p26506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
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
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  intro h26 h36 h40 h42 h58 h68 h84 h86 h88 h90 h104 h106 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26506 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4116,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5050,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u58 (R u42 Z2144 42) 58),Z6090,(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨(R u63 Z3127 63),Z6943,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4468,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R (R (R Z5547 u26 26) u36 36) u90 90),Z1287,Z1287⟩,⟨(R u110 Z2377 110),Z6223,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3320,Z7135,Z3320,Z3320⟩⟩,⟨⟨(R Z507 u106 106),(R Z4700 u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1631 u24 24),(R (R Z5783 u36 36) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2593 u122 122),Z6464,(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3633,Z7647,Z3633,Z3633⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4873 u72 72) u120 120),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1922,(R Z5956 u68 68),Z1922,Z1922⟩,⟨(R u63 Z2814 63),Z6662,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4178 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z5114 u26 26) u90 90),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2223,Z6124,Z2223,Z2223⟩,⟨(R u58 Z3190 58),Z6996,(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨Z269,(R Z4530 u96 96),Z269,Z269⟩,⟨Z1393,(R (R Z5576 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6260,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,Z7194,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4737 u26 26) u72 72) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1760 u106 106),Z5810,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2636 113),Z6524,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3691,Z7720,Z3691,Z3691⟩⟩,⟨⟨(R u15 Z734 15),(R Z4899 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u110 Z1958 110),(R Z5992 u68 68),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u113 Z2953 113),(R Z6714 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4380 u26 26) u90 90) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1110 86),(R (R (R Z5419 u26 26) u87 87) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2252,Z6151,Z2252,Z2252⟩,⟨(R u127 Z3249 127),Z7045,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4592,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1465,Z5700,Z1465,Z1465⟩,⟨(R u49 Z2524 49),Z6318,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,Z7280,Z3488,Z3488⟩⟩,⟨⟨Z604,(R (R (R (R Z4799 u26 26) u72 72) u87 87) u90 90),Z604,Z604⟩,⟨Z1809,(R Z5832 u120 120),Z1809,Z1809⟩,⟨(R Z2694 u120 120),Z6562,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3735,Z7835,Z3735,Z3735⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4971 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2027 u104 104),(R Z6022 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3035 63),(R Z6756 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4417 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R (R Z5526 u26 26) u90 90),Z1235,Z1235⟩,⟨(R Z2289 u106 106),Z6194,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3266 63),Z7108,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4642,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5758 u36 36) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),Z6414,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3553,Z7434,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z645 79),(R Z4848 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1873,Z5864,Z1873,Z1873⟩,⟨Z2750,Z6596,Z2750,Z2750⟩,Z3774⟩,⟨⟨(R u79 Z788 79),(R (R Z5018 u36 36) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨(R u58 Z3087 58),Z6884,(R u58 Z3087 58),(R u58 Z3087 58)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4140,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R Z5054 u120 120),Z917,Z917⟩,⟨(R u58 (R u42 Z2152 42) 58),Z6095,(R u58 (R u42 Z2152 42) 58),(R u58 (R u42 Z2152 42) 58)⟩,⟨(R u63 Z3140 63),Z6971,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4482,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1350,(R (R Z5553 u26 26) u90 90),Z1350,Z1350⟩,⟨(R u110 Z2384 110),Z6234,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3325,Z7146,Z3325,Z3325⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4710 u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5788 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6476,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3642,Z7679,Z3642,Z3642⟩⟩,⟨⟨(R u110 Z710 110),(R Z4879 u72 72),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u40 Z1927 40),(R Z5962 u68 68),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2846 127),Z6667,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4314 u26 26) u87 87) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1037,(R Z5151 u36 36),Z1037,Z1037⟩,⟨Z2235,Z6132,Z2235,Z2235⟩,⟨(R u110 Z3217 110),Z7011,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4553 u36 36),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1404,(R (R Z5580 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6274,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,Z7233,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z557 79),(R Z4742 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,(R Z5814 u120 120),Z1765,Z1765⟩,⟨(R Z2668 u36 36),Z6536,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3697,Z7754,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4907 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u110 Z1968 110),(R Z5998 u68 68),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2961 u122 122),(R Z6731 u68 68),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z3959⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4398 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5453 u87 87),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2261,Z6160,Z2261,Z2261⟩,⟨(R u127 Z3253 127),Z7051,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u40 Z360 40),Z4606,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1494,(R Z5719 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6332,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,Z7321,Z3495,Z3495⟩⟩,⟨⟨(R Z613 u68 68),(R (R (R (R Z4816 u26 26) u36 36) u72 72) u90 90),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1815,(R Z5836 u120 120),Z1815,Z1815⟩,⟨(R u49 Z2713 49),Z6571,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3741⟩,⟨⟨Z758,(R (R (R Z4976 u26 26) u90 90) u120 120),Z758,Z758⟩,⟨(R u40 Z2033 40),Z6031,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3049 127),(R Z6806 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4422,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1257 u26 26),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2295,Z6199,Z2295,Z2295⟩,⟨(R u63 Z3270 63),Z7113,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4676,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1546 86),(R Z5764 u36 36),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6430,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3578,Z7477,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4857 u72 72) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1896,Z5871,Z1896,Z1896⟩,⟨(R Z2775 u22 22),Z6610,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5025,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2109,Z6066,Z2109,Z2109⟩,⟨Z3107,Z6892,Z3107,Z3107⟩,(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4156,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z951 84),(R (R (R Z5105 u26 26) u36 36) u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2191,Z6104,Z2191,Z2191⟩,⟨(R u127 Z3154 127),Z6980,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4500,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1361,(R (R Z5558 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u110 Z2394 110),Z6246,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3353,Z7160,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z524 15),Z4718,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5793 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z6488,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3649,Z7691,Z3649,Z3649⟩⟩,⟨⟨(R u110 Z717 110),(R Z4889 u72 72),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1934,(R Z5968 u68 68),Z1934,Z1934⟩,⟨(R u40 Z2871 40),Z6680,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3874⟩⟩,⟨⟨⟨Z35,(R Z4368 u87 87),Z35,Z35⟩,⟨(R Z1048 u22 22),Z5161,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2240,Z6138,Z2240,Z2240⟩,⟨(R u63 Z3237 63),Z7024,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4568 u36 36),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1430,(R (R (R Z5584 u26 26) u90 90) u120 120),Z1430,Z1430⟩,⟨(R u110 Z2492 110),Z6288,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3452,Z7243,Z3452,Z3452⟩⟩,⟨⟨Z580,(R Z4750 u72 72),Z580,Z580⟩,⟨(R Z1788 u36 36),Z5824,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6546,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3718,Z7770,Z3718,Z3718⟩⟩,⟨⟨(R u79 Z745 79),Z4913,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1977,(R Z6007 u68 68),Z1977,Z1977⟩,⟨(R u58 (R u42 Z2977 42) 58),(R Z6740 u68 68),(R u58 (R u42 Z2977 42) 58),(R u58 (R u42 Z2977 42) 58)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4405 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1121 86),(R (R (R Z5511 u26 26) u36 36) u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2275,Z6170,Z2275,Z2275⟩,⟨(R u127 Z3257 127),Z7062,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4616,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,(R Z5738 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z6342,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3505,Z7345,Z3505,Z3505⟩⟩,⟨⟨(R Z617 u68 68),(R (R (R Z4821 u26 26) u72 72) u90 90),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1852,Z5856,Z1852,Z1852⟩,⟨(R u113 Z2731 113),Z6580,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3760⟩,⟨⟨(R u15 Z762 15),(R Z4991 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z2040 40),Z6036,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3057 127),(R Z6829 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4446,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1273,(R (R (R Z5537 u26 26) u90 90) u96 96),Z1273,Z1273⟩,⟨(R Z2319 u46 46),Z6204,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3274 63),Z7119,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4684 u120 120),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5774 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6444,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3613,Z7579,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4863 u36 36) u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1901,Z5915,Z1901,Z1901⟩,⟨(R Z2779 u22 22),Z6619,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3813⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5032,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2130 u106 106),Z6071,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3117,Z6898,Z3117,Z3117⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4170,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5110 u26 26) u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2214,Z6112,Z2214,Z2214⟩,⟨(R u127 Z3165 127),Z6989,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z244,Z4511,Z244,Z244⟩,⟨Z1388,(R (R Z5565 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u110 (R Z2399 u106 106) 110),Z6254,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨Z3375,Z7170,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z539 79),(R Z4726 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1751,Z5803,Z1751,Z1751⟩,⟨(R u113 Z2632 113),Z6510,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3665,Z7707,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z728 15),(R Z4893 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1943,(R Z5984 u68 68),Z1943,Z1943⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6702,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4375 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z5168,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u42 Z2245 42),Z6147,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3242 63),Z7041,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4584 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1452,Z5627,Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6310,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,Z7254,Z3458,Z3458⟩⟩,⟨⟨Z588,(R Z4759 u72 72),Z588,Z588⟩,⟨Z1798,Z5828,Z1798,Z1798⟩,⟨Z2687,Z6552,Z2687,Z2687⟩,⟨Z3729,Z7806,Z3729,Z3729⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4967 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2019,(R Z6012 u68 68),Z2019,Z2019⟩,⟨(R u63 Z3024 63),(R Z6746 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4409 u26 26) u90 90) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,(R (R Z5520 u26 26) u90 90),Z1142,Z1142⟩,⟨Z2285,Z6182,Z2285,Z2285⟩,⟨(R u127 Z3261 127),Z7071,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4634,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1510,(R Z5753 u36 36),Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z6407,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3536,Z7383,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1868 u68 68),(R Z5860 u120 120),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2739 113),Z6590,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3765⟩,⟨⟨(R u15 Z766 15),(R Z5007 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z2050 40),Z6043,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3068,(R Z6871 u68 68),Z3068,Z3068⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4460 u120 120),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1282 u90 90),(R (R (R Z5541 u26 26) u90 90) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u110 Z2329 110),Z6214,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7126,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R Z480 u26 26),Z4692,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5779 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2571 113),Z6455,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3618,Z7638,Z3618,Z3618⟩⟩,⟨⟨Z688,(R Z4868 u72 72),Z688,Z688⟩,⟨Z1913,Z5943,Z1913,Z1913⟩,⟨(R u86 Z2798 86),Z6624,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3830⟩,⟨⟨Z864,(R Z5044 u120 120),Z864,Z864⟩,⟨Z2135,Z6080,Z2135,Z2135⟩,⟨(R Z3121 u122 122),Z6921,(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4120,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5051 u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u42 Z2145 42),Z6091,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3128 63),Z6959,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4474 u36 36),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1341,(R (R (R (R Z5548 u26 26) u36 36) u90 90) u120 120),Z1341,Z1341⟩,⟨(R u110 Z2378 110),Z6226,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3321,Z7137,Z3321,Z3321⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4704,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5784 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6470,Z2594,Z2594⟩,⟨Z3635,Z7655,Z3635,Z3635⟩⟩,⟨⟨(R Z696 u46 46),(R Z4874 u72 72),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1923,(R Z5958 u68 68),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6663,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4180 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5118,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2224,Z6126,Z2224,Z2224⟩,⟨(R u58 Z3195 58),Z6999,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4538 u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1394,(R (R Z5577 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6264,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3412,Z7196,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z551 79),(R Z4738 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1761,(R Z5811 u120 120),Z1761,Z1761⟩,⟨Z2645,Z6526,Z2645,Z2645⟩,⟨Z3692,Z7724,Z3692,Z3692⟩⟩,⟨⟨(R u15 Z735 15),(R Z4900 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u110 Z1959 110),(R Z5994 u68 68),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u113 Z2955 113),(R Z6725 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3895 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4384 u26 26) u36 36) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1112 86),(R (R (R Z5427 u26 26) u87 87) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u42 Z2254 42),Z6152,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3250 127),Z7047,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4600,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1467,(R (R Z5708 u36 36) u96 96),Z1467,Z1467⟩,⟨(R u113 Z2525 113),Z6328,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,Z7281,Z3489,Z3489⟩⟩,⟨⟨Z607,(R (R (R Z4813 u26 26) u72 72) u90 90),Z607,Z607⟩,⟨Z1812,Z5833,Z1812,Z1812⟩,⟨Z2700,Z6563,Z2700,Z2700⟩,⟨Z3737,Z7840,Z3737,Z3737⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4973 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2028 u104 104),(R Z6023 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3036 63),(R Z6759 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4418 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1247,(R (R Z5528 u26 26) u90 90),Z1247,Z1247⟩,⟨(R Z2290 u106 106),Z6195,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u63 Z3267 63),Z7109,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4644,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u86 Z1534 86),(R Z5759 u36 36),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6416,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3555,Z7455,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1892,Z5865,Z1892,Z1892⟩,⟨Z2753,Z6606,Z2753,Z2753⟩,Z3793⟩,⟨⟨(R u79 Z791 79),(R Z5019 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u42 Z2084 42),Z6062,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3091,Z6889,Z3091,Z3091⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,(R (R Z5102 u26 26) u90 90),Z934,Z934⟩,⟨(R u58 (R u42 Z2156 42) 58),Z6096,(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨(R u127 Z3151 127),Z6976,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4490,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,(R (R Z5555 u26 26) u90 90),Z1355,Z1355⟩,⟨(R u110 Z2388 110),Z6236,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3326,Z7149,Z3326,Z3326⟩⟩,⟨⟨Z512,(R Z4712 u120 120),Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5790,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2607 49),Z6482,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3644,Z7680,Z3644,Z3644⟩⟩,⟨⟨Z714,(R (R Z4880 u72 72) u120 120),Z714,Z714⟩,⟨(R u40 Z1928 40),(R Z5963 u68 68),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2849 127),Z6668,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4336 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z5153 u36 36),Z1038,Z1038⟩,⟨Z2236,Z6134,Z2236,Z2236⟩,⟨(R u110 Z3223 110),Z7013,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z282,(R Z4554 u36 36),Z282,Z282⟩,⟨Z1413,(R (R (R Z5581 u26 26) u90 90) u120 120),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6276,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,Z7238,Z3437,Z3437⟩⟩,⟨⟨Z562,(R Z4743 u72 72),Z562,Z562⟩,⟨Z1785,(R Z5815 u120 120),Z1785,Z1785⟩,⟨(R (R Z2670 u20 20) u36 36),Z6538,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3703,Z7756,Z3703,Z3703⟩⟩,⟨⟨(R u79 Z742 79),(R Z4910 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1969,(R Z5999 u68 68),Z1969,Z1969⟩,⟨(R u58 Z2966 58),(R Z6736 u68 68),(R u58 Z2966 58),(R u58 Z2966 58)⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4400 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5469 u36 36) u87 87),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2267 u36 36),Z6162,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3254 127),Z7056,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4608,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1495,(R Z5727 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6338,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,Z7332,Z3496,Z3496⟩⟩,⟨⟨Z614,(R (R (R Z4817 u26 26) u72 72) u90 90),Z614,Z614⟩,⟨Z1817,Z5853,Z1817,Z1817⟩,⟨(R u49 Z2718 49),Z6572,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3756⟩,⟨⟨(R u15 Z759 15),(R (R Z4977 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z2034 40),Z6032,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3050 127),(R Z6807 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4430 u36 36),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1259 u26 26),(R (R (R Z5533 u26 26) u90 90) u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2316 u46 46),Z6200,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3271 63),Z7115,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4678,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5765 u36 36) u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2547 49),Z6438,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3589,Z7567,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4858 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1897,(R Z5872 u120 120),Z1897,Z1897⟩,⟨(R Z2776 u22 22),Z6611,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5027,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2121,Z6067,Z2121,Z2121⟩,⟨Z3114,Z6893,Z3114,Z3114⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4158,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),(R (R Z5106 u26 26) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2210,Z6106,Z2210,Z2210⟩,⟨(R u127 Z3162 127),Z6982,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4502 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,(R (R Z5561 u26 26) u90 90),Z1366,Z1366⟩,⟨(R u110 (R Z2395 u106 106) 110),Z6248,(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨Z3357,Z7161,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z529 15),Z4720,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1712,Z5794,Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z6494,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3651,Z7692,Z3651,Z3651⟩⟩,⟨⟨Z718,(R Z4890 u72 72),Z718,Z718⟩,⟨(R u40 Z1936 40),(R Z5970 u68 68),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2881 u24 24),Z6682,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4370 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1057 86),(R Z5162 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2241,Z6139,Z2241,Z2241⟩,⟨(R u63 Z3238 63),Z7025,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4574 u36 36),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u84 Z1440 84),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u110 Z2493 110),Z6298,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3454,Z7245,Z3454,Z3454⟩⟩,⟨⟨Z581,(R (R (R Z4754 u26 26) u72 72) u90 90),Z581,Z581⟩,⟨(R Z1789 u36 36),(R Z5825 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2681,Z6547,Z2681,Z2681⟩,⟨Z3719,Z7784,Z3719,Z3719⟩⟩,⟨⟨(R u79 Z746 79),Z4916,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1978 40),(R Z6008 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u58 (R u42 Z2979 42) 58),(R Z6742 u68 68),(R u58 (R u42 Z2979 42) 58),(R u58 (R u42 Z2979 42) 58)⟩,(R (R (R Z3994 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4406 u26 26) u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u86 Z1122 86),(R (R Z5517 u26 26) u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2276,Z6172,Z2276,Z2276⟩,⟨(R u127 Z3258 127),Z7063,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4618,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,(R Z5743 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6343,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,Z7351,Z3517,Z3517⟩⟩,⟨⟨Z618,(R (R (R Z4822 u26 26) u72 72) u90 90),Z618,Z618⟩,⟨Z1858,(R Z5857 u120 120),Z1858,Z1858⟩,⟨(R u113 Z2732 113),Z6582,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3762⟩,⟨⟨(R u15 Z763 15),(R Z4999 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z2044 40),Z6038,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u127 Z3061 127),(R Z6842 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4454,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1274,(R (R (R Z5538 u26 26) u90 90) u96 96),Z1274,Z1274⟩,⟨(R u110 Z2326 110),Z6210,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3291 127),Z7120,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4686,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5775 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z6450,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3614,Z7585,Z3614,Z3614⟩⟩,⟨⟨Z669,(R (R Z4864 u36 36) u72 72),Z669,Z669⟩,⟨Z1905,Z5923,Z1905,Z1905⟩,⟨(R u86 Z2788 86),Z6620,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3816⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5035,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2131 u106 106),Z6072,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3118 u122 122),Z6899,(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5111 u26 26) u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2217,Z6118,Z2217,Z2217⟩,⟨(R u127 Z3166 127),Z6990,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z247,Z4512,Z247,Z247⟩,⟨Z1389,(R (R Z5572 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u110 (R Z2400 u106 106) 110),Z6255,(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,⟨Z3378,Z7177,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z543 79),(R Z4728 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1754,Z5805,Z1754,Z1754⟩,⟨(R u113 Z2633 113),Z6514,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3668,Z7709,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z730 15),(R Z4894 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u110 Z1955 110),(R Z5986 u68 68),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u49 Z2927 49),Z6703,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4376 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5169 u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2246 42),Z6148,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3244 63),Z7042,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4586 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1454,(R Z5668 u36 36),Z1454,Z1454⟩,⟨(R u49 Z2514 49),Z6311,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3460,Z7259,Z3460,Z3460⟩⟩,⟨⟨Z594,(R Z4762 u72 72),Z594,Z594⟩,⟨Z1799,(R Z5829 u120 120),Z1799,Z1799⟩,⟨(R u84 Z2688 84),Z6558,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3730,Z7809,Z3730,Z3730⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4968 u26 26) u90 90) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2022,(R Z6018 u68 68),Z2022,Z2022⟩,⟨(R u63 Z3025 63),(R Z6752 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4410 u26 26) u90 90) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5521 u26 26) u90 90) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2286,Z6186,Z2286,Z2286⟩,⟨(R u127 Z3263 127),Z7080,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4636,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,(R Z5755 u36 36),Z1516,Z1516⟩,⟨(R u113 Z2538 113),Z6410,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3539,Z7423,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4828 u36 36) u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5861 u120 120),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2743 113),Z6592,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3767⟩,⟨⟨(R u15 Z767 15),(R (R Z5009 u96 96) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 (R Z2051 u36 36) 40),Z6050,(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z3071,(R Z6872 u68 68),Z3071,Z3071⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4462,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1283 u90 90),(R (R (R Z5542 u26 26) u36 36) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u110 Z2330 110),Z6215,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3317,Z7131,Z3317,Z3317⟩⟩,⟨⟨Z486,Z4694,Z486,Z486⟩,⟨(R Z1627 u24 24),(R (R Z5780 u36 36) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2573 113),Z6456,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3619,Z7640,Z3619,Z3619⟩⟩,⟨⟨Z692,(R Z4870 u72 72),Z692,Z692⟩,⟨Z1918,Z5947,Z1918,Z1918⟩,⟨(R u86 Z2799 86),Z6654,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3832⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5045,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2138 42),Z6082,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3122,Z6926,Z3122,Z3122⟩,(R Z4110 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4134 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 (R u84 Z902 84) 86),Z5052,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u58 (R u42 Z2146 42) 58),Z6092,(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨(R u63 Z3137 63),Z6960,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4478,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,(R (R (R Z5550 u26 26) u36 36) u90 90),Z1343,Z1343⟩,⟨(R u110 Z2382 110),Z6227,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3322,Z7139,Z3322,Z3322⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4706,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5785 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2596 49),Z6472,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3639,Z7662,Z3639,Z3639⟩⟩,⟨⟨(R Z697 u46 46),(R Z4877 u72 72),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1924,(R Z5959 u68 68),Z1924,Z1924⟩,⟨(R u63 Z2824 63),Z6664,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4184,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z5139 u96 96),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z2229,Z6130,Z2229,Z2229⟩,⟨(R Z3201 u46 46),Z7006,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4542 u96 96) u120 120),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1400,(R (R (R Z5578 u26 26) u90 90) u120 120),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6270,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3417,Z7216,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z555 79),(R Z4739 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1762 u106 106),Z5812,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2647,Z6534,Z2647,Z2647⟩,⟨Z3694,Z7745,Z3694,Z3694⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4901 u72 72) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1960,(R Z5995 u68 68),Z1960,Z1960⟩,⟨(R u113 Z2956 113),(R Z6726 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3903⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4386 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R (R (R (R Z5428 u26 26) u87 87) u90 90) u120 120),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u42 Z2255 42),Z6158,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3251 127),Z7048,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4602,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,(R (R Z5713 u36 36) u96 96),Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z6330,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,Z7285,Z3491,Z3491⟩⟩,⟨⟨Z610,(R (R (R Z4814 u26 26) u72 72) u90 90),Z610,Z610⟩,⟨Z1813,Z5834,Z1813,Z1813⟩,⟨(R u49 Z2706 49),Z6564,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3738⟩,⟨⟨(R u79 Z755 79),(R (R Z4974 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,(R Z6024 u68 68),Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R Z6761 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4419 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1248,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1248,Z1248⟩,⟨(R Z2291 u106 106),Z6196,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3268 63),Z7110,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4646,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u86 Z1535 86),(R Z5760 u36 36),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2544 49),Z6418,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3557,Z7462,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4853 u72 72) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1893,(R Z5869 u120 120),Z1893,Z1893⟩,⟨Z2767,Z6607,Z2767,Z2767⟩,Z3794⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5023,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u42 Z2090 42),Z6063,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3096,Z6890,Z3096,Z3096⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4146 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,(R (R Z5103 u26 26) u90 90),Z935,Z935⟩,⟨(R (R u42 Z2158 42) u46 46),Z6102,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u127 Z3152 127),Z6977,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4494,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,(R (R (R Z5556 u26 26) u90 90) u120 120),Z1356,Z1356⟩,⟨(R u110 Z2389 110),Z6242,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3351,Z7150,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z518 15),Z4714,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5791,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2609 49),Z6486,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3645,Z7688,Z3645,Z3645⟩⟩,⟨⟨(R u110 Z715 110),(R Z4881 u72 72),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1930,(R Z5964 u68 68),Z1930,Z1930⟩,⟨(R (R Z2855 u87 87) u120 120),Z6678,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4356 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u22 22),Z5157,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2237,Z6135,Z2237,Z2237⟩,⟨(R Z3225 u122 122),Z7014,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4556 u36 36),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u84 Z1428 84),(R (R Z5582 u26 26) u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6282,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3439,Z7239,Z3439,Z3439⟩⟩,⟨⟨Z565,(R Z4745 u72 72),Z565,Z565⟩,⟨(R Z1786 u36 36),Z5816,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6539,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3706,Z7757,Z3706,Z3706⟩⟩,⟨⟨(R u79 Z743 79),(R Z4911 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u110 Z1970 110),(R Z6000 u68 68),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u58 (R u42 Z2968 42) 58),(R Z6737 u68 68),(R u58 (R u42 Z2968 42) 58),(R u58 (R u42 Z2968 42) 58)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4402 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5509 u26 26) u90 90),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2273,Z6163,Z2273,Z2273⟩,⟨(R u127 Z3255 127),Z7057,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4610 u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1496,(R Z5728 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6339,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,Z7338,Z3498,Z3498⟩⟩,⟨⟨(R Z615 u68 68),(R (R (R Z4818 u26 26) u72 72) u90 90),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1846,(R Z5854 u120 120),Z1846,Z1846⟩,⟨(R u49 Z2719 49),Z6578,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3758⟩,⟨⟨(R u15 Z760 15),(R (R Z4978 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z2038 40),Z6034,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3051 127),(R Z6818 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨Z146,Z4434,Z146,Z146⟩,⟨(R Z1260 u26 26),(R (R (R Z5534 u26 26) u90 90) u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2317 u46 46),Z6202,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3272 63),Z7116,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z459,Z4680,Z459,Z459⟩,⟨Z1553,(R Z5766 u36 36),Z1553,Z1553⟩,⟨(R u49 Z2548 49),Z6440,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3595,Z7573,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4859 u36 36) u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1899,Z5879,Z1899,Z1899⟩,⟨(R Z2777 u22 22),Z6612,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5028,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2125,Z6068,Z2125,Z2125⟩,⟨Z3115,Z6895,Z3115,Z3115⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4160,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u87 87),(R (R Z5107 u26 26) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2211,Z6108,Z2211,Z2211⟩,⟨(R u127 Z3163 127),Z6984,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4506,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1369,(R (R Z5562 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u110 (R Z2396 u106 106) 110),Z6250,(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3359,Z7164,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z530 15),(R Z4722 u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1735 u36 36),Z5795,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2623 113),Z6495,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3661,Z7694,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4891 u72 72) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1937 40),(R Z5978 u68 68),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2912,Z6683,Z2912,Z2912⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4371 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1058 86),Z5163,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2242,Z6140,Z2242,Z2242⟩,⟨(R u63 Z3239 63),Z7028,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4576 u36 36),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5586 u26 26) u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2505 u104 104),Z6302,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3455,Z7249,Z3455,Z3455⟩⟩,⟨⟨Z585,(R Z4756 u72 72),Z585,Z585⟩,⟨Z1796,Z5826,Z1796,Z1796⟩,⟨(R u84 Z2682 84),Z6548,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3722,Z7785,Z3722,Z3722⟩⟩,⟨⟨(R u79 Z747 79),(R Z4918 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2015,(R Z6010 u68 68),Z2015,Z2015⟩,⟨(R u58 (R Z2987 u26 26) 58),(R Z6743 u68 68),(R u58 (R Z2987 u26 26) 58),(R u58 (R Z2987 u26 26) 58)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4407 u26 26) u90 90),Z88,Z88⟩,⟨(R u86 Z1127 86),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2277,Z6174,Z2277,Z2277⟩,⟨(R u127 Z3259 127),Z7066,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4620,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1503,(R (R Z5751 u96 96) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6344,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3521,Z7356,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5858,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2733 113),Z6583,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3763⟩,⟨⟨(R u15 Z764 15),(R Z5004 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z2045 40),Z6040,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u127 Z3062 127),(R Z6850 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4456,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1277,(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),Z1277,Z1277⟩,⟨(R u110 Z2327 110),Z6211,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3293 127),Z7123,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u42 Z474 42),Z4688,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5777 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),Z6451,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3615,Z7586,Z3615,Z3615⟩⟩,⟨⟨Z671,(R (R (R Z4865 u36 36) u72 72) u120 120),Z671,Z671⟩,⟨Z1911,Z5931,Z1911,Z1911⟩,⟨(R u86 Z2789 86),Z6622,(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3817⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5042,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2133 u106 106),Z6078,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3119 u122 122),Z6911,(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4174,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1005 84),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2218,Z6120,Z2218,Z2218⟩,⟨Z3175,Z6993,Z3175,Z3175⟩⟩,⟨⟨Z262,(R Z4518 u96 96),Z262,Z262⟩,⟨Z1390,(R (R Z5573 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2401,Z6256,Z2401,Z2401⟩,⟨Z3380,Z7191,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z544 79),Z4732,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1757,Z5806,Z1757,Z1757⟩,⟨(R u113 Z2634 113),Z6522,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3689,Z7710,Z3689,Z3689⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4895 u72 72) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1956,(R Z5990 u68 68),Z1956,Z1956⟩,⟨(R u49 Z2932 49),Z6704,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4378 u26 26) u90 90) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5178,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2248,Z6149,Z2248,Z2248⟩,⟨(R u63 Z3247 63),Z7043,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4588 u36 36),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1455,(R (R Z5669 u36 36) u120 120),Z1455,Z1455⟩,⟨(R u49 Z2515 49),Z6312,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3465,Z7266,Z3465,Z3465⟩⟩,⟨⟨Z595,(R Z4766 u72 72),Z595,Z595⟩,⟨Z1800,Z5830,Z1800,Z1800⟩,⟨(R u84 Z2689 84),Z6559,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3732,Z7810,Z3732,Z3732⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4969 u26 26) u36 36) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2024 u104 104),(R Z6019 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3030 63),(R Z6753 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R Z4010 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4411 u26 26) u90 90) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5522 u26 26) u36 36) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2287,Z6188,Z2287,Z2287⟩,⟨Z3264,Z7105,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z437 65),(R Z4637 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5756 u36 36),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2540 113),Z6411,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3540,Z7429,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4838 u72 72) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5862,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2744 113),Z6594,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3769⟩,⟨⟨(R u15 Z768 15),(R Z5015 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 (R Z2052 u36 36) 40),Z6054,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u58 Z3085 58),(R Z6876 u68 68),(R u58 Z3085 58),(R u58 Z3085 58)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨Z194,Z4464,Z194,Z194⟩,⟨(R Z1285 u90 90),(R (R (R Z5545 u26 26) u36 36) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2347,Z6216,Z2347,Z2347⟩,⟨Z3318,Z7132,Z3318,Z3318⟩⟩,⟨⟨Z496,Z4696,Z496,Z496⟩,⟨Z1629,(R Z5781 u36 36),Z1629,Z1629⟩,⟨(R u113 Z2574 113),Z6458,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3620,Z7641,Z3620,Z3620⟩⟩,⟨⟨(R Z693 u46 46),(R Z4871 u72 72),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1919,(R Z5954 u68 68),Z1919,Z1919⟩,⟨(R Z2800 u120 120),Z6655,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3842⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5047,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u58 (R u42 Z2139 42) 58),Z6083,(R u58 (R u42 Z2139 42) 58),(R u58 (R u42 Z2139 42) 58)⟩,⟨(R Z3123 u122 122),Z6929,(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R Z4112 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4136 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 (R u84 Z903 84) 86),Z5053,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u58 (R u42 Z2150 42) 58),Z6094,(R u58 (R u42 Z2150 42) 58),(R u58 (R u42 Z2150 42) 58)⟩,⟨(R u63 Z3138 63),Z6968,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4480,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,(R (R Z5551 u26 26) u90 90),Z1349,Z1349⟩,⟨(R u110 Z2383 110),Z6228,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3324,Z7143,Z3324,Z3324⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4708,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5787 u36 36) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6474,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3641,Z7673,Z3641,Z3641⟩⟩,⟨⟨(R u110 Z704 110),(R Z4878 u72 72),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u40 Z1925 40),(R Z5960 u68 68),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2826 63),Z6666,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4188,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5148 u36 36),Z1023,Z1023⟩,⟨Z2230,Z6131,Z2230,Z2230⟩,⟨(R u110 Z3211 110),Z7010,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4550 u96 96),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1401,(R (R Z5579 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6272,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3418,Z7227,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4740 u72 72) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1763 u106 106),Z5813,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2652,Z6535,Z2652,Z2652⟩,⟨Z3696,Z7746,Z3696,Z3696⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4902 u72 72) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u110 Z1967 110),(R Z5996 u68 68),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u113 Z2958 113),(R Z6728 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4388 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R (R Z5430 u26 26) u87 87) u90 90),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u42 Z2258 42),Z6159,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3252 127),Z7050,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4604,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1471,(R (R (R Z5714 u36 36) u96 96) u120 120),Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z6331,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,Z7290,Z3493,Z3493⟩⟩,⟨⟨(R Z612 u68 68),(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1814,(R Z5835 u120 120),Z1814,Z1814⟩,⟨(R u49 Z2707 49),Z6570,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3739⟩,⟨⟨(R u79 Z757 79),(R (R Z4975 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z2032 40),Z6030,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u127 Z3045 127),(R Z6762 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4420 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R (R Z5531 u26 26) u90 90),Z1254,Z1254⟩,⟨(R Z2294 u106 106),Z6198,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u63 Z3269 63),Z7112,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4648,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1536,(R Z5762 u36 36),Z1536,Z1536⟩,⟨(R u49 Z2545 49),Z6426,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3561,Z7476,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4855 u72 72) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1894,(R Z5870 u120 120),Z1894,Z1894⟩,⟨Z2774,Z6608,Z2774,Z2774⟩,Z3795⟩,⟨⟨Z811,Z5024,Z811,Z811⟩,⟨Z2102,Z6064,Z2102,Z2102⟩,⟨Z3105,Z6891,Z3105,Z3105⟩,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4154,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5104 u26 26) u90 90) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2189,Z6103,Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z6979,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4498,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,(R (R Z5557 u26 26) u90 90),Z1357,Z1357⟩,⟨(R u110 Z2390 110),Z6244,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3352,Z7158,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z519 15),Z4716,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5792,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6487,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3647,Z7689,Z3647,Z3647⟩⟩,⟨⟨(R u110 Z716 110),(R Z4882 u72 72),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1931,(R Z5966 u68 68),Z1931,Z1931⟩,⟨Z2870,Z6679,Z2870,Z2870⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4360 u87 87) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u22 22),Z5159,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2238,Z6136,Z2238,Z2238⟩,⟨(R u63 Z3235 63),Z7022,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z291,(R Z4560 u36 36),Z291,Z291⟩,⟨(R u84 Z1429 84),(R (R Z5583 u26 26) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2477 u46 46),Z6286,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3451,Z7240,Z3451,Z3451⟩⟩,⟨⟨Z579,(R Z4747 u72 72),Z579,Z579⟩,⟨(R Z1787 u36 36),Z5823,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6540,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3710,Z7761,Z3710,Z3710⟩⟩,⟨⟨(R u79 Z744 79),Z4912,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1973 u104 104),(R Z6006 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u58 (R u42 Z2971 42) 58),(R Z6738 u68 68),(R u58 (R u42 Z2971 42) 58),(R u58 (R u42 Z2971 42) 58)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4404 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z5510 u26 26) u90 90) u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2274,Z6164,Z2274,Z2274⟩,⟨(R u127 Z3256 127),Z7058,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z406,(R Z4612 u120 120),Z406,Z406⟩,⟨Z1497,(R (R Z5729 u96 96) u120 120),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6340,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3500,Z7343,Z3500,Z3500⟩⟩,⟨⟨(R Z616 u68 68),(R (R (R Z4820 u26 26) u72 72) u90 90),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1847,Z5855,Z1847,Z1847⟩,⟨(R u113 Z2727 113),Z6579,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3759⟩,⟨⟨(R u15 Z761 15),(R Z4980 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z2039 40),Z6035,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3056 127),(R Z6824 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨Z152,Z4438,Z152,Z152⟩,⟨Z1261,(R (R (R Z5536 u26 26) u90 90) u96 96),Z1261,Z1261⟩,⟨(R Z2318 u46 46),Z6203,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3273 63),Z7118,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4682 u120 120),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5767 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6442,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3602,Z7576,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4860 u36 36) u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1900,Z5883,Z1900,Z1900⟩,⟨(R Z2778 u22 22),Z6618,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3811⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5031,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2128,Z6070,Z2128,Z2128⟩,⟨Z3116,Z6896,Z3116,Z3116⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4168,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5109 u26 26) u90 90),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2212,Z6110,Z2212,Z2212⟩,⟨(R u127 Z3164 127),Z6987,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4510,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,(R (R (R Z5563 u26 26) u90 90) u120 120),Z1382,Z1382⟩,⟨(R u110 (R Z2397 u106 106) 110),Z6251,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨Z3372,Z7165,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z531 15),(R Z4724 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1750,Z5802,Z1750,Z1750⟩,⟨(R u113 Z2624 113),Z6496,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3663,Z7695,Z3663,Z3663⟩⟩,⟨⟨(R u15 Z727 15),(R Z4892 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1940 40),(R Z5982 u68 68),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6684,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4374 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u87 87),Z5167,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2243 42),Z6146,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3241 63),Z7029,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z300,(R Z4582 u36 36),Z300,Z300⟩,⟨Z1447,(R Z5613 u36 36),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6304,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,Z7251,Z3456,Z3456⟩⟩,⟨⟨Z587,(R (R Z4757 u72 72) u96 96),Z587,Z587⟩,⟨Z1797,Z5827,Z1797,Z1797⟩,⟨(R u84 Z2683 84),Z6551,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3724,Z7805,Z3724,Z3724⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4966 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2016,(R Z6011 u68 68),Z2016,Z2016⟩,⟨Z3018,(R Z6745 u68 68),Z3018,Z3018⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4408 u26 26) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1141,(R (R Z5519 u26 26) u90 90),Z1141,Z1141⟩,⟨Z2278,Z6176,Z2278,Z2278⟩,⟨(R u127 Z3260 127),Z7070,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4630,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1504,(R Z5752 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6406,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3524,Z7365,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5859,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2738 113),Z6584,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3764⟩,⟨⟨(R u15 Z765 15),(R Z5006 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z2046 40),Z6042,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3063 127),(R Z6860 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4458 u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1280,(R (R (R Z5540 u26 26) u90 90) u96 96),Z1280,Z1280⟩,⟨(R u110 Z2328 110),Z6212,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3296 127),Z7125,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u42 Z477 42),Z4690,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5778 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z6454,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3616,Z7633,Z3616,Z3616⟩⟩,⟨⟨Z685,(R (R Z4866 u36 36) u72 72),Z685,Z685⟩,⟨Z1912,Z5935,Z1912,Z1912⟩,⟨(R u86 Z2797 86),Z6623,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5043,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2134 u106 106),Z6079,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3120 u122 122),Z6914,(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4176,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5113 u26 26) u90 90),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2219,Z6122,Z2219,Z2219⟩,⟨Z3177,Z6995,Z3177,Z3177⟩⟩,⟨⟨(R Z268 u22 22),(R Z4522 u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1392,(R (R (R Z5574 u26 26) u90 90) u120 120),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6258,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,Z7192,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z545 79),(R Z4733 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1759 u106 106),Z5807,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2635 113),Z6523,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3690,Z7718,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4898 u72 72) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1957,(R Z5991 u68 68),Z1957,Z1957⟩,⟨(R u113 Z2952 113),(R Z6713 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4379 u26 26) u90 90) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z5418 u26 26) u87 87) u90 90),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2249,Z6150,Z2249,Z2249⟩,⟨(R u127 Z3248 127),Z7044,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4590,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1464,(R Z5684 u120 120),Z1464,Z1464⟩,⟨(R u49 Z2518 49),Z6314,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3467,Z7278,Z3467,Z3467⟩⟩,⟨⟨Z601,(R Z4767 u72 72),Z601,Z601⟩,⟨Z1808,Z5831,Z1808,Z1808⟩,⟨(R u84 Z2693 84),Z6560,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3733,Z7834,Z3733,Z3733⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4970 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2025 u104 104),(R Z6020 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3031 63),(R Z6755 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4014 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4412 u26 26) u90 90) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,(R (R Z5523 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2288,Z6190,Z2288,Z2288⟩,⟨(R u63 Z3265 63),Z7107,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4640 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5757 u36 36),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2541,Z6412,Z2541,Z2541⟩,⟨Z3542,Z7432,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z634 15),(R Z4847 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1871,(R Z5863 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2745 113),Z6595,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3773⟩,⟨⟨(R u79 Z785 79),(R Z5017 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z6056,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u58 Z3086 58),(R Z6881 u68 68),(R u58 Z3086 58),(R u58 Z3086 58)⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4466,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1286 u90 90),(R (R (R Z5546 u26 26) u36 36) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u110 Z2376 110),Z6222,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3319,Z7134,Z3319,Z3319⟩⟩,⟨⟨(R Z506 u90 90),(R Z4698 u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1630 u24 24),(R Z5782 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2577 113),Z6460,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3632,Z7646,Z3632,Z3632⟩⟩,⟨⟨(R Z694 u46 46),(R Z4872 u72 72),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1920,(R Z5955 u68 68),Z1920,Z1920⟩,⟨Z2806,Z6656,Z2806,Z2806⟩,Z3847⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5048 u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u42 Z2140 42),Z6084,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3124,Z6934,Z3124,Z3124⟩,Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26506 ok26506)
