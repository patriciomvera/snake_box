import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s38253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139548161054572732) (lf 9002902902068126203924) (lf 57349)) (node (lf 121508719730843) (lf 119859854393368) (lf 120958627840056) (lf 121508719730843)) (node (lf 68723570860085) (lf 9150341751067296202780) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369947) (lf 936856481008582724) (lf 8389369947) (lf 8389369947))) (node (node (lf 13745036271623) (lf 3178773) (lf 9002857874867945439268) (lf 13745036271623)) (node (lf 88255274414891845003001860) (lf 954873085252239432) (lf 13288439878) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 8264979106917989695528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 765686710691774472) (lf 1925351) (lf 1925351))) (node (node (lf 13892722831) (lf 3522881) (lf 891806189405732906) (lf 13892722831)) (node (lf 8633913991695749628042) (lf 9150341744470226436112) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 8265123225404600696878) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 81373255860236) (lf 7449731119) (lf 7449731119))) (node (node (lf 116558702747794) (lf 3178861) (lf 990902974870536240) (lf 116558702747794)) (node (lf 93091568025198314593337364) (lf 1134992876326060056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995624981) (lf 9298276015816687157320) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 9396092940) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1335431) (lf 2056439) (lf 134150351650836) (lf 1335431)) (node (lf 8117414157133615890572) (lf 900827139132686376) (lf 8117459208518689669180) (lf 8117414157133615890572)) (node (lf 3825606689) (lf 1008892084880834588) (lf 3825606689) (lf 3825606689)) (node (lf 123709890977949) (lf 14764728412) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 110512261111941) (lf 3359007) (lf 9002920925262728740900) (lf 110512261111941)) (node (lf 100617059360903) (lf 1135023667417153620) (lf 120960238452816) (lf 100617059360903)) (node (lf 110514274869385) (lf 9298113868637915480104) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 7305739390291907379208) (lf 7315693605) (lf 7315693605))) (node (node (lf 82209907429028706310520840) (lf 3293515) (lf 882798992432857130) (lf 82209907429028706310520840)) (node (lf 11142328842871013425166) (lf 963849490866274320) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 44535523123217) (lf 981894675969933364) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 7231871351402665394188) (lf 1990771) (lf 1990771))) (node (node (lf 13745439023113) (lf 3187075) (lf 120953527566384) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 954858784151683096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319301) (lf 666607518017028104) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259417144) (lf 7748371182666264117268) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 2483200005) (lf 17249050849) (lf 765702099828031524) (lf 2483200005)) (node (lf 1564827) (lf 1008913530592428078) (lf 103361341620284) (lf 1564827)) (node (lf 1613893) (lf 9298086840443081441308) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 6051198663690790535176) (lf 778319) (lf 778319))) (node (node (lf 11476770955) (lf 3424553) (lf 891803990382477350) (lf 11476770955)) (node (lf 57727112241161) (lf 837748699420622864) (lf 884840) (lf 57727112241161)) (node (lf 129207314800843) (lf 963865983540690990) (lf 129207314800843) (lf 129207314800843)) (node (lf 6912794663) (lf 882780301003620360) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3342675) (lf 891813885987192880) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 8043681215233716191248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1008921229322158224) (lf 1135030259721961524) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007157) (lf 1098955282677366796) (lf 2007157) (lf 2007157))) (node (node (lf 6107127819) (lf 89619861536784) (lf 9002920932959310135346) (lf 6107127819)) (node (lf 8120639529) (lf 1116992771199516696) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164807) (lf 9932890132) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 909808493555744788) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 90166933192740) (lf 2617319431)) (node (lf 15100813469) (lf 123158389325876) (lf 13154189380) (lf 15100813469)) (node (lf 47833655336967) (lf 7895990182247599030312) (lf 47833655336967) (lf 47833655336967)) (node (lf 9445746397716005126304) (lf 7231862342004387381256) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10537246859) (lf 3359031) (lf 882796793409601574) (lf 10537246859)) (node (lf 828755251310133384) (lf 7822122127965194256400) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7315529797) (lf 8043681231726390607918) (lf 7315529797) (lf 7315529797)) (node (lf 1925227) (lf 9127690248) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3440993) (lf 1098981670956531760) (lf 1220629)) (node (lf 64325524299827) (lf 9150548910053085855760) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410953392339) (lf 9298276008120105762874) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 107761535320076) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 18143888187405) (lf 963859940119330832) (lf 882806689014251576) (lf 18143888187405)) (node (lf 103916399648939) (lf 1008923970718318616) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439131) (lf 115455096930352) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 828743702276407316) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 548869) (lf 1056879) (lf 909808495837659156) (lf 548869)) (node (lf 103914654638221) (lf 756694358065217564) (lf 990893080071340088) (lf 103914654638221)) (node (lf 8389107741) (lf 6862972507520915324956) (lf 8389107741) (lf 8389107741)) (node (lf 68725987057749) (lf 107759388057668) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 40133315338245) (lf 3375385) (lf 8117450188125295378468) (lf 40133315338245)) (node (lf 1026913085091496068) (lf 1008916278633300040) (lf 108858899759174) (lf 1026913085091496068)) (node (lf 44535120453701) (lf 8043681228427855724584) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 846751500763267080) (lf 1990891) (lf 1990891))) (node (node (lf 13892706439) (lf 3260741) (lf 990885382684278826) (lf 13892706439)) (node (lf 12684927117) (lf 7600842263873569800208) (lf 12684927117) (lf 12684927117)) (node (lf 114912858267791) (lf 9298167915131978907694) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958063) (lf 9002677717688710758412) (lf 1958063) (lf 1958063))) (node (node (lf 1237015) (lf 3482023) (lf 13959299120) (lf 1237015)) (node (lf 65424767508519) (lf 900812289282998296) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045637) (lf 9298167932724164952142) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 990868891083964428) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597579) (lf 1958111) (lf 81371109064724) (lf 1597579)) (node (lf 778273) (lf 1116985077504344104) (lf 9002920938456868274236) (lf 778273)) (node (lf 1441222253529727008) (lf 7379535384781250838556) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 139103322218709) (lf 5460866824533992112136) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 7379454313395251101828) (lf 3490079) (lf 11006705700) (lf 7379454313395251101828)) (node (lf 8486322021408760414342) (lf 1117012567442522202) (lf 990906274479308880) (lf 8486322021408760414342)) (node (lf 936859236700815496) (lf 9298122875837170237480) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443547845) (lf 828737105206640648) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724190736521) (lf 3457357) (lf 134151828045866) (lf 79724190736521)) (node (lf 855780147877691534) (lf 1134986279256490000) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223377) (lf 1008919572671742004) (lf 6510223377) (lf 6510223377)) (node (lf 7986896979) (lf 7231889365801174908940) (lf 7986896979) (lf 7986896979))) (node (node (lf 84626873552489231146975240) (lf 3416479) (lf 134148204101680) (lf 84626873552489231146975240)) (node (lf 31339772813337) (lf 1116988373152940056) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510330671253) (lf 891787499385962504) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200477940) (lf 9002749779680795328532) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 93469494558756) (lf 10000343173)) (node (lf 1318945) (lf 1135014320159031342) (lf 111063828348996) (lf 1318945)) (node (lf 125907571875973) (lf 8265105201110486532124) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827023) (lf 6567707497755597504520) (lf 1827023) (lf 1827023))) (node (node (lf 11476885643) (lf 3309867) (lf 1098969576328527910) (lf 11476885643)) (node (lf 31338833158153) (lf 963849490866044944) (lf 1098999263142936668) (lf 31338833158153)) (node (lf 1053955576127045770) (lf 1135002771930906670) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781927) (lf 111059801817096) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422740499) (lf 3424599) (lf 990893079265738800) (lf 3422740499)) (node (lf 133602945163411) (lf 7822347307946563190800) (lf 133602945163411) (lf 133602945163411)) (node (lf 47834460741651) (lf 9150485880549023481910) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867061) (lf 101164465455116) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537361547) (lf 783715955024183312) (lf 7231970454783723536440) (lf 10537361547)) (node (lf 12416630952) (lf 1135009369000722456) (lf 12416630952) (lf 12416630952)) (node (lf 1108007568553951382) (lf 909817291058266148) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 81370840170516) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4765048839) (lf 3260681) (lf 7305712384087305895972) (lf 4765048839)) (node (lf 303139) (lf 136352529055796) (lf 990899677409542212) (lf 303139)) (node (lf 98531217821735768226848834) (lf 819747494782468136) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942181) (lf 738665112659066888) (lf 942181) (lf 942181))) (node (node (lf 10537246853) (lf 3359035) (lf 909818391442309158) (lf 10537246853)) (node (lf 101166412497032) (lf 9150287701274697891856) (lf 101166412497032) (lf 101166412497032)) (node (lf 7315529741) (lf 7822347324439237607470) (lf 7315529741) (lf 7315529741)) (node (lf 16040943819) (lf 9003001974662858768392) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004465171) (lf 3539297) (lf 13153894448) (lf 29139004465171)) (node (lf 33538930286629) (lf 9298140877041540218896) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410819158163) (lf 7896161336625625464904) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863572) (lf 9002893890470824935436) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 51131384569869) (lf 1008913528579162128) (lf 891813888269008952) (lf 51131384569869)) (node (lf 138001394393259) (lf 1135026961187029016) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407790235) (lf 12818645040) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852565098911132447113276) (lf 846758101054357524) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 77978150488493595035746308) (lf 974959) (lf 9002947938064399990804) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 878297595318222876) (lf 1098979471933669432) (lf 121506572181645)) (node (lf 16980091067) (lf 7895990175650529263644) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057693) (lf 945866978798223434) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 40134926082057) (lf 3522841) (lf 7453376408669798318116) (lf 40134926082057)) (node (lf 88859811120685952419553314) (lf 1135017070347386952) (lf 120959835799626) (lf 88859811120685952419553314)) (node (lf 44535120453641) (lf 7822347321140702724136) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 990866690986606600) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175854089) (lf 3211591) (lf 7231952432688632627242) (lf 26939175854089)) (node (lf 12617859212) (lf 8264925050528321617936) (lf 12617859212) (lf 12617859212)) (node (lf 8781650092566125297806) (lf 900822184887795764) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 6567779557548658819084) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838675991) (lf 3309941) (lf 14093533232) (lf 5838675991)) (node (lf 101717107957927) (lf 981877083783626776) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509879364) (lf 8265123247394833252438) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577650871) (lf 738671705970737172) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 8658067577) (lf 747687701318516772) (lf 1089541)) (node (lf 778263) (lf 837765199141748782) (lf 9002956967253887303740) (lf 778263)) (node (lf 565315) (lf 7822320292945868685340) (lf 565315) (lf 565315)) (node (lf 1135030266232520916) (lf 7231754255613330292744) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 1138699) (lf 3260709) (lf 990882085223497764) (lf 1138699)) (node (lf 31338833174565) (lf 1135030262339436640) (lf 14093746258) (lf 31338833174565)) (node (lf 1663051) (lf 9150593959243499175976) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 8117414143935113560072) (lf 1892455) (lf 1892455))) (node (node (lf 114908697043081) (lf 3440975) (lf 846774590507466800) (lf 114908697043081)) (node (lf 3288719401) (lf 9150404794865009737744) (lf 3288719401) (lf 3288719401)) (node (lf 114912858284177) (lf 1117009263874179124) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662547) (lf 801717702841729036) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330428900450345598984) (lf 3383707) (lf 9002839868166017318962) (lf 10330428900450345598984)) (node (lf 8120639543) (lf 109955995041816) (lf 8120639543) (lf 8120639543)) (node (lf 990909030104334484) (lf 74774039224328) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200461496) (lf 765693303735009300) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 11074117765) (lf 3227907) (lf 828752495148138532) (lf 11074117765)) (node (lf 6509830173) (lf 113262784528436) (lf 114362363281476) (lf 6509830173)) (node (lf 1026930679425286276) (lf 9298140883638609985564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12987084341976450695200) (lf 81372987424776) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 1155085) (lf 3506479) (lf 101166210285606) (lf 1155085)) (node (lf 57728186064937) (lf 1134986279256260624) (lf 57728186064937) (lf 57728186064937)) (node (lf 5436432397) (lf 9297978763947629002798) (lf 5436432397) (lf 5436432397)) (node (lf 66527500754985) (lf 114358336749576) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013707411) (lf 3391835) (lf 882808885621522480) (lf 12013707411)) (node (lf 1089971177395601554) (lf 9298086833846011674640) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 63228026216531) (lf 9298167919530025418806) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434528969722038816768052) (lf 9002839847275296391180) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14698111123) (lf 107212047810576) (lf 846777891995222072) (lf 14698111123)) (node (lf 16644513960) (lf 1008916274136809496) (lf 16644513960) (lf 16644513960)) (node (lf 51133398278219) (lf 105014367158308) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 6936777493816350752788) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13355786375) (lf 3244301) (lf 6936804524210208047140) (lf 13355786375)) (node (lf 1351843) (lf 954870335600754742) (lf 1098986069003436100) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 1008898681950601256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942187) (lf 7231871349203642138632) (lf 942187) (lf 942187))) (node (node (lf 1140973575) (lf 3244349) (lf 120957419880486) (lf 1140973575)) (node (lf 10994736881380318601250) (lf 6715371526736136437776) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7315628045) (lf 9298086850338686091310) (lf 7315628045) (lf 7315628045)) (node (lf 15772246187) (lf 6272559594774731063308) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 3309923) (lf 1098986069003108400) (lf 46732801155093)) (node (lf 64325255864357) (lf 756690501989793816) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929206034056162730178) (lf 9298113886230101524552) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 8117477196528920117260) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280076) (lf 1135014318145765392) (lf 8117477220718175928376) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 6420223628153316507676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 11946156082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 107762072190996) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1335429) (lf 2105591) (lf 9002956945263654748180) (lf 1335429)) (node (lf 8117288054694580748428) (lf 1008913529384468508) (lf 8117450201319434911804) (lf 8117288054694580748428)) (node (lf 1564859) (lf 837755296490618908) (lf 1564859) (lf 1564859)) (node (lf 8389369885) (lf 14093639762) (lf 8389369885) (lf 8389369885))) (node (node (lf 79791760605869320014209028) (lf 3440925) (lf 111061680865316) (lf 79791760605869320014209028)) (node (lf 96218610196615) (lf 963886881576763476) (lf 990902975944425546) (lf 96218610196615)) (node (lf 57729259970569) (lf 9298086847040151207976) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 801715507710803976) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398541) (lf 3457353) (lf 103365502009386) (lf 44533509398541)) (node (lf 26941189349391) (lf 837748699420852240) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465225) (lf 1135009369000722484) (lf 5436465225) (lf 5436465225)) (node (lf 1949904) (lf 7453223273088327909388) (lf 1949904) (lf 1949904))) (node (node (lf 12282159239) (lf 3424633) (lf 852016) (lf 12282159239)) (node (lf 100617327796375) (lf 95661001654296) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509764628) (lf 9150593986731289870426) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528306077753) (lf 7231862348601457147924) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630585349) (lf 1056889) (lf 91270471270436) (lf 4630585349)) (node (lf 1319063) (lf 954858789453594670) (lf 134153036005436) (lf 1319063)) (node (lf 1614019) (lf 9150485866255372320796) (lf 1614019) (lf 1614019)) (node (lf 1135030266232471708) (lf 76974940848136) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 5033385995) (lf 3211559) (lf 765703199339659302) (lf 5033385995)) (node (lf 26940786663433) (lf 756683904919994384) (lf 1098993765584797778) (lf 26940786663433)) (node (lf 7181393995) (lf 837765192095268910) (lf 7181393995) (lf 7181393995)) (node (lf 7047274535) (lf 7674728314962298044424) (lf 7047274535) (lf 7047274535))) (node (node (lf 936828446616682632) (lf 3162451) (lf 11945787440) (lf 936828446616682632)) (node (lf 1369121227842846736) (lf 9297996761853464100880) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101206729) (lf 1008926169741606964) (lf 15101206729) (lf 15101206729)) (node (lf 16846315731) (lf 9395634188) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946378251) (lf 3539327) (lf 882803390747803698) (lf 1946378251)) (node (lf 8120639541) (lf 123151745187864) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 828743701672427540) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 828743699055116308) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 909817289648767012) (lf 13221798021)) (node (lf 270353) (lf 117660831105076) (lf 8117513256112264724548) (lf 270353)) (node (lf 47834058006599) (lf 783718697629237288) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709890896033) (lf 9002677715489687502856) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1946296333) (lf 3162419) (lf 8117414160427787976742) (lf 1946296333)) (node (lf 101716168335525) (lf 6715317483540607893520) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315628107) (lf 9297996778346138517550) (lf 7315628107) (lf 7315628107)) (node (lf 13282128667113555558440) (lf 945830695518486536) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013756563) (lf 3293533) (lf 12616958000) (lf 12013756563)) (node (lf 31339638579221) (lf 9150539902853831098384) (lf 31339638579221) (lf 31339638579221)) (node (lf 102157552558725185994768402) (lf 9298113878533520130106) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641320661) (lf 846753702739410956) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8043618171440365453450) (lf 900827137522073616) (lf 7453367412465659838520) (lf 8043618171440365453450)) (node (lf 11584825526706189451290) (lf 1008919572671741976) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 104575551798932480008470554) (lf 105015708942384) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 70926889558125) (lf 6936804515414115024916) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355901063) (lf 3440913) (lf 828752498369429540) (lf 13355901063)) (node (lf 1351717) (lf 954870335869190202) (lf 114362497499206) (lf 1351717)) (node (lf 127008023109831) (lf 8264961092519480180776) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925349) (lf 9002758780282980319240) (lf 1925349) (lf 1925349))) (node (node (lf 5301985295) (lf 3408193) (lf 990883184735125542) (lf 5301985295)) (node (lf 11745452171) (lf 7822176171160722800656) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 9150539919346505515054) (lf 1695823) (lf 1695823)) (node (lf 1639378441399517284) (lf 6936642381429482881036) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 117108525670547) (lf 3228009) (lf 108858631045168) (lf 117108525670547)) (node (lf 64325524299797) (lf 900805692213133336) (lf 64325524299797) (lf 64325524299797)) (node (lf 8929206034056095482002) (lf 8265123239698251857992) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 936825695555420172) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386186389) (lf 10939170840) (lf 8117504242315940200504) (lf 103914386186389)) (node (lf 1548349) (lf 7822176177757792567324) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 14966784056) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 9002893894868871446548) (lf 139104664395965) (lf 139104664395965)))))) (node (node (node (node (node (lf 90117) (lf 1153060609204125884) (lf 7748542319452104507412) (lf 90117)) (node (lf 88521223348365) (lf 123156241842200) (lf 12348883000) (lf 88521223348365)) (node (lf 68723570860061) (lf 9297915703657241051164) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241869853) (lf 13154115652) (lf 6241869853) (lf 6241869853))) (node (node (lf 40133852209159) (lf 3277077) (lf 7453367401470543560740) (lf 40133852209159)) (node (lf 10773348927598900822020) (lf 963880284506996808) (lf 134153707094086) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 9297996775047603634216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 9002776794681489833992) (lf 1990887) (lf 1990887))) (node (node (lf 11745222795) (lf 3547567) (lf 909820588183650346) (lf 11745222795)) (node (lf 12684976293) (lf 9297915697060171284496) (lf 12684976293) (lf 12684976293)) (node (lf 131405666967755) (lf 9150566940944269787182) (lf 131405666967755) (lf 131405666967755)) (node (lf 1958123) (lf 8117234002149041668108) (lf 1958123) (lf 1958123))) (node (node (lf 116558232961156) (lf 3195245) (lf 111057654333488) (lf 116558232961156)) (node (lf 93091568007182266614972436) (lf 783718697226534936) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327135158341) (lf 8043744299713359953998) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 9396125708) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597575) (lf 2056431) (lf 990873288862040084) (lf 1597575)) (node (lf 270363) (lf 927833893154439208) (lf 111063291478076) (lf 270363)) (node (lf 8657510449) (lf 1116978477548339228) (lf 8657510449) (lf 8657510449)) (node (lf 139103053766869) (lf 852063) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 110512261177481) (lf 3408159) (lf 9002947946860493013028) (lf 110512261177481)) (node (lf 6715398561535624495238) (lf 1008923975214694486) (lf 13959495760) (lf 6715398561535624495238)) (node (lf 114912455614601) (lf 8043744278822639026216) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 7674674271766769500168) (lf 7852564549) (lf 7852564549))) (node (node (lf 82209907429036952849072140) (lf 3342667) (lf 120957688315946) (lf 82209907429036952849072140)) (node (lf 11142328842320922066958) (lf 981863889644191760) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53331750412305) (lf 1008916274136809524) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986913395) (lf 91268860657676) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301653) (lf 3219847) (lf 1098999263142838320) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 963865983540641816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117112149942421) (lf 738665112055087112) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710125199416) (lf 90169885884436) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 4630683653) (lf 2105593) (lf 6789167521225479897124) (lf 4630683653)) (node (lf 1826971) (lf 1116988376039227438) (lf 108864805060676) (lf 1826971)) (node (lf 5704851525) (lf 8265096193911231774748) (lf 5704851525) (lf 5704851525)) (node (lf 1843423) (lf 6124985639985762959368) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3162411) (lf 11140464678) (lf 13624254603)) (node (lf 31339370061861) (lf 900799095143333904) (lf 16375513192) (lf 31339370061861)) (node (lf 129207314768011) (lf 981880382318608430) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911047) (lf 108860778528776) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812111379) (lf 3424597) (lf 909828284765110320) (lf 1812111379)) (node (lf 92487031319405306755432466) (lf 8265042144118633463824) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 1135043453861691444) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 97865930522636) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6107389979) (lf 107212047581200) (lf 115460666966066) (lf 6107389979)) (node (lf 8120639513) (lf 900822184887795736) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 105014366699556) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 936830091722620948) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 90167201628196) (lf 4764803079)) (node (lf 15100813457) (lf 136347495333923) (lf 13154222148) (lf 15100813457)) (node (lf 56629748359175) (lf 8264925063722461151272) (lf 56629748359175) (lf 56629748359175)) (node (lf 1153045214564843680) (lf 7453223270889304653832) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 86321394720901) (lf 3424567) (lf 882796793678037030) (lf 86321394720901)) (node (lf 101166412513444) (lf 7895909104260166680592) (lf 101166412513444) (lf 101166412513444)) (node (lf 5436383245) (lf 8265042160611307880494) (lf 5436383245) (lf 5436383245)) (node (lf 7315742795) (lf 134149546344456) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944596496403) (lf 3473761) (lf 891820483057057840) (lf 15944596496403)) (node (lf 29140480991253) (lf 9298122862643030704144) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605092925651) (lf 7822347338732888768584) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664461525) (lf 8117450174931155845132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 33537050976269) (lf 963877532305375248) (lf 882806689282687032) (lf 33537050976269)) (node (lf 103916399648923) (lf 1117010363385823256) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 778288) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 828743702544842772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 90119) (lf 1056863) (lf 9002920916466635718676) (lf 90119)) (node (lf 121506840682637) (lf 783712100156727324) (lf 990893080339775544) (lf 121506840682637)) (node (lf 68723570810909) (lf 7379481341585722294300) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555767837) (lf 945864779774967878) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 22541666230281) (lf 3408153) (lf 882795693897973796) (lf 22541666230281)) (node (lf 1368103) (lf 1008916274136809539) (lf 114362765934666) (lf 1368103)) (node (lf 57729259987013) (lf 8265042157312772997160) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 882780298319101960) (lf 1925283) (lf 1925283))) (node (node (lf 13892968591) (lf 3293509) (lf 93465468076074) (lf 13892968591)) (node (lf 103365502861452) (lf 7822203192758487072784) (lf 103365502861452) (lf 103365502861452)) (node (lf 131405666967695) (lf 9298276001523035996206) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943823) (lf 6125057699778824273932) (lf 16040943823) (lf 16040943823))) (node (node (lf 1677910035) (lf 3178869) (lf 990906273405468720) (lf 1677910035)) (node (lf 11437233557518980268054) (lf 927833887449874456) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 51132995510293) (lf 8265123246295321624660) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 76973062553612) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335443) (lf 1958079) (lf 1098959680724336660) (lf 1335443)) (node (lf 221207) (lf 1134999476013858856) (lf 114361826410556) (lf 221207)) (node (lf 1441222253529661472) (lf 8264979100320919928860) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 123709890928797) (lf 6051162634893771505672) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 900812293645844612) (lf 3178789) (lf 11006738468) (lf 900812293645844612)) (node (lf 8486322024707295297670) (lf 1135026965952036954) (lf 114356457898064) (lf 8486322024707295297670)) (node (lf 110514207752328) (lf 8265123222106065813544) (lf 110514207752328) (lf 110514207752328)) (node (lf 16443547813) (lf 828737105475076104) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059469) (lf 3490125) (lf 990885383489945642) (lf 114908697059469)) (node (lf 1071961176664260774) (lf 7379517363785671557136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750363153) (lf 1117005965339246644) (lf 53331750363153) (lf 53331750363153)) (node (lf 7718199347) (lf 93467883945996) (lf 7718199347) (lf 7718199347))) (node (node (lf 10330320810210796666888) (lf 3506557) (lf 6936804531906789441586) (lf 10330320810210796666888)) (node (lf 66524279136309) (lf 1135002771930857496) (lf 66524279136309) (lf 66524279136309)) (node (lf 134705007206549) (lf 945830694914506760) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284664) (lf 747678905225494548) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 8117333094534983532580) (lf 11074084997)) (node (lf 2214830105) (lf 100066497314868) (lf 8117477227315245695044) (lf 2214830105)) (node (lf 125908377182341) (lf 9150548916650155622428) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843297) (lf 6789068426640514777096) (lf 1843297) (lf 1843297))) (node (node (lf 13624369291) (lf 3326251) (lf 6789203551122010554406) (lf 13624369291)) (node (lf 57728185999397) (lf 981863889643962384) (lf 134148204101736) (lf 57728185999397)) (node (lf 1053962173196812426) (lf 7379517380278345973806) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15503777959) (lf 909801898499457032) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570453523) (lf 3473751) (lf 101162049536048) (lf 5570453523)) (node (lf 133603213598867) (lf 7896134284241535614992) (lf 133603213598867) (lf 133603213598867)) (node (lf 63228026200147) (lf 8265105215404137693238) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528305913909) (lf 8117396131735627300876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12550643867) (lf 783705504496336912) (lf 7305757431078695960632) (lf 12550643867)) (node (lf 16644513974) (lf 927851479636181016) (lf 16644513974) (lf 16644513974)) (node (lf 1108007568553853078) (lf 945846088077295652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315707) (lf 81371108605972) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 7453286336677250744356) (lf 9597689991)) (node (lf 319523) (lf 138549404860468) (lf 9003002007648207601732) (lf 319523)) (node (lf 98530627489893313900199942) (lf 900812289283096616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876647) (lf 738665112927502344) (lf 876647) (lf 876647))) (node (node (lf 702640716170477700) (lf 3391803) (lf 9002920926362240368678) (lf 702640716170477700)) (node (lf 1400875) (lf 9297861653864642740240) (lf 1400875) (lf 1400875)) (node (lf 7315628101) (lf 8043708253324154880046) (lf 7315628101) (lf 7315628101)) (node (lf 16040943787) (lf 74774039298056) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004497941) (lf 3162467) (lf 990899676335603760) (lf 29139004497941)) (node (lf 33538930286613) (lf 9150593946049359642640) (lf 33538930286613) (lf 33538930286613)) (node (lf 133605361377491) (lf 8043735289215570313288) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117027414004498644) (lf 108861046964236) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 85835946946058649289785356) (lf 1116982327450206224) (lf 9002902921859335503928) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 1117015860944044056) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 14966128688) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 9002857866071852417044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1106053) (lf 974943) (lf 115458653700116) (lf 1106053)) (node (lf 121508719730837) (lf 89620667072540) (lf 7453367414664683094076) (lf 121508719730837)) (node (lf 139100906021021) (lf 8264925057125391384604) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389369941) (lf 13556768842) (lf 8389369941) (lf 8389369941))) (node (node (lf 79791760605864921497911300) (lf 3244315) (lf 108862657576996) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 954876383787122766) (lf 13556842570) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 8043708250025619996712) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 74773770403848) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898505) (lf 3260743) (lf 101166478721066) (lf 44531361898505)) (node (lf 12617810060) (lf 9150368766067990708240) (lf 12617810060) (lf 12617810060)) (node (lf 8781650092566125265038) (lf 954865381221548084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 6789140486433576091660) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838921751) (lf 3252619) (lf 115455969345584) (lf 5838921751)) (node (lf 101717107957911) (lf 1008898681950502936) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544200348022960848916) (lf 9150593984532266614870) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9150697582724241866934) (lf 6567779561946705330196) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 872488965) (lf 8658067553) (lf 6789149506826970382372) (lf 872488965)) (node (lf 778255) (lf 900827139535339566) (lf 120958896275516) (lf 778255)) (node (lf 581699) (lf 7896107269240841109532) (lf 581699) (lf 581699)) (node (lf 1008927827197329564) (lf 7305541231908302716936) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 2885787659) (lf 3309861) (lf 9003001990056021557284) (lf 2885787659)) (node (lf 22542605918217) (lf 1135030264486920288) (lf 134154512400466) (lf 22542605918217)) (node (lf 6107553867) (lf 9298167911833444024360) (lf 6107553867) (lf 6107553867)) (node (lf 7449944167) (lf 846751503984590856) (lf 7449944167) (lf 7449944167))) (node (node (lf 114909770817677) (lf 3457359) (lf 882803388063301680) (lf 114909770817677)) (node (lf 26941189333009) (lf 9297978747454954586128) (lf 26941189333009) (lf 26941189333009)) (node (lf 15101206735) (lf 1135023662652096564) (lf 15101206735) (lf 15101206735)) (node (lf 16443662515) (lf 828739301008605196) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428900450345582600) (lf 3408255) (lf 103366038880306) (lf 10330428900450345582600)) (node (lf 66524279136281) (lf 113254932578328) (lf 66524279136281) (lf 66524279136281)) (node (lf 1098999269653364884) (lf 9396019212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056315) (lf 93468420816916) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 846766893926055972) (lf 13221601413)) (node (lf 2214797329) (lf 116553870114851) (lf 8117504248913009967172) (lf 2214797329)) (node (lf 8412670170696942895236) (lf 9150593952646429409308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106390194929471084095471648) (lf 8117233999950018412552) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 1140957195) (lf 3522863) (lf 828753597881057318) (lf 1140957195)) (node (lf 57727649128457) (lf 6198808649475800924176) (lf 57727649128457) (lf 57727649128457)) (node (lf 6241738821) (lf 7822257252446690033710) (lf 6241738821) (lf 6241738821)) (node (lf 66527500738633) (lf 936823496532164616) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 3473755) (lf 891816085010481200) (lf 14161191059)) (node (lf 1089973376418857106) (lf 7896161305839299887120) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 50033618214931) (lf 8265042167208377647162) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676543674628493180980) (lf 7231970430594467725324) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550627467) (lf 819744752043212816) (lf 846777892263657528) (lf 12550627467)) (node (lf 1531963) (lf 1117002666804314136) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 882796792805621798) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 7231925398996240449556) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3293453) (lf 7453313358275015016484) (lf 11208351879)) (node (lf 1368227) (lf 1008906383028650038) (lf 111063962566726) (lf 1368227)) (node (lf 118211393167559) (lf 1116985074618105896) (lf 118211393167559) (lf 118211393167559)) (node (lf 942115) (lf 91268592222216) (lf 942115) (lf 942115))) (node (node (lf 3154255887) (lf 3277117) (lf 11140923430) (lf 3154255887)) (node (lf 10994736874783047434250) (lf 6862945479326081286160) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12249124504285802479684) (lf 7896161322331974303790) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1126030764498567338) (lf 666609713886167052) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 46732801187861) (lf 3342691) (lf 945864778902454320) (lf 46732801187861)) (node (lf 64325255864341) (lf 783712100156669976) (lf 64325255864341) (lf 64325255864341)) (node (lf 8043744303020015894674) (lf 8043744296414825070664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147507) (lf 909804097791148044) (lf 8121147507) (lf 8121147507))) (node (node (lf 85837127663780156267462668) (lf 92369915805720) (lf 909828287046959160) (lf 85837127663780156267462668)) (node (lf 9224227824150620029082) (lf 756690502795198492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 882806688410271800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 8117450179329202356244) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1597573) (lf 2105583) (lf 120956211920916) (lf 1597573)) (node (lf 8117414157133615939732) (lf 783718705078321192) (lf 882808888305942588) (lf 8117414157133615939732)) (node (lf 1564855) (lf 900805692213329948) (lf 1564855) (lf 1564855)) (node (lf 105181121531399715726983196) (lf 990907373118521426) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 92918464454791) (lf 3473693) (lf 8117477209723059650596) (lf 92918464454791)) (node (lf 127005338443943) (lf 981901280086278228) (lf 111057923014730) (lf 127005338443943)) (node (lf 57729796874249) (lf 8043735271623384268840) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 9002812823478508863496) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398537) (lf 3539273) (lf 8117414162626811232298) (lf 44533509398537)) (node (lf 61026049810471) (lf 900799095143563280) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223439) (lf 927851479636181044) (lf 6510223439) (lf 6510223439)) (node (lf 17181819088) (lf 90169349013516) (lf 17181819088) (lf 17181819088))) (node (node (lf 14429642887) (lf 3449251) (lf 884784) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 837765192095219736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330785989) (lf 9298167939321234718810) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950943288) (lf 7305649324896429572116) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409392645) (lf 1056865) (lf 8117315080136474017828) (lf 1409392645)) (node (lf 1319055) (lf 963877534318641198) (lf 990895279094595644) (lf 1319055)) (node (lf 1630403) (lf 9298059818845317169180) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 8117197971152999383048) (lf 794719) (lf 794719))) (node (node (lf 5033517067) (lf 3227943) (lf 801731996492890150) (lf 5033517067)) (node (lf 57727649128487) (lf 783705503086870544) (lf 14764802140) (lf 57727649128487)) (node (lf 6107521035) (lf 900815587817979950) (lf 6107521035) (lf 6107521035)) (node (lf 7449927751) (lf 107761266884616) (lf 7449927751) (lf 7449927751))) (node (node (lf 936836693155233932) (lf 3195219) (lf 1098976173398310960) (lf 936836693155233932)) (node (lf 1466419) (lf 7600959357463881646096) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 1117012562409111604) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846315699) (lf 990868890009862156) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959660571) (lf 10939293748) (lf 9002893911361545863218) (lf 3959660571)) (node (lf 31339638497305) (lf 136347495333912) (lf 31339638497305) (lf 31339638497305)) (node (lf 12618104422856248672326) (lf 891794096455729172) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615675) (lf 846758097833033748) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 7231862348606289805445) (lf 3326211) (lf 936838887815643172) (lf 7231862348606289805445)) (node (lf 6509830161) (lf 119857706909748) (lf 945863680867319876) (lf 6509830161)) (node (lf 56630151028807) (lf 7379481348182792060968) (lf 56630151028807) (lf 56630151028807)) (node (lf 1153045214564942032) (lf 6125057697579801018376) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1946263557) (lf 3309875) (lf 846767996659007526) (lf 1946263557)) (node (lf 92919941079177) (lf 6862891436130552741904) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241738765) (lf 7600959373956556062766) (lf 6241738765) (lf 6241738765)) (node (lf 108807751456828358694338600) (lf 945830695786921992) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161240211) (lf 3318163) (lf 990895278289027120) (lf 14161240211)) (node (lf 64325255864371) (lf 9298113855443775946768) (lf 64325255864371) (lf 64325255864371)) (node (lf 102158438002440724053245970) (lf 8265105217603160948794) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 846753703007846412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286173) (lf 927831143100301328) (lf 7674728341350577111096) (lf 1286173)) (node (lf 11585104750433446281258) (lf 1117005965339246616) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 104576584825608357357961242) (lf 107764957872176) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 7231952420594004721684) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13356032135) (lf 3457297) (lf 828752498637864996) (lf 13356032135)) (node (lf 10773132748219717271556) (lf 927851487487967304) (lf 115462009143366) (lf 10773132748219717271556)) (node (lf 118211393151111) (lf 9150404808059149271080) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990885) (lf 765686706665242632) (lf 1990885) (lf 1990885))) (node (node (lf 9731956875) (lf 3440961) (lf 91266713714726) (lf 9731956875)) (node (lf 15772016811) (lf 7895963147455695224848) (lf 15772016811) (lf 15772016811)) (node (lf 100948774286038799349235726) (lf 9298113871936450363438) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 3260777) (lf 1098987168514752560) (lf 117108525670533)) (node (lf 64324987297813) (lf 981870486713761816) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 9298140907827865796680) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 115458116829196) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572230805) (lf 13086654488) (lf 936849884811231288) (lf 121506572230805)) (node (lf 4094124085) (lf 7895963154052764991516) (lf 4094124085) (lf 4094124085)) (node (lf 53332555816989) (lf 12617244732) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975708) (lf 7453376399873705295892) (lf 1153060609606975708) (lf 1153060609606975708)))))) (node (node (node (node (node (lf 155653) (lf 1056891) (lf 111060607123476) (lf 155653)) (node (lf 103914654638229) (lf 123158389325848) (lf 12348915768) (lf 103914654638229)) (node (lf 4094074909) (lf 783712100559470620) (lf 4094074909) (lf 4094074909)) (node (lf 68725718605853) (lf 990899676537126980) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 13745036271621) (lf 3293461) (lf 7748515306650433257508) (lf 13745036271621)) (node (lf 11342749829) (lf 981894683016511560) (lf 990900776921169990) (lf 11342749829)) (node (lf 8486466157489704943750) (lf 7600959370658021179432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892547) (lf 801715503818473480) (lf 1892547) (lf 1892547))) (node (node (lf 13892706443) (lf 3178821) (lf 936842186350526506) (lf 13892706443)) (node (lf 11476967565) (lf 783705503489703952) (lf 11476967565) (lf 11476967565)) (node (lf 114912858300559) (lf 9298140893534214635566) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958119) (lf 666609717644263436) (lf 1958119) (lf 1958119))) (node (node (lf 954848892909928580) (lf 3244397) (lf 111057922768944) (lf 954848892909928580)) (node (lf 93091568025198314593222676) (lf 92362466721816) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 8265105228598277226574) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 134149814779916) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204363) (lf 2023663) (lf 990873289130475540) (lf 1204363)) (node (lf 270359) (lf 954870334661230632) (lf 8117477222917199183932) (lf 270359)) (node (lf 1441184869865881632) (lf 1134992876326256668) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 121510733455517) (lf 884831) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 756683911430455428) (lf 3440927) (lf 8117513238520078680100) (lf 756683911430455428)) (node (lf 8486322024707362447522) (lf 1008923977362178134) (lf 13959528528) (lf 8486322024707362447522)) (node (lf 114912455598217) (lf 8265105207707556298792) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 101164197019656) (lf 7852564517) (lf 7852564517))) (node (node (lf 82209907429036952849072136) (lf 3375437) (lf 11409358890) (lf 82209907429036952849072136)) (node (lf 96218744414351) (lf 1008885487811067920) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223433) (lf 1117002666804314164) (lf 6510223433) (lf 6510223433)) (node (lf 7852679251) (lf 747674510937079820) (lf 7852679251) (lf 7852679251))) (node (node (lf 18143619751945) (lf 3375485) (lf 7248609328) (lf 18143619751945)) (node (lf 1515577) (lf 981880382318559256) (lf 1515577) (lf 1515577)) (node (lf 134704470319253) (lf 74773166424072) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554745) (lf 8117306064141126238228) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4630814725) (lf 17249018081) (lf 7305676355290286866468) (lf 4630814725)) (node (lf 1237135) (lf 1116999921649516590) (lf 8117459212916736180292) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 9150539909450900865052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827035) (lf 6272559592575707807752) (lf 1827035) (lf 1827035))) (node (node (lf 11476787339) (lf 3195179) (lf 91266444820518) (lf 11476787339)) (node (lf 26940786647049) (lf 927820693310210064) (lf 16375513196) (lf 26940786647049)) (node (lf 1053962173398212802) (lf 1008901980485484590) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911015) (lf 8117459179931387346952) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422724115) (lf 3539285) (lf 936849882931986480) (lf 3422724115)) (node (lf 102816619585683) (lf 9150485859658302554128) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033618231379) (lf 7896107283534492270646) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867109) (lf 7231952416195958210572) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 85232590957988797898440714) (lf 878287698908119056) (lf 11946229810) (lf 85232590957988797898440714)) (node (lf 66524279021593) (lf 1008908577555300376) (lf 66524279021593) (lf 66524279021593)) (node (lf 1108007568553951430) (lf 122606552743972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599003) (lf 9932505108) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2617368583) (lf 3211529) (lf 1098968476816900132) (lf 2617368583)) (node (lf 123156108116112) (lf 136350381572148) (lf 134153572876356) (lf 123156108116112)) (node (lf 47834057990151) (lf 9150368779262130241576) (lf 47834057990151) (lf 47834057990151)) (node (lf 843877) (lf 90169080578056) (lf 843877) (lf 843877))) (node (node (lf 9731940485) (lf 3506487) (lf 108862791794726) (lf 9731940485)) (node (lf 92919873962120) (lf 8043483056850111528976) (lf 92919873962120) (lf 92919873962120)) (node (lf 7315628113) (lf 9150485876150976970798) (lf 7315628113) (lf 7315628113)) (node (lf 7315742763) (lf 990866691792273416) (lf 7315742763) (lf 7315742763))) (node (node (lf 29138736029715) (lf 3490145) (lf 909834881834975280) (lf 29138736029715)) (node (lf 64324987412517) (lf 8265123208911926280208) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211795902611) (lf 8265069196502723313736) (lf 118211795902611) (lf 118211795902611)) (node (lf 9298276040563618513108) (lf 882782499758440460) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 51129237020685) (lf 981891930814890000) (lf 9002893914660080746552) (lf 51129237020685)) (node (lf 138001394393267) (lf 1008926169741606936) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733373595) (lf 120959097602096) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 9002839851673342902292) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 155655) (lf 1007735) (lf 114359142055956) (lf 155655)) (node (lf 121508719763613) (lf 783715955829489692) (lf 101162318364728) (lf 121508719763613)) (node (lf 11658900734477227950108) (lf 7600842270470639566876) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8389402717) (lf 13288333382) (lf 8389402717) (lf 8389402717))) (node (node (lf 40133852274697) (lf 3424537) (lf 882795694166409252) (lf 40133852274697)) (node (lf 30239724216359) (lf 1008916280780783688) (lf 936859780415881290) (lf 30239724216359)) (node (lf 40136939708425) (lf 9150485872852442087464) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 936823494652854280) (lf 1990851) (lf 1990851))) (node (node (lf 7600842263877932630150) (lf 3342661) (lf 93465736511530) (lf 7600842263877932630150)) (node (lf 12617859236) (lf 7895990169053459496976) (lf 12617859236) (lf 12617859236)) (node (lf 131405532717255) (lf 900819985864507444) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 6272631652368769122316) (lf 16040943791) (lf 16040943791))) (node (node (lf 1677910023) (lf 3195253) (lf 114356189265968) (lf 1677910023)) (node (lf 11437512781245968695318) (lf 954855485616750616) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 64327672045589) (lf 9298140914424935563348) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 1098955282677858316) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 9445859000902036996286) (lf 1098959680724369428) (lf 1597587)) (node (lf 221199) (lf 95668450787374) (lf 115461338054716) (lf 221199)) (node (lf 1441222253261226016) (lf 9297996768450533867548) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 139103322218653) (lf 6789032397843495747592) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 900812294115631238) (lf 3195173) (lf 134151425392676) (lf 900812294115631238)) (node (lf 1384489) (lf 1117015863829921888) (lf 120960372670546) (lf 1384489)) (node (lf 114362699792520) (lf 9150566937645734903848) (lf 114362699792520) (lf 114362699792520)) (node (lf 15369543845) (lf 9002839845076273135624) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059465) (lf 3359055) (lf 93465736970282) (lf 114908697059465)) (node (lf 1071961176664260750) (lf 7822239221555506102288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709085573321) (lf 1135020364117164084) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577896691) (lf 765688909446594572) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428900450345598996) (lf 3539325) (lf 101167015591986) (lf 10330428900450345598996)) (node (lf 3825655849) (lf 100059182432280) (lf 3825655849) (lf 3825655849)) (node (lf 134704470204565) (lf 9127583752) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708437688) (lf 91269397528596) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 9002776810074652622884) (lf 13221568645)) (node (lf 2214830097) (lf 102265520603188) (lf 909834884116725828) (lf 2214830097)) (node (lf 1026937276696404162) (lf 9298122869240100470812) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 12987084341976450695248) (lf 6936642379230459625480) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 13624500363) (lf 3359023) (lf 6936804525309719674918) (lf 13624500363)) (node (lf 57727112224777) (lf 1008885487810838544) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436432453) (lf 7822239238048180518958) (lf 5436432453) (lf 5436432453)) (node (lf 1108016365720617126) (lf 909801898767892488) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10134659219) (lf 3490135) (lf 101162317971504) (lf 10134659219)) (node (lf 837769598262853778) (lf 8265069165716397735952) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 50033483997203) (lf 8265123229802647207990) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727329169461) (lf 828739304229896204) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14698127515) (lf 878297594512916496) (lf 7453331383668640809016) (lf 14698127515)) (node (lf 136351858475176) (lf 954873077803057176) (lf 136351858475176) (lf 136351858475176)) (node (lf 9076798001593970114710) (lf 11006631972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 1098959680723877908) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 7674647265562168016932) (lf 10134560903)) (node (lf 352291) (lf 138551552344116) (lf 107759388131396) (lf 352291)) (node (lf 98531217785703672605851654) (lf 954855485616848936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 9002749773083725561864) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3522875) (lf 936839989206581286) (lf 1171471)) (node (lf 58827831894059) (lf 6420223621556246741008) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241689613) (lf 8265069182209072152622) (lf 6241689613) (lf 6241689613)) (node (lf 16846250187) (lf 1098953083654602760) (lf 16846250187) (lf 16846250187))) (node (node (lf 46731190542357) (lf 3195235) (lf 107759119401008) (lf 46731190542357)) (node (lf 64325524332597) (lf 9298167898639304491024) (lf 64325524332597) (lf 64325524332597)) (node (lf 120410953375891) (lf 8265096218100487585864) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980628) (lf 7674755338759085572108) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127537679366701088780) (lf 1116999919636250640) (lf 7674755362948341383224) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 1135030259721961496) (lf 138001260109995) (lf 138001260109995)) (node (lf 8191345281055680184474) (lf 134153237332016) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 7453367392674450538516) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1138821) (lf 14093889000144529899614) (lf 8117513229723985657876) (lf 1138821)) (node (lf 121508719730829) (lf 900827138327379996) (lf 7748515319844572790844) (lf 121508719730829)) (node (lf 16980091037) (lf 9150368772665060474908) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 990902975072010314) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605869319544422404) (lf 3375389) (lf 891802893421166628) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 1008919577168183374) (lf 13556875338) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 8265069178910537269288) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 74774038839304) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175837705) (lf 3293511) (lf 828755796904312874) (lf 26939175837705)) (node (lf 1433647) (lf 9297942718657935556624) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 1008908577555300404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181819088) (lf 6936714439023520940044) (lf 17181819088) (lf 17181819088))) (node (node (lf 12282159251) (lf 3277175) (lf 1098993765584617520) (lf 12282159251)) (node (lf 101717107859607) (lf 1116985074618007576) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509879316) (lf 9298167937122211463254) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 6789140490831622602772) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409359877) (lf 1056893) (lf 6936723459416915230756) (lf 1409359877)) (node (lf 10551960966120767406094) (lf 927837191689322542) (lf 12617318460) (lf 10551960966120767406094)) (node (lf 614467) (lf 8043681221830785957916) (lf 614467) (lf 614467)) (node (lf 1135030266232520860) (lf 7453115184498247565320) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 5033271307) (lf 3326245) (lf 90167202086948) (lf 5033271307)) (node (lf 57727112241189) (lf 1135043458626453624) (lf 9003002015344788996178) (lf 57727112241189)) (node (lf 7181295691) (lf 9298275998224501112872) (lf 7181295691) (lf 7181295691)) (node (lf 7986815079) (lf 9002857859474782650376) (lf 7986815079) (lf 7986815079))) (node (node (lf 114909770817673) (lf 3490127) (lf 891810587452260400) (lf 114909770817673)) (node (lf 3288719377) (lf 7896044212248988041232) (lf 3288719377) (lf 3288719377)) (node (lf 123709085573265) (lf 1008923970718318644) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880275) (lf 846753699786522636) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 3473791) (lf 9002857882564526833714) (lf 1269787)) (node (lf 3825639465) (lf 116553870114840) (lf 3825639465) (lf 3825639465)) (node (lf 1098995421161226388) (lf 738671709124853780) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615731) (lf 765693307761541140) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 882795691481890852) (lf 11074183301)) (node (lf 270361) (lf 116561319460916) (lf 936856481880997956) (lf 270361)) (node (lf 1026937276495052932) (lf 9298167905236374257692) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12987084341976450596896) (lf 666607518621007880) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 1946263563) (lf 3211569) (lf 9002839861568947552294) (lf 1946263563)) (node (lf 57728185999369) (lf 6420169578360718196752) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315480645) (lf 8043618181331607306286) (lf 7315480645) (lf 7315480645)) (node (lf 66527500509225) (lf 9002947931467330224136) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013723795) (lf 3490139) (lf 909830483788398640) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 8043735258429244735504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 63227757748243) (lf 9298059835337991585850) (lf 63227757748243) (lf 63227757748243)) (node (lf 112434676557187076642734132) (lf 7453331359479384997900) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14698111115) (lf 837759150552727568) (lf 9002857885863061717048) (lf 14698111115)) (node (lf 33539064487979) (lf 1135017065582231576) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 11140849702) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732084845) (lf 7305712375291212873748) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13355835527) (lf 3375377) (lf 101166076067876) (lf 13355835527)) (node (lf 1400995) (lf 1008913531129298998) (lf 8117477228414757322822) (lf 1400995)) (node (lf 127008023060679) (lf 1134999473396023336) (lf 127008023060679) (lf 127008023060679)) (node (lf 106994141370981130044981282) (lf 747672311913824264) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5301739535) (lf 3350935) (lf 11140956198) (lf 5301739535)) (node (lf 10994736881380117200906) (lf 7379454313390888255504) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249052440094292082700) (lf 8043735274921919152174) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8389501035) (lf 6567707499954620760076) (lf 8389501035) (lf 8389501035))) (node (node (lf 83418980840614172431630340) (lf 3178857) (lf 13288128560) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 85765396856856) (lf 33538661720085) (lf 33538661720085)) (node (lf 8929188018558074372242) (lf 8265105225299742343240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147495) (lf 9002920912068589207564) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736230924) (lf 95668450738200) (lf 9002920936257845018680) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 7379454319987958022172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 12819300408) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 882786897804951572) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1138823) (lf 2105567) (lf 9932963860) (lf 1138823)) (node (lf 8117414157133615939724) (lf 92369915904040) (lf 9002893916859104002108) (lf 8117414157133615939724)) (node (lf 1564847) (lf 927827290380206108) (lf 1564847) (lf 1564847)) (node (lf 123709890978005) (lf 115455701016658) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 110512261111943) (lf 3490077) (lf 909817291662245924) (lf 110512261111943)) (node (lf 100616656707719) (lf 1008922877850550356) (lf 1098989367538319434) (lf 100616656707719)) (node (lf 12101532530700077006856) (lf 8265096200508301541416) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7852630117) (lf 6936804508817045258248) (lf 7852630117) (lf 7852630117))) (node (node (lf 82208726765350394861289480) (lf 3162443) (lf 846770195682263082) (lf 82208726765350394861289480)) (node (lf 11142049619144025096206) (lf 927820693310439440) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 5436465169) (lf 954873077803057204) (lf 5436465169) (lf 5436465169)) (node (lf 17181819088) (lf 738667311682322444) (lf 17181819088) (lf 17181819088))) (node (node (lf 14429905047) (lf 3506553) (lf 16375513136) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 900815587817930776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206611) (lf 9298276025712291807322) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515448) (lf 7453223277486374420500) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 2483134469) (lf 17249050873) (lf 747687705076613156) (lf 2483134469)) (node (lf 1269911) (lf 981880387217866798) (lf 990895279363031100) (lf 1269911)) (node (lf 1663171) (lf 8265069172313467502620) (lf 1663171) (lf 1663171)) (node (lf 778331) (lf 630578721601978376) (lf 778331) (lf 778331))) (node (node (lf 9597722763) (lf 3309863) (lf 828753594659766310) (lf 9597722763)) (node (lf 31338833174537) (lf 79168327057424) (lf 14764834908) (lf 31338833174537)) (node (lf 58829979607051) (lf 927837185984856110) (lf 58829979607051) (lf 58829979607051)) (node (lf 7986798663) (lf 8117450172732132589576) (lf 7986798663) (lf 7986798663))) (node (node (lf 936836693155233928) (lf 3277139) (lf 846777889042399280) (lf 936836693155233928)) (node (lf 32439284441139) (lf 7822320286348798918672) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027399313) (lf 1135026961187029044) (lf 14027399313) (lf 14027399313)) (node (lf 16309182643) (lf 76972793659404) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107144219) (lf 109964249595939) (lf 108863597101106) (lf 6107144219)) (node (lf 66524279119897) (lf 138546787024920) (lf 66524279119897) (lf 66524279119897)) (node (lf 12618104422856248672278) (lf 909808494965243924) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332411) (lf 882786895388868628) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1105927) (lf 3350935) (lf 11006246948) (lf 1105927)) (node (lf 794657) (lf 119859854393396) (lf 9002956971651933814852) (lf 794657)) (node (lf 43435608825863) (lf 7600842277067709333544) (lf 43435608825863) (lf 43435608825863)) (node (lf 1013431976714698912) (lf 738665108900970504) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9887580933094851559428) (lf 3326259) (lf 7453367402570055188518) (lf 9887580933094851559428)) (node (lf 101716168335497) (lf 7379400270195359711248) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315480589) (lf 7822320302841473335342) (lf 7315480589) (lf 7315480589)) (node (lf 13282196222757367775272) (lf 120955406614536) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14161436819) (lf 3375457) (lf 103361072824368) (lf 14161436819)) (node (lf 33538661834789) (lf 8043744265628499492880) (lf 33538661834789) (lf 33538661834789)) (node (lf 102158438020455122562727954) (lf 9150593969139103825978) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 7453367388276404027404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944730714125) (lf 927848735286345744) (lf 107764488110136) (lf 15944730714125)) (node (lf 11585104750433446281242) (lf 1008922871206674456) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 104576584825608357357895706) (lf 107758515421232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 7453313349478921994260) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7305658333200028598407) (lf 3490065) (lf 9002839860469435924516) (lf 7305658333200028598407)) (node (lf 10773348927599102173218) (lf 954873077803057187) (lf 120959567364166) (lf 10773348927599102173218)) (node (lf 8486466157489772093634) (lf 7379535391378320605224) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876163) (lf 93467615510536) (lf 1876163) (lf 1876163))) (node (node (lf 9731956871) (lf 3473729) (lf 846770192460939306) (lf 9731956871)) (node (lf 12550758539) (lf 8043537100045640073232) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 8265105211006091182126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960527) (lf 7305577262904345001996) (lf 7449960527) (lf 7449960527))) (node (node (lf 85771907383428) (lf 3309929) (lf 936859778536783920) (lf 85771907383428)) (node (lf 93089501971846011145191444) (lf 1008892084880637976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 51132995625029) (lf 9150593976835685220424) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 945832894541742092) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386186381) (lf 109964249595928) (lf 115461069619256) (lf 103914386186381)) (node (lf 4094124061) (lf 8043537106642709839900) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 891820484734795844) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606975676) (lf 108861583835156) (lf 1153060609606975676) (lf 1153060609606975676)))))) (node (node (node (node (node (lf 286725) (lf 1056887) (lf 8117477200926966628372) (lf 286725)) (node (lf 121506840682645) (lf 136352529055768) (lf 134152767569976) (lf 121506840682645)) (node (lf 8389107765) (lf 6715398554930970476572) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 107759119622212) (lf 6510321749) (lf 6510321749))) (node (node (lf 22541129293829) (lf 3326229) (lf 107763145932836) (lf 22541129293829)) (node (lf 15369314469) (lf 1008916274136809507) (lf 9003002008747719229510) (lf 15369314469)) (node (lf 1646665) (lf 7822320299542938452008) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 828737101985349640) (lf 1892515) (lf 1892515))) (node (node (lf 11745222791) (lf 3195205) (lf 11408900138) (lf 11745222791)) (node (lf 12684976269) (lf 7379481334988652527632) (lf 12684976269) (lf 12684976269)) (node (lf 131405666967751) (lf 9150593962542034059310) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958095) (lf 666609717912698892) (lf 1958095) (lf 1958095))) (node (node (lf 116558702747780) (lf 3285391) (lf 1098989367538040880) (lf 116558702747780)) (node (lf 1499191) (lf 819747494782369816) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 9150593980134220103758) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 990868890815528972) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335435) (lf 2023615) (lf 9003001981259928535060) (lf 1335435)) (node (lf 270351) (lf 1008898686447255592) (lf 909830486070214716) (lf 270351)) (node (lf 1441222253529727024) (lf 8264961085922410414108) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 139103053766813) (lf 16375513183) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 900799099506311300) (lf 3473695) (lf 120957285662756) (lf 900799099506311300)) (node (lf 8486285992611741450374) (lf 1008926176385433690) (lf 134154378182736) (lf 8486285992611741450374)) (node (lf 114362699792580) (lf 9150548923247225389096) (lf 114362699792580) (lf 114362699792580)) (node (lf 6778560549) (lf 8117396129536604045320) (lf 6778560549) (lf 6778560549))) (node (node (lf 82209907429036952849055752) (lf 3391821) (lf 11409391658) (lf 82209907429036952849055752)) (node (lf 131403384971431) (lf 1116971880478572560) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436416017) (lf 1135017065582231604) (lf 5436416017) (lf 5436416017)) (node (lf 7852679219) (lf 747674511205515276) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 3391869) (lf 134148204068912) (lf 31337759285257)) (node (lf 3825655861) (lf 1008901980485435416) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206597) (lf 882780300131205128) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303956283577) (lf 738671709997269012) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 9463472261) (lf 2105569) (lf 7453250307880231714852) (lf 9463472261)) (node (lf 8191210140627507527822) (lf 1135002774548742190) (lf 7674755369545411149892) (lf 8191210140627507527822)) (node (lf 125908377215173) (lf 9298113862040845713436) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827031) (lf 666607514862911496) (lf 1827031) (lf 1827031))) (node (node (lf 13624270987) (lf 3244331) (lf 91266713255974) (lf 13624270987)) (node (lf 57727649128485) (lf 954842291477086224) (lf 120953527664732) (lf 57727649128485)) (node (lf 981897982089117834) (lf 1116988373152989230) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 891787500258377736) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570207763) (lf 3359063) (lf 12348489776) (lf 5570207763)) (node (lf 133603213631667) (lf 9298059812248247402512) (lf 133603213631667) (lf 133603213631667)) (node (lf 63227757764691) (lf 8265042165009354391606) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867093) (lf 7453313345080875483148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537361555) (lf 756694357259911184) (lf 134152364916786) (lf 10537361555)) (node (lf 136901614297257) (lf 1116994970222805016) (lf 136901614297257) (lf 136901614297257)) (node (lf 999917328870719638) (lf 882795693293994020) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 990873288056373268) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2617434119) (lf 3227913) (lf 7231925407792333471780) (lf 2617434119)) (node (lf 1335331) (lf 136347495456820) (lf 990899677141106756) (lf 1335331)) (node (lf 56630687883271) (lf 9297942731852075089960) (lf 56630687883271) (lf 56630687883271)) (node (lf 876645) (lf 8117306057544056471560) (lf 876645) (lf 876645))) (node (node (lf 10537279629) (lf 3522871) (lf 8117459196424061763622) (lf 10537279629)) (node (lf 101166412513416) (lf 8264843985735028801552) (lf 101166412513416) (lf 101166412513416)) (node (lf 6241787917) (lf 9298059828740921819182) (lf 6241787917) (lf 6241787917)) (node (lf 7181262891) (lf 990866692060708872) (lf 7181262891) (lf 7181262891))) (node (node (lf 46730922074131) (lf 3514795) (lf 936856480001851440) (lf 46730922074131)) (node (lf 64324987412501) (lf 9150566924451595370512) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605361361107) (lf 9298086864632337252424) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863588) (lf 882782500026875916) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 51131384569877) (lf 1008895936393117712) (lf 108863999754296) (lf 51131384569877)) (node (lf 103916399583387) (lf 1117012562409111576) (lf 103916399583387) (lf 103916399583387)) (node (lf 120410684874907) (lf 122610311200816) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 103364025614356) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 155659) (lf 1007727) (lf 936830093601931284) (lf 155659)) (node (lf 103914386137229) (lf 783712101566103580) (lf 1098979471933636664) (lf 103914386137229)) (node (lf 12685107357) (lf 7822203199355556839452) (lf 12685107357) (lf 12685107357)) (node (lf 6510321693) (lf 108858631249990) (lf 6510321693) (lf 6510321693))) (node (node (lf 40134926016521) (lf 3490073) (lf 9002893903664964468772) (lf 40134926016521)) (node (lf 30239724199943) (lf 1117002671837872200) (lf 115462277578826) (lf 30239724199943)) (node (lf 57729796874311) (lf 9298059825442386935848) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 9127198728) (lf 1990819) (lf 1990819))) (node (node (lf 1187857) (lf 3162439) (lf 6789203553321033809962) (lf 1187857)) (node (lf 11409850508) (lf 8043564121643404345360) (lf 11409850508) (lf 11409850508)) (node (lf 8191291231262545068174) (lf 1116992771199516724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 738667307924226060) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691192343) (lf 3277173) (lf 114356457701424) (lf 3691192343)) (node (lf 11437512781245968597014) (lf 963862685005709336) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 64327135043605) (lf 9298167936022699835476) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 6272631656766815633428) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 2105473) (lf 6272640672762163413028) (lf 7158066364012550996100)) (node (lf 188431) (lf 107214061076526) (lf 945859283089244220) (lf 188431)) (node (lf 1597507) (lf 7600959364060951412764) (lf 1597507) (lf 1597507)) (node (lf 139103053717661) (lf 6936606350433440595976) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 900812294115631236) (lf 3227941) (lf 990882084955062308) (lf 900812294115631236)) (node (lf 26940786663461) (lf 1117015865977405536) (lf 14093713490) (lf 26940786663461)) (node (lf 114362699776136) (lf 9298140890235679752232) (lf 114362699776136) (lf 114362699776136)) (node (lf 134155788124324) (lf 103363220307976) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 88520417976457) (lf 3408207) (lf 828760191729549360) (lf 88520417976457)) (node (lf 1071961176664227982) (lf 8264961079325340647440) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448521) (lf 1008922871206674484) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 765688909715030028) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330428896601853558792) (lf 3359103) (lf 828760194950823986) (lf 10330428896601853558792)) (node (lf 3825655833) (lf 102258474123288) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269653364932) (lf 74773770788872) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140754200477880) (lf 747678909252026388) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 801730896981262372) (lf 10000375941)) (node (lf 270365) (lf 109964249595956) (lf 9002920942854914785348) (lf 270365)) (node (lf 954873085387358340) (lf 8265123215508996046876) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 12986944728738600452128) (lf 7453151213295266594824) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 7453250302387237781643) (lf 3457327) (lf 7231952430489609371686) (lf 7453250302387237781643)) (node (lf 31339370061833) (lf 1116971880478343184) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315529803) (lf 8264961095818015064110) (lf 7315529803) (lf 7315529803)) (node (lf 66527500755017) (lf 9002920909869565952008) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 3359067) (lf 1098979471933243440) (lf 10403094675)) (node (lf 1089973376620322978) (lf 9150512881256066826256) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 63227623530515) (lf 9150593966940080570422) (lf 63227623530515) (lf 63227623530515)) (node (lf 112434676557187077582389332) (lf 828739304498331660) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12550627475) (lf 89619861766160) (lf 103366441533496) (lf 12550627475)) (node (lf 136351858475176) (lf 981894675969933336) (lf 136351858475176) (lf 136351858475176)) (node (lf 1794139) (lf 990882084351082532) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 6789203541226405904404) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208302727) (lf 3178765) (lf 97867541135396) (lf 11208302727)) (node (lf 417827) (lf 900827140072210486) (lf 1098986069003403332) (lf 417827)) (node (lf 98531217821732469624815622) (lf 963862685005807656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843811) (lf 6789149491433807593480) (lf 843811) (lf 843811))) (node (node (lf 1140973579) (lf 3178813) (lf 115459861659686) (lf 1140973579)) (node (lf 10994520702000933650442) (lf 756683905725431824) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7315431437) (lf 9150512897748741242926) (lf 7315431437) (lf 7315431437)) (node (lf 16846250155) (lf 6051198665889813790732) (lf 16846250155) (lf 16846250155))) (node (node (lf 29138736029701) (lf 3260771) (lf 107759387836464) (lf 29138736029701)) (node (lf 31339638464533) (lf 9298275985030361579536) (lf 31339638464533) (lf 31339638464533)) (node (lf 133605092909203) (lf 9150539933640156676168) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748884) (lf 111060070252556) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 85837127663781805736280084) (lf 1134996725959720976) (lf 111063023042616) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 1135043453861691416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 134155384815664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 7748515297854340235284) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1204357) (lf 2105595) (lf 945837292588253204) (lf 1204357)) (node (lf 6936696433977169445004) (lf 954870333855924252) (lf 107764756545596) (lf 6936696433977169445004)) (node (lf 138551150198940) (lf 9297942725255005323292) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725718556701) (lf 13959422032) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 79791760605869320014209030) (lf 3391773) (lf 9002902910864219226148) (lf 79791760605869320014209030)) (node (lf 100617059377319) (lf 1008919579315667022) (lf 134153975529546) (lf 100617059377319)) (node (lf 44535120437257) (lf 9150512894450206359592) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 1098953083654111240) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361882121) (lf 3342663) (lf 9002839863767970807850) (lf 44531361882121)) (node (lf 26941189349415) (lf 819734300642934800) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1116994970222805044) (lf 1712209) (lf 1712209)) (node (lf 2097390) (lf 7231862344203410636812) (lf 2097390) (lf 2097390))) (node (node (lf 14429642899) (lf 3375481) (lf 14764703792) (lf 14429642899)) (node (lf 135802102669479) (lf 1134999473395925016) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308434414017740820) (lf 9298276023513268551766) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 66528440393833) (lf 6936714443421567451156) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483101701) (lf 8658034785) (lf 7453232293481722200100) (lf 2483101701)) (node (lf 1319067) (lf 927848737299611694) (lf 12617351228) (lf 1319067)) (node (lf 680003) (lf 8265042150715703230492) (lf 680003) (lf 680003)) (node (lf 1135028616763703452) (lf 7674476113383164837896) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 5033287691) (lf 3162407) (lf 1098968476817358884) (lf 5033287691)) (node (lf 31339370061863) (lf 702640708586242064) (lf 115455969525842) (lf 31339370061863)) (node (lf 5302214667) (lf 819750793317351470) (lf 5302214667) (lf 5302214667)) (node (lf 7047274567) (lf 7453367386077380771848) (lf 7047274567) (lf 7047274567))) (node (node (lf 720655664502898824) (lf 3539279) (lf 936846584397054000) (lf 720655664502898824)) (node (lf 3288670225) (lf 8264979093723850162192) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 1117010363385823284) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 882782497342357516) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946378259) (lf 3506559) (lf 107764085456946) (lf 1946378259)) (node (lf 3825639449) (lf 117653515960344) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653250196) (lf 747678908379611156) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615723) (lf 801722100888240148) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 891802890870849572) (lf 13221666949)) (node (lf 6509830169) (lf 117658683621428) (lf 115461874925636) (lf 6509830169)) (node (lf 1630279) (lf 9298275991627431346204) (lf 1630279) (lf 1630279)) (node (lf 141302345474257) (lf 666607518889443336) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1140957189) (lf 3244337) (lf 103365233573926) (lf 1140957189)) (node (lf 89464347826477860678565896) (lf 702640710196887568) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5033730061) (lf 8264979110216524578862) (lf 5033730061) (lf 5033730061)) (node (lf 13282196222757368004648) (lf 115457848393736) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 14161207443) (lf 3539291) (lf 936852081955274800) (lf 14161207443)) (node (lf 31339638579237) (lf 8265096187314162008080) (lf 31339638579237) (lf 31339638579237)) (node (lf 102158438020456222141603906) (lf 8043708259921224646714) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 103363488743436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698373275) (lf 878304191582781456) (lf 7305793459875714990136) (lf 14698373275)) (node (lf 32439015923739) (lf 981897974504865816) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 11409285162) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732084797) (lf 97866467393556) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 11208417415) (lf 3408145) (lf 8117396144929766834212) (lf 11208417415)) (node (lf 1466531) (lf 900827140340645946) (lf 909835983628353606) (lf 1466531)) (node (lf 118210990497927) (lf 7379517376979811090472) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892581) (lf 747672312182259720) (lf 1892581) (lf 1892581))) (node (node (lf 3154239495) (lf 3375425) (lf 134151559610406) (lf 3154239495)) (node (lf 12550791339) (lf 7600815242275805528080) (lf 12550791339) (lf 12550791339)) (node (lf 12249124504285802430476) (lf 8265096203806836424750) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8389501029) (lf 6789068428839538032652) (lf 8389501029) (lf 8389501029))) (node (node (lf 83418980840616371454885892) (lf 3211625) (lf 990900775847247920) (lf 83418980840616371454885892)) (node (lf 64325524299813) (lf 837755296490422296) (lf 64325524299813) (lf 64325524299813)) (node (lf 8929206032956583854226) (lf 9298122893429356281928) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 8117504218126684389388) (lf 8121147479) (lf 8121147479))) (node (node (lf 86322065875085) (lf 107214061027352) (lf 114361557975096) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 7600815248872875294748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321755) (lf 12348809272) (lf 6510321755) (lf 6510321755)) (node (lf 141304224522429) (lf 882786898073387028) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1204359) (lf 2105535) (lf 9932996628) (lf 1204359)) (node (lf 8117414155484147122316) (lf 900812295390167080) (lf 108864268189756) (lf 8117414155484147122316)) (node (lf 4094107697) (lf 954848888547082268) (lf 4094107697) (lf 4094107697)) (node (lf 139103322218715) (lf 115455969452114) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 92918464454789) (lf 3522845) (lf 909817291930681380) (lf 92918464454789)) (node (lf 127005875314855) (lf 1117009268907638868) (lf 115462680232016) (lf 127005875314855)) (node (lf 114912455614661) (lf 9150539916047970631720) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 7231952413996934955016) (lf 7315693637) (lf 7315693637))) (node (node (lf 82209907356971112272592904) (lf 3260747) (lf 107763548586026) (lf 82209907356971112272592904)) (node (lf 11142328842871013457934) (lf 954842291477315600) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 53331750412361) (lf 963880277192015924) (lf 53331750412361) (lf 53331750412361)) (node (lf 2097360) (lf 738667311950757900) (lf 2097360) (lf 2097360))) (node (node (lf 963870385950048390) (lf 3539321) (lf 120953259130928) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 927837185984806936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330785941) (lf 9298276029010826690656) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872496543863466164280) (lf 7674584206371291693076) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4630618117) (lf 2105597) (lf 747687705345048612) (lf 4630618117)) (node (lf 1269903) (lf 1008901984982138926) (lf 9003002003250161090620) (lf 1269903)) (node (lf 1728707) (lf 9150512887853136592924) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 630578721870413832) (lf 778327) (lf 778327))) (node (node (lf 10403029131) (lf 3326247) (lf 882796790993518630) (lf 10403029131)) (node (lf 57728185999399) (lf 819734300642705424) (lf 134155183489116) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 954858784151732270) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798631) (lf 882780300735184904) (lf 7986798631) (lf 7986798631))) (node (node (lf 936836693155217544) (lf 3293523) (lf 882806686598234160) (lf 936836693155217544)) (node (lf 92484965266054652776169490) (lf 7896107262643771342864) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15101206673) (lf 1117015860944044084) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056519836713138) (lf 76973062094860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6107127827) (lf 123156241842243) (lf 9002902918560800620594) (lf 6107127827)) (node (lf 3825541145) (lf 900819985864507416) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856248573974) (lf 945837291984273428) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 891794094777827348) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 990882084149395492) (lf 1006706695)) (node (lf 10805813393) (lf 123156241842228) (lf 120959433146436) (lf 10805813393)) (node (lf 56630687899719) (lf 7822203205952626606120) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153045214564941984) (lf 6789140484234552836104) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9731940491) (lf 3424565) (lf 107763280150566) (lf 9731940491)) (node (lf 101716168319113) (lf 7600761199080276983824) (lf 101716168319113) (lf 101716168319113)) (node (lf 6241787973) (lf 7896107279136445759534) (lf 6241787973) (lf 6241787973)) (node (lf 13282196222757233557544) (lf 9127657480) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 103361341259824) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 8265105194513416765456) (lf 33538661834773) (lf 33538661834773)) (node (lf 102158438020456222074355730) (lf 9298167921729048674362) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028053) (lf 7674728317161321299980) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 33537051025429) (lf 954870333050617872) (lf 8117450199120411656248) (lf 33537051025429)) (node (lf 11585104750433446215706) (lf 1117009263874179096) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 121510733439179) (lf 122608700391472) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 101165002326036) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1122313) (lf 3522833) (lf 103365099356196) (lf 1122313)) (node (lf 10773348921001831055364) (lf 954873077803057219) (lf 13288407110) (lf 10773348921001831055364)) (node (lf 7896134315035445444742) (lf 8043618178033072422952) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876131) (lf 765686710423339016) (lf 1876131) (lf 1876131))) (node (node (lf 11745239183) (lf 3506497) (lf 882798990016774186) (lf 11745239183)) (node (lf 15772115115) (lf 8264898028930557345808) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929432590) (lf 9298122879135705120814) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927727) (lf 7453151215494289850380) (lf 7449927727) (lf 7449927727))) (node (node (lf 954848892909928580) (lf 3342697) (lf 13556596784) (lf 954848892909928580)) (node (lf 93091568025198314593337380) (lf 1116978477548142616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045651) (lf 9298167929425630068808) (lf 64327672045651) (lf 64327672045651)) (node (lf 113038991888536552793096246) (lf 120955675049996) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 121506572230797) (lf 116561319460888) (lf 945857083797553208) (lf 121506572230797)) (node (lf 8389107771) (lf 8264898035527627112476) (lf 8389107771) (lf 8389107771)) (node (lf 51133398294557) (lf 909834883244310596) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606779068) (lf 891794097328144404) (lf 1153060609606779068) (lf 1153060609606779068)))))))
set_option maxRecDepth 524288 in
private def p38253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e119811101e6044c0448087010a03d408780ed006e00d498880091f2200244019317006e22e482d80e1006210e4003849f08a2113c33f8179005e2e745e5807b083a1c4c1974007806237146e190570eaa001c81848b9806203ac060905b1172415c98f8911109e231499390489173127c6178c0b0a0e0cb620e832c9007002498a475583ee080c0708247029a1d52400c801102e200a3aac27301d600bc0fb820325ad002601a80090eaa3f143568309060a43f421c827100621d3c22884550af622e488181f7040603840bc8289005e24844258ddb219237b46f792d69bb71a543ee915726452486461890f264e4c7c882849f220122e649088b9109e231499391068eab00e401a8fbd04e200e401883051bb6377c87f9327118a213c45c891112424c7c85f875522c607dc10180e1087601ec123814d005d14463248510801300d47e48009263522fe42e88be80131ab421c8271007200d4018845522f2001c21c91831bd237ac86281f7040603840bc824700ee00ba003c009000e0004360829308da22f448ac95b122924764d0891c9f1f212c487492984e20a22490c00700021ae414948c7800e00141b093188ccf243c27bc9a112e908ce08880f3022603d4087822d044e00e401b8033006a00c400480070006076c3338fb1046603ac06080c32082416437382f31192216449084bf0c0607b427b889b0d6b262449442339f8610e47d88667118e076c0798113011203d40878037006a00c407580c1018608cc35a8f9f1f1e3ea499386a9118a1144427849f12224c7c7cd46b5887200c43a7904d2146428499388c5109e244498f909709b2127c35a90b28e9f10e49854233806e199c7d881db0062043c07580c101861d3c088803504663e423a7c6e50dc6411a119cfb103b600c408780eb018603047e184390cce231c08880f30226022407a8037000e000c119884b1186243c179931f20b6411c82284d9093e412c35ac5a9089d08ce11987dd1f62076c018810f01d6009446386950112021c4ba898b0e9e231c018810f1f62076c07580c30cce0224043822d044e00dc0198035221226bc430889503da136484c42339f62076c018810f01d603040128667118e04440798089010e08b41138037006600d40f5889510c226bc82086e5264e08cc359c9a1118508ce0189109131625d434a86db0d661ad4119874ea21326044ba86950f2e1be436c86b304653f0e3338111262d1d3e3a7857b03093ec63338033006e04447874667918e199c0ed811101e6044c044808701ea043c07680350062002400093110eaa10e43568309060a440c7e18fcb1f624c9c22888c5093e213c9928fbea207466c35690fd220610e401880eb08aa030c2d485ad234613648c351038fba1a54356843904e200c40758455018615ec2d4910310964c8c8ab8288a207230c993910309b24422993c00700061b9417951578f32451c16c90c2a1fb10e40188009000e000c00090fd22ae1b941798451118a127c4279153264b244498e4755807200d401880070006459c7de90bf06120c148b790ff0dca0bcc46188c51096213c4c58911263e458c992875522e203ac0188025018606148b285ab09b245aa3aad16f0d2a0c248a882710fba03ac012828905b2061489f857b0f320db43aa53258d9601ec8a8916f1bb609c414386ab054e45c419687dd1036208c28387fd19314c8e4ba898b0e9d4c460889310a643215449e531f8012000498ec6b708d93cf642789768e9f1b6c336874e918f0444087803720c2076c01c803500623cf4463931b230710e407584551f92469406185a9230613648cf531b807245b298cc3d50e4e0d0a885c84f1221199e0ed811101e6044c044808701ea043c01b80310cce442c98c80eb0182410298cc03700663c6a885d10b0d7200240008007052622f442c891508da00e40189311060a43fc8829101260f10e43569306a62300cc79c510b806e418479e830522153cf60198f3c8ccf03cc0448087000e000c00093110d720a4c45b88b91096213c4ba88c50cce0bca988c11126224c5298bc039006e415298ac03720c14c4e01b80331e394c4608880f30226021c0038003262222e442788c505e61b948d253118072231c018800700020a4c3609179a2da45e4984918ca61f4c14149530d934622e2985c6a90b5a1152194c41d0651199e33386d8a61310e4983c49f08a14c1645c89a31189231e356916c8fb3268445b47d59326231a119c2330fb21f5440a530384ae18ec294808b0ca6049c980c96310f7262443d40e384be038c10c52ff832e066c01752fd8332065401752fb8f8a07342f752f981e60cd409252f780f60aa297ac15106a11dbe04d809f005d1da63b7867b0ed14bce1dc83a7076a31ea978c3b9074e0edc5e052ef847208f410e52eda5da47cc27791d8a5db137426b91e2a5d713bc90952e989ba135c90d52e78d2e1e643a752e5847608fc10e52e38916126476152e187220f2a96fc26904fd4b761398683068e0aaa96dc81f102e0bf41fa523f903e205c0e583f2a45310f421c921d2452134c91f4a07876e0ee450352d980e64b5e03b8246a5ab0b6418952d380a61152968c04f030938ae71592d1006600dc77752d19c56390401e8e289c5700d401d80411c554b3e9678f8309da4af2967c4ef09d63dfa966c25d0851) (ReplayFast.packedGroup 6 0x481c00188c720ea216433f867d04fe4774026802f02a246b40a082690e4e1a4c902931104fa22ac42588d906860f4c993911306020c540a991fd1bd622dc2bd86b9052601a498b532d862a01348a383392657043c08c80a7094a47da993c8c720ea09a48ab9207000619fc33e885904fe4774026802f02a246b439381410d264814988827d1156212c0a991fd1bd625ac2bd84370dca19d435b9317a3ce1284227427d84d209f2988c8c725ae41d2987c269007a0a0a6f5c437115622c442588551272263c2ae87532636173c3e987db239e48042d482130c6d216633f867d06f60d947ef91ad00920544017427fa2ae481c33e8679261e22ac425893904fe011c0248f491fbe135c276858f23de48046f584ca84ff4c3c45988591216231c83a80450862000c8ab92070d2619fc33e8677005e09fc7ef858f088a121c24a848b23ee479c0538481026214047a484d723dd09fe0a088b310b2242c455884b127210c48ab92070d2605440a991ad23fa1c9c2c1855b088a16e413f530f918e41d402282690d264b5c140498186ee0a0a463c00322ae481c33f867d009600bc0a086ad23ba10c490286930cfa19e42778f4906120c148e791130fba1b9437c8981109624e426a84eb23de480426585cf0bbe47f42c187250ab909fe33e8677090e122c24191e6800709fc9028003239e231c35691dd007e0c247a448c784fe481400191cf20ea00f47a488c7060e444a463c27f20ea01bc86882b5240a09ac03891e70d6e01748a38317261e4c9a001c06f21a2000c15d914680071a4c8ab920700ba01bc868807123ce1adc00f827f2622444c98b90750d5a47742458003109625d436c40038dca000c135867f0cf6231a98bc6e5000609ac8ab92070d2619fc33d82b506ee09f4455884b118f22dc46188d9052a0bd4463838707a60d548d6531180de43441359157240e1a4c98b9075056a0ddc902931104f94c5e13f86ad23ba00fc997427fa62e09fc83a932b22264cb4997c3051e914cb698b806f21a24c7c8ee84ef24094cae98b806f21a24c7c8ee827f20ea481403891e70d6e01748ab92070d264c94372826b0612473c8a387dd05760c5c37c82930fb22602994c99313094c962778f4884ff01bc868826b0d2609fa98fc26b0d261ab483a827f856a09fa98bc07123ce017400f931f23ba4c5c991c6ad20e94c5e02e807123ce22ac42588b700de434413586b7056a0a4c98b9113062e451a98fc8b310b2242c455884b121e1adc2199157240e1a4c33e867b091611bc22285b90af6160c2ba91fca62f4814988c6790cfe01c48f386b700de4344455884b116e017413582b505260c541808295070e09e44b5843300da01ac8ab86930cfa37d46fc9311090e123c8fb93170cea1b8c8f784cb03ae091c09a82e301594c6e1bb93198fba1d4a98bc01f240e19fc33d8727262b0d448d65311915a213c4bb807123ce4c2e35b86d8a2af481498891570d5641d435491dd008a1a4c98553118d5247748c19204a6174b7c96bc2c7228d460e26a84ef23de030c7a451579156212c48786a923ba10c4901867d0cf2455c7ef918309aa13ac27784e123de48047a491f70422013c07581311d4a13248c3c4f90a02479c35b806308d9460e35491dd240619fc33e86771bea37e42438495091612648fb91e71d4a01c424080490a1200bc0438135014d455e459885912161aa48ee915722f313548f751578d52477433e867922f2455c26551798d5641d435491dd008a10c490186930cfa19dc22284e1090e122c24c91f723ce3a9428080710901455e2c2858b22114416882858d0b0e442690085df23f9441649e898f1bd61d4c3ed9200a2070dec0208269060e3ec48e788b10fba440642a898f0ea543fe90182690d2619fc33e867b0cee37d46fc8fb125be0a0c7ef82ad059a0ad41bb805702a23a94868835306a2473c0378399054e0f8c0178103048e08140be50fd8f2206741cf50bf8bbe15da859cea5022a451a851c5010901428633d8027004a1aa4356920720ea00f4141836506a646b282dc4dd1e9141363569075209a3f7c9028029002a113c2d484d92401413690286e3086a1aa490386930162005413484391bee01041bd904d1e920304889844f0af63ec445588b11096215442488c31106263c17a84d92402166c6f491fd03761c940a387530fba017a826c4dd2409411e00e8015014d218600e80150262029a42fc68d0cf6115202fc17702ea0044125818d03e2225444b886110be2284445823500be06c2822c73b0fa20d4a7e1c587028e05da7d8c6a506f60a0a6f7c791033a17226f6c251046a194445089b112b937ae2e785df23fa10dc39281470ab937a6134857b0b4e166c90391fd06f6051c1418ddf82ee376e4588dc5930e220a6e1c03d04d215ec6fb81e503c2077490085a70b36481c8fe837b086e1c940a38283115622c442588551092230c49c8883131e0044179855d02ea1d4c0c680f70f72177411a89511352228a490c05308a124460d887a11173223c4b3899c90071c1c38d471f8e120cba0c3c18f0ef20e3c3d088e11362265a0c0c7c50bdd02be0c38017030102b6057801301591c663218662822710f408944f7810e05f2119c71910361c7a089c6f1019a1322044c6f90cd61b62043c14f029a091a003c111000e466a004c4f7116d)) (q (ReplayFast.packedGroup 6 0x8729a9c8310e921f929a8c25f01ce04ea197c41d065d4d3e13680b305dd4d36195870d8e221c34348534b84da02cc17a46638a72211c3315349895e12ac2838484a68b4d14930849324854d1624c848d24fd3dc67b893451ec613547c453459ee24d142698f66a68f126434c8444a68b13647b8cf731ee213ac7ae534399ca0cd45a252f1a5e24d0c1d783c31a1d4d0e9788bbb07622eb29a0c05502f94cfe20c872f0e660fda99ec4db09ae49a299dc4190e5e1ccc1f8533984da02ec17a490b92b6242a99bc6ad00b20a2299ac6ab0ecd22164ad8884927b1a94134893d1272261c4d088b113160a041e28750a6672434443c8f5110d4cc627584ed1c7d3de63658f78a65f05cc0f7532d81fe04ea995c83508514c9e07380e10eaa01cc01753238d6622aa98fc0bb05e5236617c82fb099504fe4d088d8827304fc11d8138a62f09c402a8288a62b05742bc53118cd6241a97bc43b00ea042c24252d7805e4bf41a4839ea553030c263528d839a072426352558c8e4bfc01781c7048d23364d888cca4a718ec32981ed230f257c44bc9a9112d1f063e187c10d210a9e13982a6a2fb030c2644f7984e64bda7b6d18f09aa45f27afcf6d24aa3d7c9234f6d9eda135c26a8f789edb4a342778f6c8bb7175c2ed84dd230708b409151798f8a189c3ff5157837a17727afc4dd09aa3d7a884c0c3099544163e485670bdd3ae63138415100138de75c8ed309de38da881d10324aa13b47bc510389d613c47af4f779eee4aa42779252a1ff18ec12e90a30ca642fe47f896592ce2592851c25d085937ae3df81c307b9261620c87cf121f1c0c41648c38c8618ac32f48b780ae1142441c73d02ba0d42110c72d0d221e0c3b5421f843e08dc11048658d360a0242ec2b310ab4b7c429c093109722b4335c9a310c909fe384871a8007000c901405f809e05f2001d20500063a9402f90d100c21ae442e9075059a09a48ab866b04fe47bc90386930cfe19ec96f88ab109622dc4b5829525ae0e1c39391052629017e0018ea510ba41d4166866b04fe47bc34992050dc64b7c4578853130a1be40018ea510ba41d4166866b0d26243c90292df1162215444188ab109624e4461884904fe47bc371826922ae481c33f867d0cee1f4c3ed87dd2402473c26e8f4900a6085418382e9222602ec179805f062a133c2278639054e47dc00e853b01d537a60ed863680bf15ec13484351bee1f6c3ee92010b3616a48fe8fdf0e4a051c6f484dd06f6017c0de855c92ef013c107817c921f21748ab86ae8f631f1c41647ad8f6220643d6485da40a000c75286ad23ba19ac13f91788cd700e401b932323b909fe13f867d0cf219ac219843723ce47f490284cb0992177c280920109ca47da427c83f0ff519ae13f80031d4a1a4c33e86791bd647743569075240a0b3426490bf1e92014c96f88ab116a212c42e8941121e19ac85191f68cd7000c752849b0cfa19e413f84cb0b9e455c90386930cfe22b4457884f10a625dc4c286d90dbe19ac33686b70d72479c868807b005e050427292010bbe47f42ae87470df142fe16692df1156212c48790a309d247da851d1870a02124c8f350a1928e26c44444deba2ae481c13f80031d4a12646f589051096243c33e86790992461c826d1f709c248126f5c6930cfa19e422285890b064424265427f84fe48126e1c2cd25bd09fe13f80031d4a030c7a48033019a444c1368025003a455c90386930cfa19dc3569075240a0b3437292df1156212c4b584e923ee13c49008dc323fa10dc39286750d6e479c24f90a29b8719f433d859b217d231e7c7890490b31354902400380064812044c2c725bd000e001808920ea1ab413fd18323b90226001915704f21abc044904d094a133c8fb4089a2ae09e43578003240e1a4c8f780c31e9200f404488c3109622ac87f930f06ca46b2044c00323de030c7a4803d019a444c372915704f21abc13480b1002a481c349867d05ea0f4c85088b110aa220c27484f123ee4804252844f0af6166c2d491fd1fbe051c1bd8dc302ed000e8ab92070d2619fc33e86790006231c83a826910b209fc8ee804d240a00bc6f58fdf0082441404490d10d724c7c45588b1109621544b5910325af10d437186748113455c90380030cfe19f4463907510b209fc8ee804d005e441496b8088a207440c8f751058e4a1c9c8fe815d235937e63ed858d0ea5022646390751bd63f7c0209157240e000c42c82690d260a04455884b12d6230c45888550cfe19f413f91dd009a00bc90286771bf2022488986e5220a47bc21a80bb0cea0bcc35b831523ce0aac2508483089e15946f751058d2619f433c9103a20a132a044c8c720ea37ac7ef804122ae481c001885904d21a4c14088af10a62614456884f12ee09fc8ee804d0112455c9038003118e41d442c827f23ba3d246f58fdf008209a43498281115a213c46a88ab1096236433f867d009a00bc0a08679228e0c4c8818339062a0c041e983e1068646b2881c04d265537d625280a6811348148ab92070d2619f488183070af6473c22787dd090e02226f5c0030cfe19f48ab9207118e41d442c827f23ba0134017814104d21a4c33c8df51bf205448d68727262209f445588ad1096213c46c88d506860f4c9939113060237ac8688325265a021c7a4812f040603aa6f5c67922ae) (q (ReplayFast.packedGroup 6 0x440e29e8232a14b1c241954fb182ba1cf41a94f778fca1a743f345db8c7a176a6fcc27326ed37b60279326978310f49ba49b984da4dba4dbc41b25ad26d631d8dec936710749a6493d86e224f24d8c25124a5217601b885c8ca320dc32849af8d3a37e24d4c6a52635061e1d98186934f440c7bb49a388324e5a4d0c4dd2679266e01c9346921f1f0c4874995883a42924c9d2b517812626373931e91b310f446c49678c7a455a4adc433263925560208fb090cb09a443240898d36022219fc26f067d09ee134827a85e309b417842f584da0bd2179c26d05e512fe21a84be9207096497c46538c76194a234c43308d111be219846e852b09ac14a429184d60a42149c26b05250a06134828085df09b4177428384d20a0a1a1c26f0685156e21b855a88d710cc235446d886611b2238c43308e1155e21b85568abf10dc2af4559886e15622ecc63d0bb1177631e85dc89fb190427e45d78c7a175a480c903120123b648188ec91cf240c47348d39206234a448c903112121fe481887e846b259c11a489d92ce2272495c967125524d64b3893491eb259c4aa487d92ce21f2447c967111d004647a8010916b23d445a486d91ea21b246ec8f511b9215e4ad885692b3256c4ac487392b621ca49fc95b127d24ce4c489329233262448c48cf9312233a4a1c99b1285237e4cd88de9293266c4a449879352269a4a8c9a912a1249e4d4892691d726a4475496d936225b242dc9b110b5253e4d8894e928f26c44a3492d936224b2474c9b111d123864d888e08eff261c3bf498f930e263a479c98711e507164c981c491e3264c47848d79326235a438c99310e123564d188d49153268445448499342212249cc9a1127120564da881492e726e440a4971936620524b7c9b7102925b64d788148eff26543bf467592de19d24b5c96d0ce922a64b58674914f25cc33a48a592e219d211ac8a90469228645382349127229411a485b914208d20e2c8930389004642d801090af215c008485190a20042426c84d002121264248010930309a434e8980a75f015c2d484548b7718fc2dd45bd8c7e16f22dfc63f0b7d13ee32084fa89ff190427f455d886e15729d6c63b0ca1193631d864c8c9f18ec32753ab84ba4df2842c4192109060632281808cc7190c331537185b64dc29b2c27326c94b4e21c92d2a6db10e49b64fa588323e929b5c43f26d5428e41d90a2a6731b9c99c528d887a4a32954c43d25514c5639e9314a21310f4884530f8d424c3a461c2611185411613b9044a2fb10f48be485f80a6217a45bc439116d248621c8920a20b1914882471f883a1c7a97dc62725f50cae20e832a8a2b192428a44538872114a228c43908a117ae32285ea889f10e4227445588721152226c4390899131e21e84c6898b10f426252f584ee4bd2287c6490a1d144e3248512873b106c1ce43a188360e821d1c41b074515c621f857087ef10641fb43f188320fc21f7c41907dd0aa613982a8854b09cc15242ab84e60aaa1a6c27706990d4613b83508af310fc2bc4573887e15ca151c2730545120e21d84828b9b191c2e645cb8c8e172a2e4c6470b910e6e20d839a873f106c1cf435584ee0d521a7c277069d0d4e13b8352860309d4180448588761212240c43b090111f621d847c88ff10ec23f44c9887a1322265c43d099515de21f85768b8b191c2e245c78c8e171a32fc6430cbd17ce32285f28bdf19142f745ed8c8a17b22f8c6450be11976321865c8cb7190c32d46618c8619829c7c43b271d4cde13893369bdf191c6f7488384ee220a87ec41b21f91d3e02b874ea75306b49d3c961111b266c44653a5a74241429d1c15303094e8619b8331164e331c29e827e9147228c11a539f80861112999c177266611129cec6830ecd23064cd88c0929b259c4a648e39336238a9cdc073048d4e663848716a72f0bdc1f7539581163a1a144c2a3054a004c33b8288a72722144c8539180de01ec255538f80f61b2c242538d820e040c017444588621112342c68500460a9a9bec63b1076194296dc1d325b5182e41d860b02da4df48c39388a027404c2c385831fe1404e809858f24ad15d621f8574a717107407f871ea713093c1fe81bb03dd49662c39258a4b7163c2c3925aa70f03ec123538583de227e481889ea6e709749b950858f8e0fc27d0cfa1210a3e642c090888cab18ec32a5383a4c240742c592baa7031c143818690a6ff25844ccc99b13314df631d82510c16194295ac3c107860ec45c3526ba4d64ad40f381e91c514ad672981e31c7549ae7268e2f03ca3ac27bac4d509de3dd263dd02724d6161495a45758e7a15d25e0cc7b17814dee21f84390b694de60e480e1042d48c641f87fca43b3fac9188585243946568b88fcd0b0a46522bac15d0ae94dde41f890f26c61a429bac4ab095e140424253738c7620ec32890bf08550fce20c83f2a6e3012c03780a4a6df1b94059867505e625cc465c8f5119531ee1df83af18f54db602c845497832f041d68b94a6d7054c2bb53698036008c0525367803e02929b2c06f05514d8e36486c51059429617b83f0868309bc1a04fa58f8e0fca7d0d0a51f4215f47d250a58b161614852490f907e243a9b0c43f0ae94d7e04a935d92fa21ae4ad886aa6b703cc19053598cea0a5445f897287eb10641fa535788321f1c1fa53558396) (ReplayFast.packedGroup 6 0x39406f802ea7f7145c29e85371a4a34ac6118d431a7e184412888330ca62574496870101f213f427f84b10966116469d8d370fa2075c9fbc5f30be2158431c53f19846350c84e8d3f0c2220cc12882d707f22c9c20b852901b2194c9ef8969198e240438482f726564fc419553f58376184412893f392be225c06c81f0a7e30a5c97853e58cf60d4284ec8471846350c6ec83f9082e20d412793b9164e036484e93df04fe331a9efc33501e64f1a84ecc2305ae4ee459380d9049e20d41fc85331a5603d49e38335198e1c2417b832b052e42729e7c04f01d542765dd92f1213a222c99553c78856222c09153b98a7e08ca9b9d3810e39460e3e581cf06960fda84ec5390a663494695808d01ea047a78ec2f70659226644c888d035926b60eb85f09147225c451489f913e26b2751c51d27e114ee28b81390276028c080853a9bb3145c119453b9a561464692413d820204f216bcdd905ae105461142d79d46376441f82d70a7634fc63983f904a2183c41d93030ca60b0c4b4890125993a8e28b8dd9107e14ec69f851b27e137666ec853b1a7e09746a1883318e60fe430686532606257c4b48331066e261c4808cc7164e4cac9e7870901fe0b4416184171a2e0cb48c180e70f760c0c17c82fb0a6e1f9c264909d09ba3c726eccdd90a763a8c69f531b86020c3a8c1c331066e331c59380ff26a13a8e28b85290a362c9c695810126a1376629d8d3f1a86308c20b861107f214ec69f8c73279e4dca687c06f054d23069dc86528cc3460c0f8453b98e60fe442382d711824c6c6878dd9164e14ec692808f1d4514ee1fc884705ae230498d8c731a1e198429d4dd998e63764687c8470c8614fc29c8533278e2c9c6928d2b011e096407a812510ea21ec466892d11fa109421583ad05622024687935b09fa13fc20d8cc7096611643848d3b1a6e1f143c8882ca637211c6a1931b27f2350c41a931b118231cc1fc8c23082e093c9e7842b11fe21f49ef93e49d472eec1e880ad077e3a8a9f2cd25049e31cc6ec8b2701b24f926ecc8471bb14f7e6398417279e0fe49fa531b918231cc1fc853f0a7214cc5938d251a56023c07a8835278e09649ef5253832206c2460c8470a2e4fdc460866184c218b433048c18a2e211c63993f30a77308c12783f90a762c9c19b80d91776494c460808b11fe21f444e931aa7ef145c42393f727f3098438c53f78a2e211c63983f9082e4f3c9f993f59a8620d4611824f085623fc44e887d0c3231cc5dd93f5164e0364045931ba63604729fac2630cc54fce692851927e3200c69553ef839a17c29f6c6cb09054fae3dc85dca7d3075c3e885f0a7cf20942e553e5811e049a9ecd3d927c723fc4b28654a7c30fe4128860f26054f7e2158125111721f447f42d785ae105444553dd81fe0cb29edc62d26994f6641d842aa7af012c49453d5a30e07c29d0c0ff27954c0e41d842b228b42fc329488b9846222c69f860f18e6308c4458d3f17764514593833701b220ec98151459776308c4458d3f228a183c4458d3f18e6308c12893a10a4a193a9d0c3f912d2240441d9076a28b34945dd8c73274214f41e883bf20a245348a29337061213a42708f36a7a707c48c38652a7a31f142f853c588b213fa445cc2318e60fe45dd888b278a2c9c19b88c1811617d4125925311fe21f4460865aa78b17d49e0c2630cbd222e9e88c231776349444580ad164e31cc04882d7278a4f0474853c5a78a2eea445c26318e6024416b83f9077e222c29f86609117092c314861f1a6234ec0b681bd036607bc44b888aa7a32eec29d8b2718e60f441df8337228d4f165938c2304960fe430f8d3b01b206f40f8889711f2494e1df8337084914ee29d8dd984c61c6216bcdd91a860b5c92953b3911e23fa16bcdd90bea0b5c9a6c2610cbd450622184b322c9376616b8c7307f23764130825f1a7e2c9c19b93729bb32eec6a18c7307f2376469f883304ae4eca83bc3bf259937666398bbb05ae350c1fc83d1106a0efc12a932b11fe23e447a898720ee0c245dd8c73077e4d340488487278a3764743914101594f1619b8331278e2c9c9968cc6a283190c9a682d7090e14fc3308215040218ac09c93471a6202ac221804b009a4152460c51727890b5e1e8934d18e62eec0488c230496121c6a183f9082e0efc99588fb11824f3c16b90511d0e4cdc025913f0156122c0389140a79f0cdc1988b27198e4f3607f82f727971c2419653c98e260cb29e3c3370a7e2c9a9e2c0d9024d4f0e3808320a32b404c8ca489b90f6226a9e0cc7306664efe9cc8cc6a77b4c8448453bb929216f29dcc7e7276f261c4af53b5a27e3ccc277914ca69b2eec9a68d2526ea34fc6a1860d07f220d412a8c7327670efc21493a591fe25949d5537584c2198a83bcd4307f241dc10a8621042618ac7898d3b1f2a1da469887b920fa1f9c2c384dd0bad4d366a183d11a4a308c9ba93a51a7e4d345dd53a59a4a31cc1318b2717760cdc1df93a50612036479953b1921622929cbc8cb114d4dd66118d4326ea2eea9bbc529164d4dd69a686631a7d4dbe0c881aca69b0fe441a824f18e60efc21488ff12ca18449d5534780d601b4123533da5fa0e7a993c85711494c7e11a896ea63b1c1c289531b845a07c297cc01d01494b5e3dc8966a56b03d409252538c1a34fa8abc6112759)))) (q (q (ReplayFast.packedGroup 6 0x4c0c4ae840907fa23344968d431a2e4f3466380f9265a0c7c69d82eb03ae4d5a4a9c84127b5234e0eb8246902b0bdc9ab475585d603de0dd80f68e53071c0e4802e81ef100c07b46f781b64d5410e8d17036a073469d932d28161afe4a8892e8d6b072c9ab44f3a2f234ea18cc81910421ffa06bcb2701ae254c06b8b27066a331c38494111a7e0c6441d8b2704b2035c19b8c73066a331ca0a865312d2240469f80db09e6345c0df93988bb7042c38f44f390760ffc9f0438990821f1c3ff40d78eaa0c6413088470a7214cc06b80e90cbe34ac69286210c5634ec9548d31089e450206bc7550a6634ac29c8d25108e0c641308b270cbe036c130825914d229945338a630bea1884315862d1a7634c46a188350712331c4d18d1707fe035c2154389906a1c0407a864114ce298c2fa86210c5634ec69887b9265a12cc221892f126e24cc493895110fe234c480881509e6176c9ad842d07121afc39486f50dee151435a49b9925a13f24d1c1cb13460bdc09e821702a20c2c02a938c8eab3ddc69f831910762c9c12c8a6927e603a40709413282a37946f3865321fe258c43d8123024e12d40768cc70e3e1d544dc541581b618342fb8d431a7620fc8bc5413907629a453285f503fe082c32990ff12c621ec09184b501da03d46638d2b083a192412392fd25e14fce79c8f7781a2036c18c8d3f164e09647bb8cc70e124fcc9728f1d1a2e504430683ff22b54fce38480d11a7e17d498193f32823350ca07c83f0e2d4fce06d83ff1a2e0bdc1884f7781a2036c7bb93f31a864fd641f87ff10461c5a9f9c0d11eee34fc3069196a6ef1c1c38b53518f1220b27bbcb2704b203cc69f883b0bea194c4b1887b024a25744668f7721fd4cb625992478e0213f27bbc07f074a036c18882eb063a0a2c15e82e718e53a8e39b882c863f1c0418f49b99f8e069c5dd49a59e7a22b209ec1cb0279255e3e2861f0ffd1aee42488ab05050c6635d8b270a6634ac18c8953866a331c47ac84727310c6659380f501b6308c06c824d024621d443b887b125a225c47e83191a2e0ff4495842b101213f426c915e8633093406d80f501b2048c43d88fd11ea350c43a892d06321bec3808cc705ee3c7411f9356925706ec1fe81f091eb102441a842a91db21ec4b1864e8d77308c69f860f164e0364126883b0ca6258c43d84b5198e1aec391cd430d7b20fc9cc46bb92be225c12680db08124fd40f88d17036a06f417b8d3b0a771f441fa44b581e60cd409142d78c2220cc32941bf85ee205c40d83f5047e3c7209ec2f71e3a208c1fa40f78f760f7a06dc2d701b606fc12f80f70a2e14ec10a86bd01ee145c06d81bf04be0b5c292851b027903de06d81bf04be1aec07b84b50d7b197469f44b58d76036c0df825f05ae0fe45338a63082a103c07393511a86345c996813901da040430687bb198e028c6958d2517761c0425a40f78d76036c0df825f05ae0fe45338a630bea085499681390276331c051809f01da03ec0808d25177634ac38080f71a7e10542078d431a2e1eec25a40f79a563494310862b1a76131c698844f01ed12d641a864104aa19544ae895f12d224b44b68987120213fc27e86bd0fca3ddc9668459096a1c8c1d786b48d77036c35d84151a851dfe12e883b0ca91aee1fc81bf0a7e34fc41d825d0c1a194c4af898701b6103c68b87bb0fca3ddc3f386f507f206fc29f8d3f107625a448092cd12ba24b431d85371a5614f469282d714d229945338a63177650141d78cc701f21c044b684ff0e461af422c86b58efe19d20dfcb27037e145c35a8d3f108e3a8a35ad377037f2c9c06d9247108e09840df87188383261c47c41bf81b60984423865f0a6634ac07a85391a4a096406d83f914ce298c2fa862d0c4218ac6a18d3b1a6220d43dc84b30886035c2158335081e345c0e1940b12a6255c4a786b5126623b44d284f309ea13f427d83df07ba1f947bb86bb0e4e26e206bc44309661ee407a88ff11f223d449a892b130e17742eb84fd09f613d47bb81c1037e152c37e86bb08ba035c993524781b62c9c69f9247082a350c19a8cc71076096c16b83f90c1a194c4b4890127c34b341d287090e2e4efe40c92f1274f0a5c1d082450e3d491e9d392471a854e9e20a80daa48f096c1fc860d260542764a485be936b023409249ad84b602344c1c655274e06c218cc7c706311ef679e898287b3014c227431989fa12c42598d3b0c3e26b20d1c88d10f1058e45a890c81b74efc59380db277234fa07bc4430966491a06dcdd918460b5c84e8411277e2c9c307883b1a2e06ec12783f914d229945338a6327c2194c4ae895f12d223a444b890103e24e2496680db01aa2eeca02816303460ebc66389b5063203dc1ef83d910ae1ef446d8340a77f376484e883f27e60cd49df540d8c3e197aa05c7bf096617729f9d09d107e4fcc69f940b1846104468b81bb049e0fe406c93c70246202c43a887710f6216c44b88fd03d610940d18bbaa81703d40798d2b198e14cc13f53f38a5242742088d171846183c41d8c230376093c1fc93f30ca5501607f83a525e2501414b809f050a0b82a04c429280f4ecc0d85405874a4bc414b8329065e0be44129403a5fa0e82a00c0a302714ffe07c84fea7e31f442f9413d9a4a34ac051813ca13b42749f88417279a331c9fd8232a7fb) (q (ReplayFast.packedGroup 6 0x53a63989360a9cf1cc43485311807211149888092914b2454452494b8dce4e5c99c49339266252aa72c19128a2538e45c81aca943528463454e180c60252a3fc041034e0b24a3f54df8d121d9aa6ec013003e060aa6dc6f5115153662798280a9871adca6154d7830a10543b654d581820c02a69c2150619207e415881f0e2d5306a608906a9a31adc24994c2a99f106420e94cd8de2033418054bda97a156a432c03706ca2192a65d4a3135d532637288a8a98f1a0426454c5a642244a425c84b25bd2afe1d88abea98722b4a60cf3d0db152fe45588b31092221406a8176a97b24fc45954bb8d9601ec15554b9814e52de00e80eaa96b140408944698d6e11a2a59c5df221152c635485a725a552be0268450919f4ca437c48a1919e228268cc3fd1a3152b60128182a9571b949a5487190e222baa54c21125a1306660c83ff184911be24986b700c611ba6edc04102ea376c14054a7903e209c3d745a58b4a52960a981829a1b34341d78bb0a947263c45854a1875a0ebc5c2549f88360f22a4ec04b29371aac494431f8a660c7a98ec53726395266203932aa92f1eec4b65495880e0ffc688416382c64b7aa49c6830902523aa48c27504e60caaa47c56f0b99523642187169d471cec7514de5805e4e346f2427b808209eaa45c6a91241522642393c0a90f20642e5524781f2491aa42c4ef1fe1520e40c88250e2d52063bb81910b7d504612d80f528221952a3fc09528fb212c14044a98eee064441b8257035a2224446894712c216fc32a84570a2e12a2a3dc1d70fa217ba9dbc833276d51e607d80fd005d51de3159475908a4d32a39c88b085951c63c783a2a8db20eca36546f84b6148c37b546d84b614ac32a546b83221ddc2de5469916a229aa33d1a51dd60b1485a546585924182a31c6a70889397e72f946320f20b148a5546385a60b348284e5f9d0e3aa41638e5ea8c3513c01748e78caa51744738968a8bf4bfc2e553d5a7aa4eb294cc3b3253151761d9818f28b71de41c754598b3a17ca6abc7bb0f72355aa2bc19d0b9951562fc8b80a8a7095c0d854518eee1e7294cc18f287d492e7b889a1249613bc94c544f82b6055c123544d8ad218d2a25c191287d512694a8f8309ae498a628c60d0c1e17dc6285447894a013405554458ac21712967d2cf24bd510e2528d16a88318343078607188d50fe41b898384ae260aa1ec255080e20d41db8428a87750ec5b5851b169d50ee294851d1b0d50e620c81cb048d50de0e583f4a86b1c4c0858512a6af064c9ab48eb91d623e235ac4130d6950ce0e58fa4a8631ccc3b5532f8c5a09849aa45ff837a17fc9974661849a21f444e866091b30364126852905ae4c0409148158396205214dc7131a76042c19788d905320a6c2418514a85f041c150832ea85b15842e4542b912622340d4542980c20a52a13c2450745509604681b0a8471ab49d7542183de507e11581a8a83b05ac12581ee8fcf1ee43f3541b8362223c4724899913207d2a0cc3651d2d505e306861918a541161a990450e7a17baa0ac049014d504e0ca839aa82313f4a02c93312c54fee0a8834ca7e706742e553b7a75a4edc3f253e181ea03cc67748c1906623029edd38d065d4f2621f843d0bd94d5e3be838c935b14ac4d653038e6616ba8a0c01f02f942763a68173204d41de84e89309eef26dc3484d439032206c6a14f6d913e07c20d1c1b30346047a6f3c0610d724c9a6f2c2f90659350e14b832f048a0e8269fc5611bdd34ee08593c89a6f215c46449ad875226b2698c07f05160b9a06bcdd901ad1976130865c9a5701249a3802e9a4b4d1c0524d17809a113a663c88d11f610b2639c1cd0c420872611c25d26052eee0a88182964f075c1f94a699eda459a533c6790d121daa29dc2fd0a7529960b681ec94c725444af49a38856234e0f88723913a23fa37bc0f50245164e41f871c89e7058c22243df908e1c7218fc8470e31035e06b823281b720fc13f40d781ae14fc69f80db063e097441d85371a560f7c12f80e7282a194c4b0895d12d222344a789010b26331c07f93cd026e345c03f8bbb0dee107c1ff81b11a8608ac41f940b09e51bde41d8a6914ca4b3483b940518e5164e06b853f1a7e036c41d825d07be5054329895d125a25844a180e704be14dc695853d1a4a1c0407c86f7265a13f427f8d3b0962115c22c81cd0c4a34dc10b8d3102c2110c2c985430be620842e243df81ae14fc69f825d1076308c307865312ba23a44698cc70e1203fc9e6832d1a2e0bac0dd83fd07be1eec39148d381ae14fc69f831f10760974611860f0ca6257c4c3889712ba24b429b8d2b0a7a34945348a6506621c0407c932d18e613f427f8d3b08b2191469b89a301a204ac072813301be24ac97f8d170832234a4d1cc2301b6268c20483fd1a86345c41f87c503ae0fcc18992310ffe1ccc14386230ed5268e06d853d1a4a268c41f87c506261ffc14382850c46114469892e908863d4a4d1c53f1a7e308c307825d1076350c9fd8d1712561eec26e87e6863f035c29f8d3f04ba0c7a29dc345005d0c7e06b853f1a7e20ec4d18c2301ce5054329930312ba2334496831f198e4f3468b83ff0e450c7e06b825f0a6e34ac06d80f9265a0c7c37b8d3b05d6189c0e68d4307fe14ec68b49a381ae14fc69f80db107614dc695860f0ca6) (ReplayFast.packedGroup 6 0x4c00a8031001a03542c392c481ab004c00a8031001a161c96182cd0d264b7c4558f8f0b0e19e406984c909f21d44875823281a7137494b400da03a394433c86930cee3c04069800d0cf21a4c7d180d520091bd631881cd0c7119d6318863906ab07342f940d589920b3496f88ab1f1e13e43a88ffd09d21404806400da05a3e9c8048725059a370c26584c9115622cc2e784f91f1e24e443587511ffe120c28085b9201e157c24d8117001a024a069c4dd203d020e33d86790d2619dc0188017002a004c21b85432a2e020c06980d51e0e3bbc78482690e4a1bd445588b10d663e3c49c898f13523be43cb8eff0dc622a435b8efd090616e433a8ef510ca3bc499c8def07a60d52432c67b002e0f846f783548f2f132c26485cf09f2155c3a885b909063bf237ac2cd0d264b7a06ac0d5203d19d61668725029652f443240d58cf619e4349867701aa3e8c27482cd25be22ac7c786752022137480584c90a0213e43a890008ceb0b3496f88ad1e7a19d426e8f0d0a863fec2418def06a119d639282cd25be22ac49c8f8f099613242e784f90aba155c00685b9090654647fe40d58cf21a4c06a88ab1b8613a47cf8f9309ba3e7426584c90a02173c27c8f9b2a021adc24980631276442c23640d58cf23f5c49c950109ba173c265900481a719ec33c84371cae390472c8e290e4a034c98788ab11621acc49c898f1352393406a8e492a02173c26584dd1c9d03561a983d307c252ac72240d384d219ec349836506ee0dc47248e4d1c960d441a9839107a60f847218e450d721b949cb94aa810719e434986770062005c00a801301a6020c7328725028e10dc134837b01aa38fca8a855b0aba16e42e78483099638cc71a86b70dc6174433a8e3b131e37143a98fc30fa637a206acee106f61c940a3930f115622cc4588939110a263c2ae8fc30ea626bc2e781db0fa618dc76e40838e4a051c33d86790d2639b404180d506f60b3414088ab116622c449c8885131e15747e187530b9e076c0f287d3099618dc368d2bd09ba4a4206ac725028e19e43498677086e42ac37a826f06ce1b44442893f1f86294c03180d510ad1bd6274867920da1bd449d910b09ba41ac264850109f241a43a8c6b70926018c23646f58aba173c26584dd20d51b46368888112723ba2368c9910e4a1d443cb879921561d4c4658147086e3f0c0ba81e103423b54990906f11b609bc1a08343117e1b4437a8674917f0f4c41888bd117e1ae403082930cea0c543728301209122fe1c7817791c223dc21440838d2619dc0bb8083055a0b5416088bf20f63ad481f48bf8e4a051c33d86790d2619dc46593e506a60b0416a88bf1191232e1bc931903c626444428fc291933c2c464893f0ab615742dc85cf0906132c4654f0b9e160e4472f48bf8926018c26e88bf099613242e784f90aba53144ad48bfa0e60e4481b40838cee1a4c0bb8725028e19ec33c808306f20dcc1a88353117e25044bf855b0aba16e42e784830996232c786c6b709261b62465d09509ba424245fc3d3070e232c45f8e9b1e160e4483d907129560f848214f0b87a640fca55903507c240ba529c55b0b72120c84940838d2605dc0a38679086e3ba44a088871f8605d468e808314a603540084ee98e4a051c76ac55d0b9e132c767d0ab1d07137484c4177828e10dc134837b059a05da73cc493250139b63928147086e39e47418f1b059a0a0445588b3116224e4442898f0aba3f0c3a985cf03b61f4c3028e6c9d6b0e441544e9b8d7250a2741c37b06f20dcc1a883531e3e3c54789838707220f847858f0d04d61ae416080610dca4d6273cce7906ce0dec7884e799cf20b4c1668f0e9cf31c947c18f1b1e8654541409501116622c42e78885131e3f0c3a989af03b61f4c736c6371efd034e0698f848db71adc24986da81a7034c9624535a61a21320bbd4bf0501034e33d86790d2600c400b801501a639b473c930f115624e40bb8e9b2a02173c26584dd1d9d05de0a38e6d261e22cc442817703ca3ba40f18eb503b60d4c26e84e901b210447678ed5163e18e429a84c89cf30d8c1ba8e9b1d6a47041a98e7907a60f8415a934b1d0547061b7835107223ab2069c4e9215a13749538031059a1a4c96f88b310d622ac33d867701a6124c94b90ebaa264a0a069c939028e0b341348031002e004c21b854301a6018403192830902120c28085070a1216e46f790eb0ab60aac3958f1d06aa4702069c0d31091546e1c8835081a7034c04955198926256aa5fc8b3110a05d468e8083297d545e80e92c3028e1a4c0188725258242a4134837b2a2a25542ae88b31162173c442898f1f861d4c4d781db0fa618dc95d551584d2250445a8954a64f02d43719326a6971b9496f93232695515e3c89456aa2719e433b85010902544600e84c8aa1f011414148f18506103447888aea65f104c997550d85fa074c1f7550b8cd20a0aa84c2930672235c45d536b8bbe4daaa83c99f0f395416352872705020d0409f88aaaa07216c47b49a3849e268aa80c14b0e561572a7fc00f068553f641c879d085a267e480899e91bb237445348ef827e23baa7dc839085953e633c86890ec953de3ec8292a973011ca5c54f5802e009407554f3804a0d3298cc5870e4a4c62a78c41908364feaa77c7990ea10d3e344834ea9db024ca75d35d0db1))) (q (ReplayFast.packedGroup 6 0x16c28c3c61105ae461c0fa55858e9205ac7f552f7a71e4bdc19455838902041c1945581aab201ec389947caaff073c3b742b785a20adc81e4b31907241a255fcb31157e0ecc1de8b1696632cc406b83a9159d50261de8aeea12f01dc1544e6fa12e3aa415d8e6ea12f0b4c15c90d2a0d30954a044f9ba12e3e6c1b39068a13f01340534f1fa11a3c7c26b909eaafb075c1fb5083a106427c84684d32161556603d82a69cb7396c15d8e68aa7b01dcaac52e38d723c4c004c0090db105de41c825502ed2146214899f0f410716411881b2a79050e76f92e31d7502063a4883101ea1904129879d133a265c4478935046a525c4b681ad036213f40a180b90f7205ac0b78081038a2142abdc3e306a555e612b9578935b063c4d655798ef2063c41b865512c255de44688e313320e340d683670f3955d67fa9023205555ce0b8874b070955c640d88250f5d55be41887490f3955b600a801d015555ae85482bb207155a612a851f2a81559e037806d0745559641b956384ae1952ab0d3910551557e28d9550aabb05aca72555ba60a0a4aaacc3950551555e9f983c8aaab141c03d848082ef05dca2e5553806a3982aa8c2552a81553e0aa8246aa9b084c057554ba7521952aa4c4590b7d551e0d6822b03d5551612e9540aa87091409b53aba75642fc966554190764f8c966553fa6ba024aa9ec6290ff554ee3cc92c49133092c44c5539903620943d4509b8a06044a844c7790f41420e84d908909b2420a84dc4d509d6426aa9bd37f0ca93d563a483b923a93c667aa84d51ea53c5e78c908309ba3c5a78cc4ef09aa3c62a9ac4d71eb54a7611b823f026d49c6938929d09ae3e32a99c15506a1218e01c849900c23c4c4318092aa63097c10b552f8a0645f2a96c07109010d0e3938145068554ae12f8136aa4305141a04ded84e637b25f4c58717d1252e21a894a9bcb52446f253c784b24f1a4dbc68d136d54163c49520a9df1a5ca77503f8b0240fa98cc3792631523e1b295048ca320c432848cb8d2a232aa3fc69f29a150462919410a8530dbca3f53df84b24f7a84ec617213940d634d9034a81700f496f50eb8d3243aa3d8c4190f61219601d8864a65b03e4996413d881e04f20e1c1c3281512d612c84b4851309c4144531d833250a26e1c0371b853a6e1608e9a8a271c1c2894c738f12523a40ac4111029266e1308c7285af094416b44318862266a4c4c26d13114b3641d92cca5f7040498e46458c8a4bea445c51d01ea0964995888b023d54a600c801b2701549e72f82c305a239a2a92c0b30dca0bcaa91c5df09955486347868d25fe00bc23b85caaa3f021c0c253f38f224fcaa87c6252a1d0e363bc838caa3b103c17b8a52aa33030405e832caa2f194ca0284feaa1f1584a6454d9804a005c099820b01d553260e685eea97f49f493d85d124e552f641288230e7e4e02a55c07908fd528e11e82390431524e00f8197292551f63618480a8cb20ac41286470336172ca2ac075048d50a614e83a0a7db0b3c16a9464a7cb4f947eb835d1f454f961ba835f20dd4e9612f80fd048d408e2c4858f204546fe16f80aca0031ae41494fd59faa0d941b190009fab3f541bd91bea72f3a8c1a9539384aa06b29b6c24f04b2095455b535984ba09545f55225a6b213ac26a9224a6b3486426c9212988b2dfc0b88c44a6970fec1fe8c20a6471bc4066862709954c7e17293158e0a0aaa987c70b0d2143fe41d90fea60f206c41187faa54f20f43d4492b849e24aa8e0c83728a10d063938340a1d7122c9cf50958e6215e2848c7332a3541ee39987669bbf01046ef8280a0e71aac16c892892ab09a44aa9323131141b63a88915922a22ca81fc379207d41ae0a88184a0930b6ca4e503f83ce1f7c5f4503785b24cda81ac2cd050140bea51828082eb01040ba48638fb2218a816c04529b1192632386491bd121b64368916a0231a6c16386d8a01f09b434a94c89fff0d441fb4ffb876e3f0e0d68fa7a76610a26cec5f71b393e7e18b95089f3b00940be485d80c221727c9c2131e8705440be4089807a022278ac6ad26d9207640e88290e2d3c4e35c806105820a4a6e1c69b1b853c4634d92de9e1f097441d93a508593c3624584449e171fe43b645d5926a13f22e9c5d50ba64c7a784c04905ba3bf603780aa9df31ccc77ac15106a53bc616f93d69ddf1a9ca874ee980d21b042364be98e4a2fa47e14ed58322095c41993a927593ad6a3e94e09cdb1294a574e598e660d4a727c059260d39360e087e29c970e8c1e54be9a7261d4a49fcbed17721d245f545fb927e17ec5f2861117d117ee2fd860517d9392620a87fe9c8b097441d87b90bf2101ca4c8e4383821f92720c317052538ee0a893409c6b10fc98a4e3386f60a02714c9071e7a4c2a6f4c07108fd37163bb819110720f0c21688fb111a25244cc81b116f716fc24987a094a71f440eb83f4935f09cc13882e2932301ec9f645138a5e144a328c63b0c121d1c328937f0f3924fe5bd945516f9236e42187ae8f6320fc3d848cb85a61b62464c069052522fe42187a90e2b209438a4881a98a155a432c37903c63f0a3cbc7c50bd51126134895481ab1bc42654083934a4b7a006c053009a016402b8031002a004c35484490896020c00685871dc6004c00a8031001a161c7c28013002a00c40068587215a) (q (ReplayFast.packedGroup 6 0x38e2b41c257077a587ab40c799257d59f61e1967cacff18a4a44567d8c1e4eaa09dc239027559361e18b7aac830f0cb264b5995d22d64b208b44acf732fcb208cba99972b5c58f96411635301e6038ccd2c82332ab3cc56b297959de67895ed19fd158e2b19380913f1ee430281bd113d587e3a488372c3d4f4e30793d292bf257c115889703d959d64a688feac6306443bb83bd2c6159ce1e582e6ace318742b3947a98db05b4636566f8e624402b36c741070926c630789b0ac6b1894b1a5577831e1de4abb45ff880a17fab35c825263a43f40ce947d10d21732b34d43d2ccf4cb4b32c93511fd598e8f481b123ae222424a892d27fd598628f84590caa50149ff565f849e1014214565d84e609c4170565b8ad61cfab2cc25b0a461952b00c6092c0156961dc95a4acaf05ac06b56558a324cb2aaac825033a515caaa83a2aca714e4119565184aa20e4a4c8613080e541c47c880d2c9f261c9a941b982d610140dc4b7b83221ddc12a883908124cac83488fb129226645bd49718c82070c3df89708373092c0dc8428abe717cc08983f6a9c706eca81539384aa20e4411881b031e538c9c987412be559360b682550812185c99581b991f623fc446889d0371227e0f7889f26a5538e0c7877929c5592e2b182390b9159260f781eb09ce136c92348ef91de10329c4c6192711591e1cf839d03320a9a09dc2450275541e1e1943d0e92541a0efc83704ae18ecaf195452a9625740ef885a8efb20dc3be5645815e3f7ab1bc8312c6d590e15582e6ac6f0944b1b564182da110c7f8563f9046206c317963d8eb61feab1dc27304ee0e72b1bc40b2c6d58e67d88dee837306e40d656378c221d24b0fd61f275925c64a88970a61f00dc4298dc28e1f1c3c98755ed84a657b2a9ad2272a6a486ab1ac567299157ceaf987fcac6702bc7f85325a40a4c948ee4fc384aa3f0a0c9c99903261d04a28563182e21d2ca71562f82d61e8a7e1c16b080a3f0aab5c563220317242e2819b090134c621f843b0b89239e0ce83a31bde21a613b843f0e7a1a423bec8e71a624a622dec0470155064e3be8193104620944a488e30b791f5e1bc90ac8f430d9c8374465abc625844cc895d0c7606443bb846528a2552c3d0896d10d21a5c3eb837922015216242807907454d5e9ab956a88cb095caf18961129222343bb81910b7e50fc0d68465006a024a9abc2c7290916f62de93570a860cec39f5485855e43ca403c7310ed51e8e80f94851e011e7e3d188070f3d58b63fc8768ac571ddc3d05527aa4e0b3c72f562980260aaab10c8332c41589e0868246ac4b183420391452655588e3258540ab7b097420295bcac431834326561f92c2257c4cc89870f3a58764069352ac370ee45cc5619876e035ab0bc4f11ec157262e595c90b8958566c08d710e96349ab09d2a324a2122c93c46bf83861afc99656118be608f42e6560f82e22fe2668cd091a163324abc8cd0ac1b05c40b68c04ac17095c0c793a8a0ef03e40c99076ac131d3406b56078a3614945e556058962491aaa8c3c32aa1580e24984feabb31d24aec507788b21df483b4933926613fab00c407275557fe4d08f70abfb0b1c1578e74abf75554a9682e4abf32094aaa82ab00ee1732afbc2c5215140f616982b9058a40f2afac0d90812222aaf9c88d07f223ec21441c58ec607123f3c81b104a1f9aaf8c83b04aa18348a2943cabdf189c9f755ed811a4282af5cae70a362b7aa71d4e30f3957a628e8ceeabcf14a428e8cec9137150411941f3823e226c0f9518782d6461aaf2c16b02e2303aaf1c8370ca90e2e470838a87b7009400f810c871723a41c5831707b523b6476811ea7534ea432755e184a605ac06c9186abbf06741d155dd89ba3b828c3c40b230d55763a4955cabb7095c1298afe90db018c237886d012557663f1880d0f39575e68d8d1d183634842fe816d0966401aaeac16b1889574e41986092759574643d811eab9f08dc2f75077a0ee13faaa7c1cf2a9e0fca850c1911faa42840d855cd8c2210249d555cb87960b8aae4c1970aed571e7f88ffd09164072ae2c5f50be13f560c88fd4ab87422c1628ebeab83063c1c6484d812619ae335884cab7b183cade55bf907656f68a292cc9f3711647cd4fd588b21ddc2df48e784ae239a7cdcfd51f3556ee30f85f0ab730b9414b83cb05d156de2029544a68b08bc27f4143a68a050aa5fc459297d54fe031953f261556d64158829104a0e8cad9c3eb048d56c641a9068ab5f20ec4c14fa784aa05ac2028fa7035d56b60ac8246917322e40d855aba5da3d3c7a284d51e8d56a641d9068ab4f0b94765c297079538f67758ecb09ba38f2ad1d5a31d9a135c71f55a5880a4eaa93bc4ef09ae49daad1c4d51d91262618b88c9260a2622ad0c6c108e1567e46490deab3b075c0e785769cf33b8473c92c0ab3700dc6e1849300c6214aaccc9750fb22322acbc19d074153dea7b88aaab2b007c0535593a4c6122c940559188261ffa467c8cf115d563e980811e91931b04464558da5363e2c26b926cab170564abd5589849e10249954f6da5823e0427792608fcf1d843d4422592a223e2111c1bd1eda1f9a0f9c1f3044607d20d9c04125bd06be0d98225035d5086126861105ae461c4b0895f022a223444b9420837308ac0f741b7836e06e442b558782ba) (ReplayFast.packedGroup 6 0x4782abfc1d32afd5bb6411881b0ffa1ffc314876aadd70b741e596e9a5fa0e8ab73c2df05b60e8299ec2fd07c24cf2b6ec0c92d7136766ce96dcadcb01140208ff0adc70b74725554f861a553c13a876eadc320e4214554f9056208c414830d2a9e5ae2b6fc8251a6217249c0856f2a095b76a0b8d9e9b3b505c6ce56db8ed61feab6cc02d06a55b5e3618484adab0c14b6796d387220b92b68d6d10be5575629d95d52d713e6e39983508a1f04042874c459f363112428c83910a15b462f885690c715b3e411830707e65ae2b66ce3b081e3bd2b65c6b711955b2601b8854a4f33fc480284d5203d3b4603b93149d87018c03090e489233b44248849b091e3b0a248cedf092249fa768ced124f2124c95156c7a4be3b74246927c9a43349c69185f91a415b1687a8317224d5b0e891831721e15b061e589aead7f20ac41484f6ad7b48d490b84991d5d5ae63758300ad6f3b44928849925455ace00a8285263557e612f80e7026d57560128352aa871b0c23e54e58472550aa30ce4b05cd46c61af91b0a35747547ec836723553ff641c825529c93e6eaea817317bd0b86a2b83cb2bf20b82503c8390371056e411881b0eb61ff207ec233277203f407291030e061c1438381330256281c17482e52bf63ff421c948b02b6113a5bdd27d2576124c76e415b904a039406f827328be0e9407380d1105620a41e592e1072a0a7412393fd036a056c0e78087060216cc18685f507f24eac5bd96bb04aa3e6c41c842911f623fc4a4889d03e25ae27fec7072206145c50387052bf603f409581331ff935160c8818f1a893ff641280e501be0b94139945f05d20e949dc80e722061c0c4158829079651841ca829d048e4ff40e78301061a0fe40a195452d75281e07e812b0266145c9dc87070e0645f406f80e522061c144128271050e11445038ffd05b252fcb43d1ef10b247724dbd31d136d52fe97889fb1eef4c747bb545f9a62517a7fec0e5050e114413880df01ce209417383a51d9e0f2ca3092fd00fa3ff4b44546182865aecb4e9544940f10ec23e92ff2d0d27ee50380d7078627ea7fec2770d220d249fe4c2d87f610142038c2c96f72f145be81bb16f530ae9a58d5f1856102c68a4ecf84e20f2c16c819d28c12dee5f58bb916fa20e446941ad8d72439207ec7070e0a440c5bd8137268a03ec12281390a7e145c94e8703021e06b407e8c41861e0c4c207830081fb043c881929d0272145c29f8b7b026e091407d87070e0a4d140d680fd26921c0c4128285050e11440a18c4105ce4c544db938113fa2a3c1e1932498830a141438451104a09149a285cb01f65a4c41183a52d1221a42f98c4102c20544a3c89fd15062a3454281910bee09549d44c41842e086420a907b0b6a18c20d6c8250b961c1c38182ad18820b9417481ad1b270954127825d16f9310641285cb050a0a1c62084510286108412e96ba96f704e429f8517253a440c38187050e0e043c1568825049208e412f96870b96310417282e9035b0e94145831307f20c3c08982eb10461bec5bd8161015e5504b5d81430b4616a42f981ad1b0e364ca5f8d98835b550441c842911f623fc47b888d129224d446696b7035a08bc0c8832319f92dee71583a505160c4c1fc830f02260bac37d92e12d662dec34986a91d9e0ce4aa08ffd2d772f446be8d23186e35d441c955d83223f0a7fed5411ffa3e6e06b8d871f36364a7fed541107210a447d88ff11ee252449a88cd2d6e0c8cb5c80f91ffa34a2767c8d5115a4b7c7678f1a96f70fe437d8451002a0c04208954116f62f446be8d23186e35d46bf88392ab92deeaa08b7b01ae314c5f58d9f106a3ff25bdd541107210a447d88ff129224d4b5b96b91ffa34d45bd8d40ad7331247ea8c3c9ffb05ac7d3901d09263ff2b5bcbd90b7e2f82b59c1432a822f44691962f186d31069a48285050e11446209381028627f45468a8f2d3a59f450a568987960b641d14c41850a0a1c22888250b961c0c382814318825acc71d9689264a1e8cb5a8bd32baa035ab5ac3c307722ec2b59c825073e5ac69789324ad131cccb444c41850e0a1438187050e0e1bec41283a507960b641d18349068e1ccc434817d0b6a31046be96af9872035a620c839188235d45e88d6d2c62348a620c70710461becaa283f9292a48c46208d26ad0f2094a3e847d00f657ec2e482e7050e5a1c1e556ad850e1aba9a4c27504e20c3a625d3490d8612aa61fc4052cbe1c8e39181f4987320ec12e9541080a305461c8c4b2cc230fab55c31107e60c02626c8351b3d2a5e54b85191519310612e84052d42310461d966118995aa63b193069eab101c7aa56a7849e1014b2f872303d5234e127840511a6597aa30c82b1052209403e85cd087e51824b8cd911b2a18044b856a5980a102466456a387fa32e2604c40507f63022b50c405080e305ab4fc3f7082d5a4e37484c8ac875a4cb21569d942a1014527569b8e664cd26adc25d2cc125c66c88d851a96356c41c877912e15a6641588292d2f02fc05e8246ad2b14a428d8af6a68b01d424045bf8eee11649a285bead271b14173569196fa05cc5dc568f8dd245f2499c45912665522b46c28b06455a2e21f84390b5d5a2643485b4acd71c0c3828707104a026ca96968905c659ac155568987960b74a2b819d2d0f21a41d156858932))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c41d8b4f287657c45b7841522f21ffc5b385f5280b4cb4a028652a6b303f457480d702d6034407e95e710764d62af4c3352bd1563eac786529a170cd4685562fa9ea017ab0dd6b52c324a92b08c3c3066a586ab03cb450a322d3a8f2c15d0aed3ab6756848d23c9356e06b8b2516362c1458e8b21106e356aaf3d5e7076e0ee456755e781ae0f0c55e4a3b8a322d424fbc33513ee28dc51d83c32bd9572e19a95e72aa1568603495a0ab53011c053554f8e921d2c5ad4b0d967e2c345a5965516b9551eaa3840708122b5aaa3caeb080a2ca2a98c33504b25b845b984091755291619a8a44aa2f00a40755387866a4e1c42854e3866a290aa5bc33513ed50ae19a8a32a7cf092c0b59546a70f1ddc5d14955862e25529accfc304565a9a9a5c335174d4cd619a8d06a54b0cd45d4484b9096025293bd1bd066a5a8466251bd964a10145735119a4a24a9426a928a9fb7054c2d74e498032009c0754d878e0e03f444d4d5d904a26dc1cf96d9270130e61728563053a04325f1ceaf022a3d5a5f0cf6b09263e025ecc3cb104a5ae497e83472d112ede88c831721ad2df6671833516852a5e00994b69143208c40d963c8ac720ac414830f05d20b941e583951b0e091a210c1e915d504be5b58b6f0c222ba2094c5b10b6e1cc499a40fda77204bc07e809b0252357498a80e72d82097c051809b0e0e51f404f882507960b8c14393e7047a065c2e28d310ac64e040c1856b2a62086420a8630825308cc07e80a3152e04bc073881b04be1c1c04f88230df6145c4508fdb047a06540948b7d1c9210825becbeb07722ee2210cb7d2d6a20dc2108bb696fb2f4c5d48bdb17c62fbc07c8459106618349ac95168253145c05180e701361c1ca3e8129295e4c9416f8c390626044c1fc954516f904a607385170146026c383947d0cfa0a1c61c812902260fe420a954517a22f645f0893f16fa1164354928296fb2f445ec8be108b23dac93b9242952f04bc07380fd152e46f49dc8b7ca37b209413a827304e209dc61c813b07452df611980fd025e2a5c073809f00fe3f6c0c4823d032a2df40c191bd2a612df66a580fd014604bc9c394af01ce2df434696f30ece4decb45821326952df607e80a3025e2a5c9c394af1fb60624073807f270258fc5be83f926974d2c189538781fa04bc54b8fdb031201fc33e8287025246f61fc841516fa352e1e1961896fb2cc45be888d26b206c25bec8fb04aa56a4b7e4563904a17146988562952f028c07388a092672a5c28d852514f5228697883cb000652bc992412fa77204ba211c823104a5842097c0fd025e228421182330e0e028c37d85171fb606240ce8b7d1a962f445d38bd917c203e43bb89329a97028cb5a825d106e3f6c0ce87070df62ede1dc8bb6978b03e41914bb7976e2eccb308b9896fb028c7ed819d026a04b4098851701361c1ca3e809f105620a45be94af264a0b7c1c984f718720c4c08983f92a8a2f445ec8be1177251243d184591e2e0d8c8de4b7d9fb6062409893490a2e1c1c04f867d050e04a497e8c3907f20bf4aa28ba716fa2f645e2824f2dc2190407c94e28847228407e812f0e0e028c37d8beb17a62dfc5d48bdb1a960974b0380f90846183ca8b845917c635760ce8fdb0465228611988a10786357299ec48b2615357607e812f1fb6062409888a101463574a57932500fe0b7c18983f916613f6e09a812d026220ac41488252dce091c61c83131b0f0f9cb6e4d5d81fa04d409688a100fe19f41438c3902520fe46ae8189166135764158829048e0f9c9c348a181fa04bcb0c82330146027c098812d026a3f6c62988a1295e035cb5f962e9143341c3838d8701f219041258aaf02624d2409a812d013e026c37d88250cf60a1c61c831305d650ac171933d05164e1c6ae8323031206ec450542b84962abc03f882505ba035caea957b02d65bac0c482fd285606ec6ae4fdb8262028c7ed954f0146145c38386fb2cd65abaaa7d4af26970b7c9924fdb8cfa0a1c094898387f2145caa2412fa5e2260a094c31301be04bc094954e987304c4187498381fa260c6a58707014630e45e88b79106e581cade8bb0987330e407e4d4b8e0e2fac5bf8bdb01462f4c28f8d45907656f406b4983a5e2260c07e80a301361c1ca3e807f2df6351421c82330a2e352c1fc831305be353cb4e4d4581fa35144c14c3981461c1c04d9315187252bca3e8fdb2b953516b7d934901364c54051870728fa027c03f88390466145c61c94af1a960fe418896631a8a5be49f382fd2dea4d2c6a94d459a8a50fcb5d4d4baaa22cc40c4818f03224f9c6a556638146026c383947d06263f6e16f8d4fa3ce480c24591dc98730a1cae5498381fa4bc4051807f187235246be818f1076260c1194c39987204d41194c39adf6026c98a80a30e0e51f404f807f046604b41e596bf05c60a1ca5780d7079608cc28b87070df6095461c8c531a9e341c6c3816b031e598cb77848b1fb55bf69958d9e98731c1c37d883b18725bd49f356fb826208cab7cd2ff27cd55ee4158829104a0e8c12395ad2af55bde0349508adeb062409d89838a2e260aad6c82b10520554ad656f39046206c20a87ff0ffa18bc3b54e49882a1ffc10b862f030518b6411881b0c5a3922b78c2fd019d5bbeb77920ca70f20ac41496b92dba4e1ab77cf4d09de) (q (ReplayFast.packedGroup 6 0x1da46658b3d213a2b72b35c82305d20b94b3192e1060e5a7ab31c2e9061a0304b6a4fd59faa08cab2ac8310c7e1ddc0c881b111122234a4b88fb287a2c627eac5f501fa0344b1e88232bce1c0c383917d2b8a20c40889625152e392441588290a721964a5c963f2c860ba41728fd525c20e5430e96990ed203ac086801b00a6091c35785e12979590e18482852c8603aa7eac0fd152e1c1ca3e94b92c7e4fcc12a80d12c7a579c4119655060e0c2420b82e525c23f541fb5655952e1c1ca3e93f310460344381917d2b8a20c412a964301d6014418696d51fab06d4aa396e111f623fc4a4889d126a07c45868adf1faa2b72b21ca970e0e51f40609699061a0624143892102862c6c7e18adcac7f0f2cb2155c584aa2bac59488392a8e05acb2f96a711fe06d40de889d16d257140fa563d95d22b3c5b780d704961c8e0b5840b0c321c8ca1e5625a4ee2b345738b2516da4db4b0ed43d02d6186439155d58e9220c412c83b92932267ca285517a69a230c10a876924714e6eb0e956ea6b308549a649e387964e6a3dec0bf07e9119628d8b5082231c1438384650a5204444d789e301a21ef407480e12b7a258c43d935900fe0ba418482e7050e3f744128703297e0c1441194372a2d56f612d95e293c71c1c2328529022226bc12d87bd106e192c06880fd0caa258c43d935900fe0ba411989e3287f5844a1f535984b6047c9ac80f501e60f0c5cf5529839a18942f8543f84b60cd4aa096a1180a573466441118222038407483a508ca1ef44118825287e09c418482d9050e0c141e594372a5257a4b79868d0e665ba2a94c25b106e1954a8bc9691202518612d83352a82512ca4c83fb19b1512e65c83ff199150fe06887bd0e0e11941d2825b106e19544b1887b26b201fcb318110936320ac4118829039a17c4105824683bf0cd45b995bd1731044623287bd01fa26c4119828504e2034438383a504b620dc32a896310f64d6408889691202192c13280eb13c65a640c483352a62077c602943d182d26c606887bd0e0e11941d2825b106e19544b1887b26b201fc32580fd04ca20ac41482e507960a741ca9699021a091ca1f870701a2096c41b865512c621ec9ac864b1362512c1fc95448b2b181c2ca544b8e06208c40d830d0ffe48c4a6a81d70c66056c3b19528936306d4088825b106e19544b4890112ba18ec19a95312a82216cb5081a113623012a1fc64b01fa099406887bd0e0e11941d2825b106e19544b1887b26b201fc17283cb072a5a64075535984b6047cae880f501e62e7a232cdd908c9275e12e865488cb119438387030c9603f44eb80e10992579c9ac82330a821294b4353a989aa47729acc0fd0f7a11944eb95e7135e1c1441b882305d20b9c1848287060a50dc7ee8a4584ba4f8c5224fdd81c203a4411881b104a1ffcb7981ff04164d62522c25d2a82512c59483ff1631275e23289af0e0e1ef432580fd0df6579c4eb823313c60b8c145963e88cb376423249e3850a545c52249d784ba5952232d43f01c203a41d287bd01fa208c1e593a913c609c418482df05b20a1c182943708ca27444e189d704ae0fecaa044658e061c1c38280fd055a208c41292fd0d22518439083491f623964918846515a23f7455e44658df6095caf1895d12d224b4480846508ae5894a25d44b2a81119624386fb104a1734232857b08aa12aa232c2572bc625a4480954108ca512ea4c83fb1671119612b8837163a119459049e381fa1c1ca1f80e12752598c04e810d00fe0f2c1d287bd0466128c9f9963d2baa270ca2589e2ac7b2704a2589e0abab0f2c07080e9104a5bac01783492b5a5754b1e56638796038438380fd05ca0a74086966181c259840e581fd2d720c32b30c2e5072a038441588292daa091cb1ec209061950fe32580fd04ca09741d287bd106e19544b489012cc258f403f804701d65a640c4943f156e597c55e56619c92192c12e83a5050a08cc0758029148a5956aa39540ac7b03f49d494f500be0f2c12e87bd106e19544ae892d0c9609941d287070df60b9497083952d3203ac029963cac7f097441b865512ba2334b2a865512d224044ae88cd2cbe550456a963f15bd59565828b1d2a8258fe07c83f906460bac186563d8956115cb1293e52a89589658293ff1639588e0e5840f07e557a6411881b06121ff2ae8c8370caa50fc4b1822f2ba14e6e17482e300de4c528c3d5ad005d45e63258b6f28763f7612e883b2c4937e63069144948b1c0ca97882310360c24142828724621ffc0759381017e3f72097c64b16de04bc12e883b293223fc4b2943b0ca527b652289ec8f7b03f43de92a5159d1ef606b864b01a203f441588231052206c41291790f7a03a407094e3148a14a438287072be2342c20a82330ffa1ffc2a094b10bea07fc1058fe1230e0ba417382871bf24d664db8fe2a30f4f8412b807f11d93f8e41588291da24e6c1554fe1905620a41e592fd048e043403a934709553f760ad87310be618ca3dec0d7076e03f438180d101ae45e43839187046654bc3e99359182a05ac15693a9090e53d402f8fe31fc23f7437186950dbe1ef437c53a981fa1c1cb118232a6b3035c8bc8c1502d603441d282330a2e183c4afc2570c9e257c9d45187982a095c68595e9230d305619a8c14a2f3095c06b864b01fa208c40d8b1326b2) (ReplayFast.packedGroup 6 0x18b45d592a5066a2cbc5cc4bab866a2eaa6aecad115762b145658ac10c021afa445c129022209bc130870701fa594c4458cd9861207f466c95a92c4a571266cc82b10523f725b3d67719cd222e088965302521c0c07e82610c5a09bc4d894d5061a0a1c13c82711da22d9c411870722fa239407080e901a2209419a8839078633644458749080e50f447d88f911be261c1bf9573070a0cec0b08fe1043608f4b448d5c9fc317d431587e50f76334a445ccbd2896222c65d4cd9999233c46828cd909660fec9114ed196ce04a4088826f04c20384074870701fa20ac41489ed29c64bf4768830903fa57147eec29d268e0b92768c12916ce538c088862d04de038407480fd13da4bf468582612ca6035c381870701a226c4a6a8407061a0a1c6ae83a519ab0cd4672888b19dd2d9e094811110364d645b34b0d84aa20e4b708b3911f623fc5918999126a1d245864b6781fa1c1c094881b022218b4411870322fa2394119851704c2594c55f95e704de26c428b825516722c8c597c4070e92545a591cb05163a2c6459183ff165d2ce65948b1516a22ce45b483fb165f4cb4b3296e0936320ac4118829039650dc18289b1268e56a255fc0d7169e2c4c5b7966916cd239631093ee8b9b47248e984d5239909be08896530252098440d80fd105620a42e696732b5209bc9a345cd903604a408882610e0a3f8c137c1ff2699044608880fd04de11de9a58acc84df03f4088881b025223944b880e101d21c1c411826f25fa173420a823308ee1ffc2a0820b03fe0274ae245cd825203f4088826f0e061c1c8be8823046611dc28b854109464fcc2e648e591ca279a2e6c72312962904667447781fa1c1c09482330a8203a40708111103625c41378823104a11dc20a87fd0ffe26c4105862f03fe52c413882870ed63f844db44778466145c09480e901c203f4088897104de1c8c381870722fa208c4a588e525fa11dc18481fd04120b9414e95c488ef03f4088812912e209bc07080e910461c1c381917d0e4608cc28b894b11ca4bf46678541104a26c41438305270250dc4db96891f620d240178a4108ee1732520c3351a12575467e49b185d2598411f966292972c445a68b6d164a579ca1e965111fe2d5c49a932d2a522d92472c335147d09be472807f01fa044409489710e461c0c383917d01c203a406888230df6209411985170a82128c1e592f113c626bc1848287060a517c9c094370e4226c4af48733235a479c90291cf240647bc889826f0d6e1a541ea894a936320e44d88253165e3044667811f2aee21e24d8cb6d16be0954b2a497193d20cd452048e5825259cc139870511ca10541e589e3050e3f72472c0fd0e0e04a4119854102221c8c381917d01c203a441186fb157e2cbc1d983cb13c658fc4d782e706120a1c1828023003e01cc1458ed1286e0d344d8945d11ca23844a6899710723304b6f8970999f0cd46624cc1a8d651442a187412979304607a80f319d92cbe19a8cce957f2db45978abf07962c941738407051605da391d33516d5068e02380ea825308cc28b80fd152e04a4383811101a21bec12c833503464a945d38b7317322e7c41c96112ca61014b2f80f5297251f45ce88ff2c7e21f449a811f09fe124c9f99386834704a419a82590e061c1c8be811101a2208c0d19653266a304c66288392c2205ac61f96a70bea180c0da85f11a01068e09483350e4603f454b8707297251f4b1f81a3182a303460596112bda4fcc60841a3866a096411985170e061c1c8be80d11046206c0d188392c2233040b58c3f2d4e17d40da81bd03761ffc2f8841119a933063838cbd197657b49f98cc0987f05ac61f41a384b24f8406b8ce502d60edc04681a2925714e432d472382221c1c09480fd0e462a5c0688259066a20e4b0891bd2c3a07d4a988b7317322eac03f88ff0c3258fc44e88d3125606d40de8b9b2cd62e94184830514a5587638380d12ca62b8e5718c17181a30146058407111702344454ae3907257d4b508ae32cbd57d66648cbd19760234afa51bd998a49dc5d38c132c3a3422391c0d1182a4a9468580d7049a1c8a8dcc89711f250f20fac33516e62eacafa8b9e825303f411995e7022203440fa81290a722b345738b2526da46f4b708ae391f623fc446889d27cd04a60fa80fd29ea2a5c09482332bce1c0ca9785170e0e0344411881b297258fc57187ff0ff60fe4184841129163964b188ab715762b1455e8ac110724db4b709083037623fc46996a7126a0d8c92384d909a646e2b18ca9728fa150412a881b10461fec3a087ff07f2197c9f982372b7620e4b7088fb11fe266449a8b0da8a22c32571c70704661504a5c94f500be03442fa86290c3e196441c936d15c62adc55e8acb037a234a571ca970e0e51f49f980d12c7a5894b4c95c501d606d40298ccb1072234c570963115c558f641c9642ac4b0ba41ca82e4ab8b20ac41496992c4d07d607e812929ea017c7248111159e27b45b5965303ea3f5631481c511424e020fac3d916b104a607e95e70e0e1c0c08880d1104645f4b12963d02522adc5688abd10724db4aa396e10c3223fc469889d036a06f40fa8acb02e617c430e8ac6825303f4068963d02225894a7a805f0e061c1c8be8a972bce208c40d95c51faa196c32f8539046e51f4a5c963f2cd60a1c49081290286))) (q (ReplayFast.packedGroup 6 0x208c40d87ff0c5202bc2028fe68ac7361c0188703022203dcb59934901fa27b47ea80af089e2d6228fc2550e0e035c56b8b05163a274458c8fd507fa06ec41c8429163e23fc0b6840b913a24d4b2441f5822203f4143830f2d720314823856281ef03f408880312bce4d243838823103610442b592310ffe0c4c18885f5050a03dcb768629022611443468733015e07cc14a83f3036a07d455b8acf157a20e497688d283eb206c41187ff0c522d64665812f15c22b640b89392825f05ac9768ef681ef00c440d882308221ffc2fa80fd01ee2b3455b8acf2b4a2af207bc0311036208c20887ff0bea48c4088856b01fa579c9a487070e0a1c0c07b812f107206e457389c515be2b740f982950a3e1df456c412f8df620944e88d5b2cde1a4207bc72315d2290406b8b45080a55a2018c12f2ca6102c0188111254a07d420b83111756119436982eb01ee23a447b96112a6115ae143831283eb08cc0fa8031081652dc382870302224d2434892a50eea0d1cb08803108164a945d586d3066a20c43828b992baa036430c8ba311a655540de856b17491dd608883cb25e2278c142845126491dce4cf956e83eb102c01892a502220a1c189830f05fa0f9cb0882870466102c19a870702220c3c089831313c600c420592a5175620c4369812f01fa208c5cc81f501b2186403f88d3187206f432c85f117491b4e19a8b728bff0cd45cf4465866a2e6a205c12f2ca603f40188ab715a210249b68acf106227044e1812f0e0e1c143818825157a579ca4c874911f623e44cc898708161a44ab79451101a2b249a98adb0c2e2b1a205c03101fa2b449b68ac32bce2af4a4c88f7119a23fc49a8707158a2aec07c86fb0466102c28b93c515910a56382870302222094189831103e60a1414382fd1eed07ce382870302220c4c1888285050e0bf45ec86908317029c1724031806203f409781f3182a1c1c37d965304a60f0c19a8839182e282c5078c0d180a302c07a8749080e50f4046852111f623fc47c9507166222344cc887d126a261c3b98775031606340d7879f023e13f4aec816f0da64c9a0f9c7070df62ba456a8aeb15be2b5caf3954701f250f447c898711fe24d447d89991072541caec880d26a608cc28b81b789b213f2018c1f3036e20c4018812f0e0e0cd41e196532bea2b8c08a8fa6836f07cc01883c3066a20e466496a12cbe064e47d88ff111a22747d3811527cd00c60f9812f022203f42ff80312a8e579c12587071046590499588ff113a24d40db8417052a064c13a827713b627244e783f702d606d4b244295887e006c21c802d0d1a277c0be87670b69064e125932b11f6237cb2088310e0e1c14381882503261a443a4816b2aba0e0444f833b052a2b6c3b4967916a90a565a9967116b906de14a81b704ea09c41854295803600b434689d102fa1d9cac241b7904a1c0c3828707106259040db864104964cac47b88ff113a1a4414a8b2f0e9205acaae846515b64e2459a4b2f90621c1c38286fb104a2c7c58c8adb292e1ddc59042958e0a1c0c348824b265623ec46f964110621c1c411882503261d240b5955d08ca0e0444f8adb06762c9c5ae41938e0a1c0c348899912921c1c4128b1f15b62c840c98cc1068e2c5a0dbcb1d13ba2d24aae869115b62d2a018c1f30bfe03f4aa395e70e0e0444156867d0cfe0a1c11989e306260c3c28b841705d60f8417e83871062092c37d8825265623fc47b8935119a2d3c3208b5109fe10cc5978323051609ac03486c107460a540c492fd117a08d401881b6965f20c45978b0496a308bc07c8fc316092d3e4188b1d165f18640dc45ff81fa551caf381f3049604bc38387050e0620944f789f1162a2d4459488392dc203e40b5955d11f623fc47b8b6311be2274466840b0d222b6c3b4954f16b60e042ff833b2cf22da256dd56b2c96198a205c1110df6209414389e306260c3c0ce841705d60f84b4683a283e704bc38380fd1066290456d93e10a3a2cbc11980d7081605ac12585392c36036430c808d03e52cbe56d80fd0e0e04bc41980d7081608cc29c80d919a92b6e07e95e71bb203f44198409049620d421488ff126a23ec446870714822c4c07c812f0df6209427f845701ae2b6c5b085cb03123f0a56dc16b08ae092c0c8845903522d1403f8539095929065a7833519dd20ce6858b6e81030ef43bb81910101119605787691fd5108e7d89456825f1c1c07e8823025e11949a580fd0e0e208c0978465266a20e466789b1077a094c608833524ee2904a1e8c1319da23ec47f964102d6223449a8cf7113e34042b084230232046ca0f96a688471bec27f84fd08ae12c4211475580d20a52232c0fd0e0e208c09784650a5250fa232c25d01ae4a9460a8d0b0c2220cc205816b076e30fc08c9420825f579c0978b6b159a20e45b68b2515ce4db4aa396e10e9255740b5964111f623fc5af889f16ae237c44e8b650702158419d9389166e075caf9412fabce09740978ab7157a2b44562949911fe259428d82d6825f551c41d842911fe2594097955108ca1d54af5412f825e035a4d8c3351a1122e604681ae9117064445c94508eab20c48ab426f91d21d52094c40507f62b6a088c26f02520444130870701fa594c66c82330a2e03f409481112ca609bc44588230e061c1c8be88e50c5a09844d88d5d1036) (q (ReplayFast.packedGroup 6 0x4a607e81290e0e2b144e1803101ee18b4b2995e7158604bc28c81c51ab904a609483c304aa00c407b870701fa208cb2981b703be10fc21e89dd13a227344ec835529321464b3389e483bf03dc018881b03be145c9fc41df806203dcb29811126921c14381881b04c204a41e18255036e04bc0c68691038a03f4b5988390c5a1c1c4128b232932101c3a4950711f623e4586880d0ef2237c4c388c329264d4c0c185f529460864b6e830f04f20dfcab9833b165a5a2487e41c59036056a0dbc0f72ca600c4316881b0e0e03f44f88b47147604bc59c815b8c424d32097c0f72ca600c4088934904c21c1c41181cb081e50dc0f982170ad6044c45b95aa825300c407b862d0e0e03f4411883314822c4c12a96532bce035cb039499157e23fc47289352c0903de40d80310222208c41280f7082a15ac91887ff06260c44b79862f26460a14399845528665b74b5c80250306085c11c9689073e4bc4ad540f781fa03dc094812f17564a942058465080237644189611066a0964b708df9174d04be56895e7159a2b3c55e8dd91062101c306825d228a5b82094cdd9025e04a40ad8ccf136220e407b87070df61d246088335287a101c66b8ced11fe23e43dd8935130e4d4c0db87e282b704bc294812f025203dc12995e312d224041e19460825303f4094412f81ee00c438380fd2bce04bc6ec95e702b6208c37d81c516da2c445a6894b287a03e425885d511fd071641c8a4482b72c945948b1d16320ffcaaf412f8e4645e406b40f7806204449a487070e0a1c0c07e8823104a072c207943705fa0fcc2b58313022621a483d828506aa03dc0978bab254a52dc205874903e652fc7a891f509ba4842097cad12bce2b2c5668acf157a1d2472240f79bb203f407b8129025e0ef40888031081e15ac0e5882307e641ec9a480fd066a056c7aa840703e655444b8415b8062103c088934919a2292414a412f822200c42079349025d04a63918529106657c406b40f79bb203f438380310222208c207943702261c0c382856b03960fcc434835501ee579c19d93491296095caf1896111c65704aa88129080e27c414a8b32825300c42078111269203f44e88295162d03dea1d8abe806303f407b96530466145c018812902b64a920c9c0d927a5056eb0883351072077c5d34129abce2b3455b95b7157900c607b82330a2e03f4b298707025200c40ad8193038a0cd46098c092b9507160b583bd066a20e4202955119ae06ec06c96a68327333c1919611066a5a8caa2415b8e46305406b83b70c1e03640b5895e806304a401880f70466145cb2981112692208c40d84110ad648c43ff85f5032607140ad938103ea27020adc81b10461ffc0ad8733164e18ca0fac3bd140d0716088803108220c4417e8313050a15ac9a487050e0603f441289ed03e61a44a5f815b0a3d064e08884112692035c097cccf133e07cc14a877d066a32da094c0f70466145cb29870701fa579c12a8193025e07140fa8ae7025255420fac16b10721014b2f955111fe2c445a68b37113a24d40dd9648838b2c9456b8b1907fa5542097c0fd022200c407b96530466145caf38193269210440e2812f15ce2714abc829515b104be01880f72ca608cc28b80fd2bce064c0e2881b104610443ff85f5025e56944f4412f806203dcb2982330a2e03f408895e70326071438384110622044c189856b26921c1438181f30d22056c0578f15025d071620880fd02224d2459289d103e60a543be8b1683271c8c6a28ae881ef0444018934901ee361c0c992a50da652dc2058fd5038a11940dd9611066a07d430a8ba0838b03dc0c994b7022200c49a487050e06361c3698fd5038a1a4420592a51046206c208829524621ffc97887330bea0fcc0da81f59072036446941c582221c1c382870301fa0a1c119856b061e57ec20881f5299a5ae4b598659208e113c0a18bcd0c2a492a0c9cd8701ee044401893490eea227c0e28563032627047ea83bd04a60cd441c8c0b1812579421493b31171270619a8a108327044401880f71b0e227c0e28563077a094c41c840503265b822b1d349133e3f542b1499f866a28ba0e2c0310e0604443ba96b31b0e03dc383870501fa208c1438233038a063418795fb015e08dc32c94cd2d72113cadd90470286575c93c83352bc9227e018870302221dd4b598d8701ee4d2438380fd13da305406b8fd502d602bc44f845301b23c1c77d84eb09aa3c0c77f861f0989227e38181112d660a1c119818d061e1964a66844f01b23dc23bacd8701ee044401893490e0a1c0c41284110ad60c4c18896ed02b6113414282fd0d1a02bc5ec94bf052a147c2b18335180e57949c94563864602bc22683352cf5147e0578c1501ae311406c8ef688170cd45cc4323866a30120c6c11103ea15aa07bc11100624d2438380fd2bce03dc6c3818d156e270c55d8acf158a2af45608fd526da1014b7081bb158e23fc0b9840a831b361c07b80fd022200c4af393490e0e1bec12a851f0ac6063456a89c515be2b7409496e11faa03e447d88ff15c222344cc89350e9605c40d7879f0936580a0c6c2550e0e1dd41fc816b055a208c40d86fb10725b847e18fa7037223ec47f88f7045e063403f85f511be266449a88cd0ff61d041c2879f04f24c3c24d8493061e0b9427f82eb05160c8c584477582d6) (ReplayFast.packedGroup 6 0x15627ccc06308d53dde019809290ab00dc075810f10a93dc63ee869d0df10c8607c83209ebf4f5c33b8d0e9ebb0974adf4f558eae1d743874f5188361e1c4164f458e122e9206ac0cd01a93c0e29b80ff0e3e3ab603d8eac9dff4b641554e8b9d160dec1b28fd29def3d847b5848b1f013b46577808d17093b3e5d8808b16353ab636584809d2702440478abc96134d5c5844e8d8f1a172a745cf9906ce419a716d6151c5a34743a48d6e9d0f2fd40458b789cb7396c5508ab50e9629b272dce2d153e1d2452a4e37a04a3fdc26990089c5b1d1cb044df98226040c2644ddba342460426e8f3a8e6b1ce439a882c9b8b0dec6ef410382060cb26c3c72f0e5a20b26b0c6ab0ed91f3e88487cf0de20fd26aec17902f64e326adc0f9278509fe423853f04fd1e0e380828d26b5199e47d88ff12922594a4096592616199c4ad47818f061e043484d03885a08bc47d888d1a0534161df8d049a1709646854d578c52196a6aac7850f51351612c808b066e342ea39812487bf14cc38383de9a0b022c19b94532766428a681c253284934063af92a699e3189471a4cef907a1fea676c3c32145009e01384ca81331e142e54097866210244d140018132000404b4ceb8cee19ec88095c90aee007c2404b2f9d1e466424c916885632cbc15882cb057e40c266cc47d2a86335e363882c998719e43448cc291a352544684cd59d5a47aa668c991065e1c4caa14ccb908a197a661c7c32db53306a48802f271a01bc19742af855e0b0c8694cbd803200840544cb78b6e42542d84c7784b210aa468c3fb1aa90c86380924711a20c82639d4730245312e398857095bf2b7c93749e393c645a2622c68326892b6e56d916b2346163c7e34b2fa2962cbc8284c39a2d612647484c1580ae113a608c407106a390ca1e4c0d8dda1312604c62f1001301e41188170e2d2f66b1c90fc9757205c41087a88493092432f4ba7907217fe12e85fe8e37208c40b871a91a324d44684719908a1c625d2c8430e392e8e3538585028e376a5cfc0630d2a0b4c35b849329d92e6e961849325052dbe2c784f296cf35fc2048c3696c31a7498c4a0b8d4e282a4eec21113b92d763e295ba96b31c049ff4b55806e40d25a9c6a128152d463e49634969f1f14af74b4b8f22565a5a4c6cb2ab12ce6374952e966f065c6394413882650ca2e9c63d0ba52cce2058c4a85634314158906095832b041e08b32966b1b14ac04b33875a3522283c50728f92cbe15a90bc962f3d7c58b84e109d2133c7ae4b2d899e4762593c131094d2c8e00b801f01552c7637484c4962f2c5c26884e324992c5e7b384cd1ee52c4e00c802101552c36038947c961341748cc82b521852ba603789ec95c708f42f74adfa57216148154adb95b63f342c48fbc95b716342c5917095b30f045f5413781fe04da568d20305764342565c6c505492b268a3920305a63a924e2ca1113892b162cd8f14958332341d88c76957f3a1c8a582c12179299687f8c8a85031a6c24980630501292674a82cd20c529168fb8ea50936480a520ce2d09323d1251dd14b227e12647434a3784aa3712431c31710c5284681e95fd1cb513ce77786a7008a13ca507c6a3216d282e34f86992169281e34d86a10d4e49b24fbc4cd21d127b636282a690c70b0443149e3a33a163c7e249dd809e167c9d149db9d260b2c72e49cd8e4a1d4a4e2ce8f1387430c159905c938345d48b4848d1d1d26868ba8e8f092646624cfce8f23320b04861497192e23a348c6849922cd25c64b8849509363a2a4b8ce93092e45b24afce8f1173417416691988c1729dc4fe8a8d1502182c50a485388fa51f43ba88b90bc25192140c03710a60a024a5c277230d22e6a3e8775003e15da44fc06300c24302428c73d23c920ce8ba916909164662414c4cf09c245923bec77710a11dd641286c32202550a369d0150b063fca316cf3922d2135c8bf4623a32e45a4269917e8bff4f8c85145d5a28e46643cc919c8b77092c532456b84ba20ec9ec4563ad024aea28fd2390f3248d2232c7770b75102e21d843909550f760ae85b4871b0bdc0e5840f07e90e2e33d835285c30fec6b04295a85a18d2115c1d12da1089636096f683eb0cd465d41f38ace18e20c6c8f711d206341c541df906e54dc8e041c58dd2140c26241b7905620a437583012dba03141234193871a063611583dc825f0a1418941298c461fea07ec25b032503de3a38609276d00c607e80310252102c07b87070bfe03d4952862d175620c4a5b86fb04b2584409784072932119447d88ff11f214743dd8999126a261caec84fd09b24d4a069c0d31f0904467b8924b134213c4276924c81fb04a419a803101ee09843838705022203f4b2981b70786063421f843d0876006c21c8029004628dca15810d014e1474ad5808d13ee38dc76782e0831b06dc1e180f72ca600c4088934902520cd431682610e0e1c1438186fb025e5acc0c684510d22071426281df078620e412981f301ea14740fa84070e9250f4b2888ff11f224d44c384fd1fc257fa0faccc31972512c3008429044a070a0f9ccbd1aae33ac203943d0c02593c47c41df838a206c4128b67199233c468288c3292612cc67d876903061d2c0b8900a836f03dc0188129066a18b438380fd0df620cc52093e10a3a035ca1e88ff126a13f40e284b31a05)))) (q (q (ReplayFast.packedGroup 6 0x17e454e82611996396c91445f987522a849e48a9b087210f42fc9225247923ae1bb906e875319f434683a90ed620021d4d3c915361a34016801b211e29c41a8841314f20cf44ff81830752086c1308a9d07f64b344758deaa11f1a34016908f06a61f1c9b9508f887610fca2b8a99005a006c4ff8183043608e484792b9078e28929b9c83d0ffd423e0c8825f04c2277c6828a9c9e3f19dc34192a69e2f0f6460a82189a33210c1e84c2d9e2e3c7a60cc4091831226e60c8c2d1a310f96a7f83e51d5a41e484743e5a9fe0f942ed938b2732211c44d508fa9fe02b2845c2f721150a5614a863887cb53fc1f280ac8e6b1cd42bb4c5b866a316a745c847269937a61dc954487cb53fc74583e520f201c42de80ab00960c4c1fc864b169237a424083d10d022d2c98d8993081e364c11985172a813a2ea7f80710156012c58985bd07ca2d2403f843b1d1641e46f4848107a219dc3418b4b211e14fc4239372a11f264c6588b9318f220e40c7906907f20c4a83cc53704653a2ea7f80710156012c1f28b4907a20aba591c1d32de123063d494610f5d0fa6308825111810ade37783e906010abe15782b720f1192684c84d71e350f9603894ff1d16141c29b813100e253fc2408683108637a41798b490c9202ac591804b11b6527c1f2882c87db18343038ca087cb0f248dd835307da0f941854e8ba9fe210c38e8b0d8e0e2c3238cce8b211d098e131871888eb10ec23a94e727c554ee19a8c649437271c19a8a1aaa6f5a5cb134c5995de0cd462c55318d4e058a473c79111cd54be398876caa5340847d183651fad545e1cc95b2aa271e1ca83c83d0f5d53fe2518232a98b176cb4994c4a9ef4b7c4d286dea9bf19e4a6f54eda376538e0ae8deea3db13548f654c582260caa846c0c327dd422e20b831294171cc42bb4a07940e282c8468695211553063ab875d0d21058e0228163088952fe8548799215952dea9d92c0a927000c9eb547390321722a36c5db022551ae411832aa8cb3dec2c18f84a0031ae4a6042f38d8e1e14242400b862e1b94800800b05e5518616f949c9e5b5994ac44f259e4a0c5c79654538f0e0e8aa26c331066e2c2aa25c6390c6a177c2da543fa89a18e2a1dc22b0c6950ce2d5954ca84b147464a5421a1a20c5c889456f887611d40cb85c90ade1a4283cc2af20660aec83c42af858e0aba915d22b099a488aa0fc70900614ffe18980c106191c5640c871485eb0f54a7f82f4a05b1a9c81653f98e0e5b5a9f8c7850f5d0cbe07f832ea7cf029c02582e2801b113c006844c8a2304043838510a7c71e142e44d55a3ea35528ddc7912bbd44ee89d83631f99423e8dd908ea76f177c428455580c610dc7c788490aaa11ba440c88108dd4dae2ce93b691ab1404a5546d7918a235419c429185761ae434a936b062e23149868f3d05220ec436b4b9f80662e7a2f1c6ed0bc6132a9ecc5011d594f5606a8d3b098d4f4e0638505098d4f162f18c0ca78716a460a53bdaa2614042288013002a531c2404535862e14d29dbc7312767177c2bb5393852e0cba137c61927262254137830ca72706ec20181f0844718141114423884643f298dc015008e012c98d5389859a566a9c3c5a72c594dae18b9524a6a3169c78a4c19985a3062789c3171e25191e3239350a6af211c9fc534b852e0f42113c5a7024f1aa422a41218242089c09349a3906a06f430289a28ca717dc2598652a68b1e2c531c3d10741194e3298a630bb903f629480fca66b0d9c83244018cee1a0c3b641938802064a663c6810d120d4cb2341af835e095466344e789ce13947b352cb8d3609f2817c331205d49de2709276a37709e474591bb06c63fe234fc69f0d321a8c9655327a10e283e34c8a0e90e300f4141887101b94c668ee91fd0b0a3f7a987c67709054bb69f98b491695107620e88470e1220b296cc843078e1eba95cc787073d4a9e9c087168a6b14d414952a58d721b62288c5370a2149de22089a709c6137c7c451c1adf656a285ed01f24c616149584acd84aa0964566466791fe2594a3688fb1332252444683c3106e52040c8962b23823414a29869700c6199a83bc70120ed40be1d6828d21793f4e02c8fd2973f04545cf49cd8d4a40bc4e64997828e161c392855c91d3014c07548e1aab60bca36dc69b059a370c4d286da875753dc96f419387560cf43bc87bb0326265cab7419391c223a40c9524d839a0984310821aa4231e142e251f58ec21d643484711883a1c4441651eb84a24f520eac7310b421d920e8c1d503a13f860238fe0a3cb1f940e096e0a3a70704215481382d634ba260c7c90d2213042f846d58daa204a8e6c72f0e6253228dec1d70fa20fca61fc3b7187d4636354844c83a307440175187a1a638827cec0151f39009e01386909aaf21046ab51818f8a17ca80ac1d727e11f263e487cd0d21204e048881288a7015c2294813878a204a488c6a32029204e40982290462202c4884ddd919637728bcc053018603aa8b8c051125145962438450a2af11a46d45145847a1722874c8450cb5434e2c68dc0a18b1c1c5d250b79086355284ac8451aa9419e2348e0c96ab0dec5aa50358b123882815c59f26d540562c18445277a402631e863f0e4a155a7f0c0c3005d3f76a628fa69fa71ab422844698c8218fc2344fc3a77a3e9e31e863f028e) (q (ReplayFast.packedGroup 6 0x6c0be440b82fa16d2201c439087e18ac2d743e98d1a19f43b394770ed90d5e00d802d030a1a348098a1713fe10440b583532a5109fe07980f913a2143c52842238872006c8db8f431fe107c621e90990872421c26a90aa83874a4c26b8f80820310e420f921681ff10e421d81430816070c4ec8101142a07c406880ff14ea06ec9dc8a8d1076183c1fe91ea81ff102c0e189d9087203fc21e92490876088a0f8c40b020228540e189d9087203fc21d843d24923d8494e84dd09a207c4111c4b325f629ea0f8c43d087e29d454285f3154a1ecc548840327720fa454641018816070c4ec89bd087203fc75d843b2486018c21f9257087a492421781db01ce57e47b094e5020200cc26d80b50b8e29ec92f80dd150612cc4378a85109218942a48a80838710e407f8ebb087a49241ab840b0052006c087811b022a49447b080eb0386423ca1541c394f615042599373150903fe4e0840b038628540f883fd14ea03fc53b41f183e209fc1568a6f138200a421c801b087610f411140ff9382102c0e18a150c06093c32481f104fe29bc1ab8029003603fc4ec80eb27c650aa07fc7c708161a340168511146603fc17b8995153a0ca2288c40b087a4ee42888a8d14f624cc41d9404838719240f88a6f13820d5c205843d169e254c5428a8d107609742fb93ad12ba253c0e18a77102a21520e1c1c314f6423c42ac3132856039c4ec464983e209fc1568a6f1382102c548864910aa29d454283ff0f7e17d434248559382102c548864903e209fc1568a6f0c021a142038a4e8d0b10e421e843f20fe488c91692330d4e4ba410881630b0a3f9a324c1f104fe0ab453789c1081600a421c801b087610f450a8409044741fc90f8eaf24461a9c031885525d107c64e0840b07f2192453a8a770d0a03444dc8a15049e06f4301841103e22a4444a88350446253c26a92d68d0b102c4e0864914ea173c53b827f055a29bc21c843d1422492c20784110c6e15eca988c2c8c9327042058685142a29bc21c843d1372284492589d70c91284626984ed1edd275e35389c108161a1450a827f055a058c109868d0cfa15ec7859012937310e421f820f042a16c4540954314e11a16014801b087a076c4dc95a30d0a03aa4dcc1db04fe0ab453789c106ae102c346802d0cfa00a400d843f0d0a276407581151e363dec35381630af61614a3294d71e011a160dd83f91382102c21e868514664ee42888a8d126629ec41d860f13ae1c0407c91eb12ba135c4dc468584fe4e8408782ad14de270421c843d060e30b4a2486a70e125234aaa427f94de27041ab840b087a288450883370d0a27649d080ff04fe4f34afc8a8d14ee285412e83fd1f260c1c09c85172a820b3cad14f93a0fe0b147574a6f93820d5c2058a8f14de293ca15969d080e0fec548881514ed29be547840b1382276453780e72d392a3e547843d24463ad626a9236951f0c24537c439087a51244fec4d509de3dba4e0c4390876050a45cc5b50ff216c22a2c78725b10d5e205868d005a10bc21c843b087a10fc7479169232227048ba917f00c600e44de88b9055a0d5c82e854514de293c1a8913902960cf44fe897523321a6498549fd8d66212499c80b5220e0c1479c454586ae41742058439087627048b4843d22fe10fc8c8802d0a8a1d042c18a810b5e4dec9a0821109ae3ce22a2c40b087210ec4e08a4f1d1e22e48ce854502c22a3c8a383b713f915162058439087627045278e8f117210fc8c891690d1a19f47e2858513fa2a040d3816b0b62451c50a83c70c5e1d9a1abc40b1d1e10e421d89c111720ab48b4803922ea018c21f91910d4e3e4c8a394291f8a3ad4a2b8a8306ae46741b8858320590d5e21e917f087e4644346802d149e0d5c89c835307a629d42e88545232e16ac5404eb594de0ebc1d38eb49f2709e42058e8f087210ec4e088b9087a45fc21f91910d1a19f45278f930e82557c89c835d06c645647e28a8f14de0cf453a85d1232e16ac7854a8f874a10ec21f9457078e2a0c5478ffd13f9557e346802d2da60d427c9ca4f087e464421c9169003646742c1836506ee0dec540913922b23f147c985ae9173288445c955b8cfa006c49455599d763b2426a8ee0aaab1a3433e843b087a10fc26a8ec9251e49cc03193110af6160c3b59296aa9f47bc20f9222aa8710f421f84d30afa4a3a55ac02d29512aa62fa860d0bee2ad43cb8aa8a5d34ba47ab54ff887210f421f92490b064a3a8c0d16909aa45fa3aac6c10ea9404e21c843f0563404c93290210b0a4aca157c2af056114c62fb86be8a1f10ec21e85310a1d2a9621e843f23012a7614b83509147063c451941c94eb10f421f8a77202a2a1250cc43b087e063c0c88a7528ae2a923cbc43d087e1e5a30bca190c2e184454e4a19942e182450c54e790864e629f1c2f706154dce31087bea4530ab49b4508f8e2610ec21e810b0a2941be3c388da9cb708f411c821a9bd710e421f8a7895271e146984a79a55a497c2c192be94e310e421f92ad24be277e2c2901a9257211c49547bf839a4f22329c6130bfa2aaa1d4c3a9039a2a6c0e58a79047e06d47458a9d0ca6039c4ef4653907609743df8a711526148c3294a71887610f438385148bf310ec21f818f032217e21d4c3a914a917e6538945715310ea61d48aa1080e1a3433e83a90eda) (ReplayFast.packedGroup 6 0x10e400880ff03e20b6c86f82df23ba49848b4801b016a498c1818291223d02d621c803f002203fc0f882df07d2477201fc223087a00fc91181c3002100fe111801101fe10f41fc803f252e5184aa7917e807f10ec21e822324e6006c01f94ff0d46098c05a844484c7088ca7f843f087a4a3c392801b002203fc33e890d1212221c4c78865200a098c8f7836d29de4a4a131c2df262d088e26b801a83e3556c00841018d461a74931402983960fba00dc0110cfa006c494801101fe10e416f80291ec245a48ee8309020100a60088029151d070e21c843d06121922014c029083e10f48bf84d5233500a600880ff05be10f442c91ee8047487c2459234802303fc00d8029090e008c0538011087210ec21e81f10912122cb098131038507c6008843b005203fc21c843d24e649fc24a96130262135c77b4163ac26122424a927e816b122c949402d8c7e18f42af401182c600a42178439087610f421f92432492495c84381f1044600442a5854d005a3d8413184b90169098e21c8402816b00f413482c30506118ca34402d83e2098c0b1857b1569004613181630872421c0f8857b005a102c21c8029210e498c131816303e2088c217843b248610f4924843f24ae116c371857b005a004405a835688b71b8c350800f000a153c14183a91156116c48e84be881700f41abd4a91ec10046134835708ba11640088849128222ac205435784d212fc1ab8923123e118445a93210817542c2af43578022248c25f42638052058c21c843b248610f4924843f24ae421c0f882232dca404c2bd868d0cfa10bc21c843f0ed62a4c85e8a5908be151c1d442238af610e41118ff12026098c1ba87f9242d088e016801b030507c621c908702c6088c0f8926506ae0d741b1921728663fc21abc439210e0d5c201c6a124c50d5e21f843924ae088c0a5872b210e09a421e92490876490c014842f08065b9414188ab127254042ad845f08c20d5c4544403887207c4932843f24ae088c0a5908702c600a4346802d0cfa006c2d5840b23ba535c1f4c3e9242d07c621f843924ae088c0a59087087a492421d9243005210bc352836508063fc420591dd097a07c413e44bd887e10e492b872b1162263ca779260881710e421e92490876490c24380ff004610bc00d8f09014e437c03492610586123c7b0813124a10b0e13484bc844710e4843843f24ae10f4924843b2486058c014842f236e0b0c93284031fe2102c1bb92170426088a205c439085e00a421d9243087a492421f9257210e46dc161926508061a9413481630d1a00b41a8835328ae405452c8a5d08c2154c2058f61097b00f405a86ba881710e40168ff1003608440be44038e4a1a9413480410892051c45588b51272156c2ae845f08c2229c1abc4bd10910b0e21c816305863fc484396e50052121c07f868d005a008c33e801b087610f421f835106a6515c80a835720f6100c1b791dd078e02aa201c43f087a405421c9257249210ec921842f14ba29642a8845f0752498a1f4c41f22d10ea613486a10dc651a414143578872421c134843f24ae10f4924843b2486058c014842f0ff2485c93183750d421b8c52e8a590506154422f9468858700b421c843d0b5652a432441638052121c07f80230036029c0b1802d0872006c21e843f0586492492b85d106ae0ea42d8817d01ce04421d4c43d087e2a6c3cb93c90f7e17ac5508237102e197c30b4357887e10e492b802d003615ec2c081831fe10b0e07f8439087a044426984df02624a2a0f8c2c322d1058e014848701fe10e421d843d24be49f424492a102c604c4088416381fe008c00d80a6805310e421e81f1005220541ab816304ff497c0d5d29109aa4af20b1c0e704fe1efc06880ff00fe10e421f81630c1a17dc3038aab13ca2a6c294825b0b5e1d7c5548a01077a57420b1c7bf02c627a44f289530c0227c20b1c27f0f7e058c32981ab269a0fa440c8845080634c454f8aa12baa2a620d5cab30c022a9a0b1c7bf01fe01fc21c843d087e254c20a8aa70bfa0ea42d785b10e821d7c0b08aaf26d228141568a1904a606ac1de888f133a1e7c34d81632492174492b427f8f7e034452e80e713a209fc30085f714da254c530427f949e09fc07f807f0d1a19f421c925f077613cc530857b1bd6254c3b64357902a034401480ff00fe17d41088357149e039c4e8827f077629844a9862b04c629521ddc52904b623b213fc0f504fe29448478a2e86af2054014821103e210e421e835706ea49e21abc815005208542fa80ff0872215490b813124521a12131c68d0cfa15ec3b69012805300b421c801b087e098c205826303e203fc0168029003606148098a551502285c268881501a203ac09880a310aa27fc51283570bf205ac1dd8aa10c322262268c37706ea4082131c439087a1344324867d0d1a1dac3b680ff005210e400d843b01d604c4131851110aa1044253860a8a2310ec21c84a72d39134607f80290872006c21f84d10b62144440a80eb02622154437875f13f65a7405183d1113741348ee486f8d1a19f421e843f0ece098c31a90150a91215621c843d2456485a40ac439087a19222a4cc191135144621f843909a216c421d85110a9214e42534649a89227f492484dd1ec1152607f802300364ee405345118ff210f421f850f8c6a405420b44d1805a))) (q (ReplayFast.packedGroup 6 0x45ba0c5c01b0316268e29782328eab14bc38e40818a52020227cc27704e209d4887904306ca445a08bc27704e209cc3aa408589f24674042808d06ca0dec35290bb1f6e05f40c1820f0af63cc408b913725be54c445591331f1e3ba498491348f0709dc1388782928f09dc138914f20a20d94897459380361c1c335868f0b26268c33f89470ecd268e00d8707067a2e942978a5c8b27268c00d8593138e26fc52a8a2a937f1c1c33589478fea1c5a3f5c25b0245164e28b801b0e0e2e94347867f0b261d9a3c1ce5d28323a123aad0bb20620d94864467d8cfa251a00dcdd90035077e2b085c6831b3f347db83651f21006e3cf818d14b219ac1fc801b0ad6279a00dc66b0036077c20a8ab080371e0c00d866b07f202063068c22803719ac1fc802704e209cc54a883527be31dc47f88f710fa24d4466890316b2356c01987eb04e609dc53991bb154611640138701137e099c5138755003622f4556886b29c2020452f47838cd60fe401381df152a20d463b88ff11ee21f446689030f0601fc513833d84e209cc17241df8cd60fe42b5418d94b2009c19a866b004e09dc13989e70662103c20a89c713aa27bc4e787bb031a274c8dd801b13c227ac3a481de831b19ac1fc8027074e0cf40c692cc8317008413882730032062a50dc3311435296652c879e94c3009c18a8333143529760108019014d2966423866b26b24d2252ac0270cd60fe441a867d27bd29462b481790b61293e03c9454948f03643304a4383ae1f44a3d857507e528fe2978802947b1d5c5074109821200ba07bc25b01ed28e607480e1138128d63fc87312b3a3e92519c5c527e61e241a846d78dae5492452c8a508d928c685584d5213128be3808bc4945b108c7568b4a852303d40c8808d0bfe0a42512c61d0cbe08e4a1646df882a087a36ec05702a6168c0c146658dbe199436e46c38d86335a3b9c3b90ee65262008c011298128860088f1e943300449ed4a178022355250ac01123e928460088fe08983004426047c980221f22507c011254d074600881d0941b00446604a0580223572394c0110e511e06008878094030044a0149ff80223d524a5c011129527f60088fd48a77004429d49fb802255fa387c0110e1d27d600894bc93e300446f249e9802251e2386c0110e1927960088d2a93b300449fe49d780224e024d9c011136527460088dec9393004492a4221802208823e0c0110f81270e00892fc9383004497f476f80221dba017c011005d1a4600886908207044c9ea8b1d020526f60c895ae93730c9c18749b7a66a413a4d1c27104e62c224cac40f02f925ae3c288da807f090401f495784ee09cca2947b784b21eda0f7c60103dd251e20489a29267145c93b41298f8a04a2491c53d1e051e0e1998782910f20e4443491f81825b3a436c68f10d917e60e785f8923b1c249c946a78d4e283a486c25d1599190e16d8f5e883b190c20e4909893e4ef2476cdd91c01229e6ec8e169133004418a80272719214e3618852911f096cac7488787865572437c255187d21b63c589b690cb0ef4b2841b9876e06e242cc5292bc12156249886c902b0f0c5984281859a0a023f5d03d13851b163628fe282ef0ebc0bb47e99a764bda3f2c3bd2af11efe15980a51cf51ede19a842c8f6b21044ab479791fe109238cc8471185006e13b8273078e006a35dc0f51a151a36a3b83d08d170efc6a24027804e1a161398275214914fe2958ba6804f19ac34286bb00221edc3468a3f0a7e52244238685141a1a3c13b802b04e219fc3458687003218a43fc861f100628e40c28455145a28f40138577146a05cc38c84b32016160c801468d8f6a1a14506883b0f7e291c3cb8a31269228b40dd80d10d1a234a3dfc6850fa61aea3dbc6850f3d1aee5238a0d145a105c35d854714791ed63428a0d0bea183c51f94890f3f39249a446858f3e28fc34285f51d151e7e34285f50f3e18342fb8a47147a20fc3e287fe8f3f1a1420a860d148d1a160148a310cd60fe420a8a47145a1a144e480e726911a1634687bb106a1a1447c898726a61f94521874d108628e4a3b8a3f1eba145c291880314691e5e13b82750822421235dc1bd0c0a07c44fa41c38c0a070a346c3b713e91a16a1e89f4805309dc13a840f005119f606893488cd709c413a830c8a8f075c2a346538af6000c22a93188c2f12fc3d687870791182e3f588050fd117fe22c892d128e13fc40895488bf30d141fb45d1906e42222aec21101864f3a2a9c0630d820ae47cf45519afe30dc3028d788a9f1a9c34c90608a9b43fc691454b906a390c213454784ee09d43e883f684a30944307852901b2563a298c531080e101462345319a66102460f451b834e3a3a288c49323ad12fe42187a8897b20ec2ff44b99d42122c7544489891a12648f44463860a0ba2230c8430f55117e3c383a088bb1edc3da896a88b720dc326443fa4e23dd492784dd1ed110f691292272436134c91e443b8cd6025221cc51b0a61095e12b954a885f1a6487586b72761102e31785b08807507c38b41df84ba0ee40ef413784be039c09b4357880e0ee496642c38516356a148c875023d098e1e19588848720d4685422388b22d620f8c409237250720f7c4b325ad070e12781bd03dd03fe3dc88350fc902d69118eb5242d00fe121882c80371e1c1ce4011807e) (q (ReplayFast.packedGroup 6 0x2dcc0b98b989e63030c28a4ba3834e2e8a78fc4d325293c36a7190fc95c310643df882d15c11f2e3e583f69e13208478447818f021ea2785d59325813c26379878a9e071f44abe4d458e0635120cfc01d033d3bfe9c882aa9d6b43f44c844f789ee05f438e802502191e4e4ed876b0cee1e4a751ca6105453a86029867908a13a1643789d29cf709c407d8055042627a40a98a2902213926099812b048d283600e8a0c9c87044cad54e3daa8a322a719c3c92ae138be241814282ef0a2c0bb4e17864a0e8a128c0f504a138061f284a69bdb300c5cb8cb52cfa32ca6f5c3970f7d0206441808096b7162c3694b578da6163c63d44f98c0613e2570c7cb0d2128360098a0c8c8f191c3c68690931b08b412847a1aa5226343d090ac8ca32b845ab95cd16b503de12d80f7101a19425f0cbe11c71379625584af0a5e4e3a6efc6071eb937164648ec69b0f04540004d5d9e9e3d1c26c8f4a9ab71f24b2d478f8b1e163492f44818d8612023c5c78f0f161a426aac1d10be1351650a95388e2320f418a80270f4a1c4400846ed8dda1efa698c7a50f4e1efa695d0a9210e122c8494abd9cca42a424c9086833f00940cf44a9957a2c842548b2496df3d645b78f529a4b0314086476f8ede27a40674855806a215266cce7d224a126488f4cd780721a64a9f4cc19f025a147b04a4194823d3265ed5712919147e28f91ce98d3044c58b4c4b82261922623d38f095530fe40f82471386274a60fc2a90e5230664e18246941b007c506421b847e08ec10d4bc5841607fc1234ba78282377a5d2c1471b892dde8ea837b1fb12dbe24c8e2e86970d2c3484b3185ba343a58fc67705552c461c894ba959b0dcc8404ab590de0aaa559c151005d2a7e3ed87e122c126de54f89b6955f1aa42d0952e955b2ab45578abd02e62ada557c16d02e22b5a556cac7163e05ac5704aab86de0dcc8324aa98e025042553c0cb048d2a963e485ea95470cc45884aa1861e0f9c1894a9f86f644ea54ec6a5008238ca54dd6c511912a66a3d94cc952b0cd459f4a938f0a4402548c433086e45ca547cb0706622bd2546c37b247126ee4dd8350950b1f242f84a839f624fa471a498daa520dec1b191c685a31e64a7782d1131a3cf43324a819d922e7c9394a698b424632414ca6910524614266916e94f714dc4014a77832a057a53ac52b097929c6ab290bf19d929be420940c94db1efc40e850694d714049c74a6180ee01cc1234a5f8d2e163c7864a5d82ba1cf4a8d4a5b89320b348164a598b3a312a04ac06305aa124c0d380350129295e356805922c92956a3881950af11a8e351939e949f0b4c80045ab8b5652a2526c5c9032e060a525c04909ed1b4e3698a4b203216247f74a4b8afa15fc7fc46d38da6409a519c0c9048d28ae1bd8b6e9453132426386ed0bdd287619396b89437091c39484f69427128c2e5427d8d4209f24fcd2f318d20ec406b481d903a293a4f7c81d1a490bb640e82ec8d87207436149eb903a54da39ac81d0e69279e40e95168e23207438849e5903a4e5a4f0c81d2d2d276e40e8d8693ab207466c49d3903a3bfa4e8c81d1ea1273e40e951e938f20749d247b1903a1ec24ddc81d1d45261640e9438928f2074a274925903a2792487c81d268d237640e890e90df20749b1485b903a2742416c81d130913de40e84f6810f207404347bf903a20b2123c81d048d1e7e1d293ed2a4e276a3c1c81d03ee13da3aac81d149e12023a9c28d064114d60a3843504d602ec29a47458e4a403a393c5a92a9919fe0a882130cfd1b5e18b86d68e3b004c8a046ff80923d0a33fc5a9030919f61da83b717111816024817c8bbb09743bb87728153007405442578322095a010c0211a81164e65987491961151e412948c89f306f425984f5124a24b44a784fd101e1772148c25305210f5e30690fe86830b2c1648e3c866710241ff8b7686370ffc9d542f5802a4be2176c0471a49099e41a861901b221ba11ac60d1eb9062e19a833718c505265a493f2822f4f9c05640858e4e1a743ee86e50ea6262c359813f05e9020651981970b8d00a630686011a71008661086051a71006e042808114d6006c013818b06660ab433583f904e6096441a8c7711fe23dc0148a4d00420e1c1e4902e804302140408a6b0036009c0c5833301e60ab413b802104e6006452591bb14ae18fc08b81490636525c3b883a3031208d405289f907ae022c74241498036009c0c58333055a0084138827500321efc820411784e609dc52591bb14ae18fc4668a6b1376009c079868f0cfe099c13a90b921764d6c17683d70dfe216c0c4814912ae035c3b390c90e4e0d043a288dc8053151c0148a5b0cfa284a00dc085003629ac040c66b082a1e7a00dc947010a273c08b801b01021c1c01380f304e209cc38e82e5135e20bc423807f074a342c042852914bd020600d818b0a66021433583f90102297a0c5c085139d045e50e80858eaa062c00d85930cd609dc015802104e219fc1398019014a251c3c18117138e27cc5148085077a0f448284117822e0af41e884f8928f062c4e9475580361c1c4218755128d274e01383151435251e0c58cbd1086006c383827104e6271438e85170a66289c0c5827104e627144e3866b07f229842b544f9804e09dc1388273128e13e418b903321aa0d9486549bf89e2) (ReplayFast.packedGroup 6 0x64c0af949290bb00940e98ffe832704dc20c815f04662a8409a890f288e4c9209bc15f021e1d4c09b80e716ce264c20b8193060a4cdc11991032742145c4514193882e264c3cf81930a9241c48e88e9d0d364e248e58f79219a217424d95449857474489e82d31d39309e8a392031d4a444c56890d096cf5bec09bc75302be264c61381390a6e30ac99b81371c860c4209bcc2b184e04e428b815f0ea6264c20b813705121ebc5b34c2b984e04e428b875302be0c4c3cf8b6691470a244514c2782be1d4c4c9949302be1d4c4c982330a2e41e4189830f02262d9c15793650cee39b4ad54b6787f2264caa2819295a3018435c8f9e957f3a7c2778eaa945f13748f8492395a2451a451c7af0a923f548e88e9d093247223d7ce6f157d1d4e0af8cbc8813520c3d7433d8c2a18646c7419398f232cc6388cb103263202190c457297627146598c9518c62ffc7968b5884df050c61b824f04dd025e6bf8ce3191630dc41a8619012d0a3619e84091aa232cc6c48d091b360a341988320867b309c5ff8c3d18260cf43a98c4e84df35fc6a9826f186d146628c8c8a867b304c1988bfe82bf0f240af833d145e057a2a9c4d52445057e0af866b07924ee42a990b901ce0f2c42185470f525bec8818233291a2884a4587031672285431c88a3219230ac21e48a39086151c3d4948d046604cc881948b2732207c6038e4d01be039c9dc82e5061a248c7428a1d036a075c0a18d93186e2d9c45150b982be0f2485f83cb1c9a0c4c1888fd318953a0e9f28fe720fe0d8c8d94e4d8a6e43124fdc9fb18f5057e1e493b90aa6057c073830706124e8488196fb20f208cc09983cb05ca3ab4139881f180e520c1fc8843291a28843d48e851b26105c38187e3036a075c0a18c3711472f446a38d6519c6348c2a886411145280e7418f1a82bf0f2c50181390a6e4a741e490bf2772210ca419349291a28849cc87a90e061f8c50a815f082e18e44f48ab1822604424f4c30f267e35820afd349027214dca72929d04be103cafc81b7050a35844f487310e6639ec0af4a73906a39349954a03a772154c03f90b9140629cc558818f14060fe41d295b0a17342e41e5509d8c7204426b6ccb317fe102421e4d2d9afe30dc691909d1ad91cfe3e4873e980b1d8c4eb45538792154c602833dadf60f2c19e8d48983b5ae400e9314980b154c517d3491a920f2a1a5c2ff06960fca4a5c82b1295116e62880d708b62574466892d145e57346968d3d265a3322517cc05145e30723b6c64b0ed942ae0a1864b0c6a314476e925f24fa335c95d4983938217223b6c63518a24aec853927d27123b722a9c3cb130619ac1e4864b021e210c2a387a90eda039c06f91032df6523453d939914421c0c50a86392882154c85590c9860a4cec6b050ab9086039c33585470f5252343818a21142a5104325863921923b722a9d6b9061a0b646b087310eea15242a9476d8792210c4c1866b0a8e1ea432590bf046652345108c0706260c44381909b0fc6285416f82870eda4a7439885f30c6242aa864d2bb021e0b948538923271249f285fc53d28012cde4eb8b368edf027c2db85b5289650fc3b750bba8824eaa4c1c3a5130608ca85cc3c9046614dc16f88430a8e52341878a210e06044c05187a90fc619226a4c83f14421c5c3818d4898f703241804553a2b6488475890d90aa6446a5abcc7b16ae49643694a23828638b4961919d1dc64b147c28b9f2505287e60d84091a4d27ce33583f9143e288cab489f2836f53940db830ea1570c4484d8110a1333ff449447858f0a541a4d7c297271500464d7883f103e520c51087ad11ba0042847d20323ce000c6a784931cda3a92844c9d70f7d089618b82248c8f191c3df50859d5a050a840c843144126de0b089b6a0ef20fc3ff50658196131a821ca61054d410676e90a7058a465a81fc2d3058e39921e7c3cf228d22263e392308bff208c3ff41b1832206c42ff8888a07b393421550338b1e161c90a44279072109a141c8cf05052286b5488a0a06351ec2ba8f0290df207c43748a19142275a1d4c43507511f8e50a918c829305248dd41c1906a1f8c0e0943ca05f17dc3078bfca027183480950278836270c017824702b20e8a451c0f91145123e247919e8a3331e46318ca5192a146483b50198c1e181c5fc4e5f9956180c5ff479f8f3e397a809c61917fd123e748849322ed058eb0981632486123c93049f5876a0f0406b494b929600bc4a389f4a01719ac00887fc80130b0435c80091d35400e04389470b6927de87689f721c53ff635587a88ea712cc3a94f199ffa3c62800c6a908a13ff626e92ea9ff3486c759849924810c8625983209fdf46ec75693f29fc72e141dc8b949fc3035c638955117090a0677092c121560a049404fd989323a52744d15d1d1212648a84fd59582323c11a8c8a97030ccc5c04f458d5a2482491d4bb12463d121d8c697207d0ebe1d78bd307622efa7c9d199092a45a27bac5d501ad352600895388aa331442a843af875e0f0c6a44f699d1a0aaa000d4eb00013d8613880551c7605e44f4952a9ebf010c7c84f598e2a0e7a7aac91d07953d4eb1283ca878b0f141d98af09ea32b4c0468bf49e9f509c38f4b6396421d245b14f4b8f160e8a59bc6f30d2115bea82856f166d07ce0f986349e8f207c3df4b73ac1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e85f813702720f1c1d289af08364d24119948320f2145c02d807f05ba0b7c04d809f026a04b41878313204e044c06483f9004a091c0c48393033a1924a578d170d5219ec080954501a6205449f40d381a64b12080c57b046604b409a82ad0fa620fc20a81290e2e292c2bc80310f423f148ce919120ba01044e6405ba0f242fc09b8139078e016c97082e51fa6312c080422b980e20fc9188a0f0eb650c2080c13702720f1c02d92e105ca0a1414390bf1fa641e49a483a5062203ec83d81011ec216dc2da8fb1081e06e6a25864882030c441fc94e5253a106c5118101081e271c7d88def08fd04067a190bb0c7234b466092cf09da13c493140fb826e04e41e392e105ca0a141438fd320f226bc156810f107e10542088717141e3d0c7d8877500621ccc158919d22d23a3c419889f02024c4202dd4e5253a08cc28b9079180e520c9a490bf026e04e41e383a5135e043c1d1828b25aa0a7416c8ead07f20c3c175811300b64fcc32486a901f6104417e840f1b2609f4225802f045650ec3b684390c8600c438b882f03721dbc3a48c5517da221c6ca427d982a18e43d085f108b610e207dc05b026e04e41e390bf20f2520ca7283a31d5a4b5416c830f022619243548679180e26bc156810f0602005401280fb089e57e40be857b082e38ac3d087d3107e213c14087170b36280c0698031139a464202dd079027204dca4194e507460b64187811325aa0fe485f8ead053e0f1c94e8c0726920e944d7810f04fa005402d83010822103c9f98d930c92113454288b70eda18d432180310e2e20bc21c87a10e821dbc0dccd9d18a606e45f5476f885223ec4cc879d28a220346ca8d910c02479221cc0d7184234d46a08bb92c9a348a071c83123c9016e09b8139074a0f1c85f9349290641e4119851729ca0e8c14f8ead25aa0fe416c830f04fa044c94e8c07135e106c46e82ff29be105c02d844d150a22dc3d080e30bea551469c8d29198a1afc68a405b80b605ec511427d82261144324413982725bec13e4321ac76280213ec139026e039406f965d1386106c11982e72906392414e839f02b227620afd1e71d4a018c0af4139826e151409c9349220604dc4d782ad08360e1c1199079026a04b4190830f05c6044c32494af0cf21aa400189fb048e0e6421c87a101ae52fca5b827d01a622ac3cc813f238a548480e4439827204dc88189af013e08cc096907906420c3c08982e3053e4d2409a810f0c9252bc33c89fb187e2c8c058841b00061aa43498d170626301c52586dd0b52076c20a83550872035ca5f94b7078621c40698bbd0fb63dfa21cc3b9076e2f1c5f38beb175210e45ed4643a32e3ce426d917e864304e48818137135e026c04f832120f208cc096813529064d2420d82db2dce3f4c143839d047a0654324811306220fe4321876f264a3f4c516476f91725a6c3b785b719e216d2516c2330a2e2c7a321ca4b2d9a060c109873d26050c869a490fd1696190c18790790a7628b209cd349026e539409c92b9002252341748703064104e609c85370a2e5394881813705d20b9ca418fd3050e3ab41cf864927e62afc089831107f2309c58f88b920f62efa58fc575163e50c41584c27a53a38ec73d95f8950b17cc2cd8a84977f16dc2da85df1c6922e62088fb111712c7e5868d2f01ae55445da4b0d87720edc5ef4ad198960c3a513c3b717a51d4e7e982e8851347ec8ed84eb23f1057e90291dd1d4a41d48f386a1091a5b2209bc753026e0ab40af907922060a24b7d82e705d23ab47e9810f144d0a2609b910320f21d4c0af828905ce4bc47568abe95970c0cb4f4abf9d4a479c9028f49240628ee5cf9146851341e40af875314761c241448df925e247bc82d920494831aa47364a3b846604dc04d910302be28ec7e98e6d163e0b8a51dc75302be5ac2513d2f123ba480c752814319ae479a40ad069102a31324f9d0752a624772491c2fd07ed1eae68683a7076e2efa09bc1370ea6264a28cc9f3144d04de09b883f02be08cc38b91030a322ce43d54519826e20fc9cc8717159629ec0af810f0a321ebc6138f49240a044c5b34519826e520c0af9349107e1c5c3818233180e440c9cc8a7b161a28ec1fc84112636248c28c956d28bd146628b95450a31248e5658922947748c4a4e831293d313548f8434b8cd60d2c1fa482da416477c27091f8851b0564123428985f64e820c9c81f13b504de0af8137279a064c07396fb05121d4c119910320f2145c41683051fa6294c95489930c6a0a346b68c51241647c426a91de905b064c83c91030ea60a240af8993061a044c3d5c003240a47bc49093a88513064cb7d815f021e0fe411983070612440c28b879f0ea6264c7ea8c271ef2423a0c9c13702be064c94e81390a6e14f4603934905120c4c18883f31fa60bfc0898321132656aa190d483108628843d58a150e663582144c193027214f428b929d026e4f340af810f07f20c847e98303051220b44c987af1faa290451d8abf2dde12648888ad1219d20b69a49483108628843d5882d142a27a2190c137081e0fe4a418193027214f429b8517279a057c3cf88db13260c847ea4b6789ba47ba146c6351856228c628828c91473a9c8a482d324110c863cf81390a2e37b484790131eba0c820c9c15f0326520c46d899288c3520ca4e84608327) (ReplayFast.packedGroup 6 0x292e089862c946b0d8c8984a2da0a654c48a849c5890e04da40ad575138a2052376cbcd1a3a05ac61846e98dd21bb2511cadb0bbe465250ccaab1f220dc47e64a0386f6415a4decc6f18e226f45c240838d36020a4ecc9d920c128064fa8d4b1fc527ee0a9860487bb05441ee46ef87c20d4a375c6ef0dd634c24f6c9d10791279ea4f8d3093b33f241bd91a6936f18bc2d7418d936e063245cc0451171271e3078c3a938b55d4811858b259126ce28094c72a5926be42287a8932708ec28a4957a98a228a3e6d6930992131c3e68d30927f4d8415845e3ad26178c3df48c18c4e087a45cc03d00823bea451c0d5237a533244fc57d256521c68ce91690b12465a431d2bb24be122c93e482da85e27c240ad26f0b1a499a3c5c78b06411fa600b93668eeb2d2436587e88097008411980ad0a5e012c3b6c113094a1922342d0a909e64982025c04b1086520c460830e80971a14187876d004208cc17a80ad094a012c3b7899326491dbea4183208edb0f34010830f0096029403686852906298a342c02126e20c3a33ec239042d0a4629082908ce71c146a246438086297a2fcc59d146917863128a508aab524450c45518d0a26ca0ecc05503b114f602294628a77177c2cd86790996009433d85768147028404e80a3003600ba29bc02100361a4223ac47501311466339855488c309547fd445b8836279a21cc2c125c50fae13b853a87c7082c0ff82ec867b0cf43098c5486ef510419e8c4286970dd41bb8fe4854304341234289851213848f64289a3e613348fd41cf839e0d2a140d25f24ca16347f84085a42e447c9329263010a46da080c1011059097e5298e3483af3ef482a8363226506de010801b166d06560238a97014904de8b48fc520ba28ac8ce40a9a89a02a209ac5b50b6e18942bc40c9804202b2055d19b22d213bc79c40a995f20cd462f4097866e2a3a02dc015015100869dc91030192210c04b8a7b026e1e1c20d88dd0042016c60393990e2e1c14805964708220e94055813501ca037c184819504e635220cac3a3138a14644e141358192025c9a48d488157559c98d80aa812f04dc06487870042210c02d8a7b0466440c60393990e2e1c143818097047a09140cc8195036e5394afc891f026a27620dbc23d026202aca238b132ada5aac98d9693081e06dc3d440978f0e591c20d810f12ae0e8c7568ae913da004c00e80732bf2097c0688e49036a1ea404c948b142a41cc140830d18f6075c04b42818c72034418384172062025e3b68143012d097eb4987a90fc606de50a909c82bf13ac8c540c98192037c072802100b604dca4183d102b30e7cb1d89c282770a0413e4135ad3e19aa095d5f71dbd0326010812b29ca04dca4180c9073d04ce2f985f10b3618e2095c12b0096440c010805b026e02aca419566825704dc010812b0a6e016ca41830f2ace044ca238648825704dc010805b02760f447ac4021846604d40108843026e106c3c3812b01be09dc07289c30266091c02d909902be05640db4135826e008402d8135108609dc3c3825f068e3ff4507425f8f0e06dc00b9098836f1e1c72c87a8826b00844218717273204d413b831307c206dc12f8d49082d04d6119853d0042210c13b8a21026e016c096813527321c5c68787032b5a55b411593d708c219ec1c983532af656d4188422b861e0f8418041d99dea19ec494415f87c60fac18641398b022d6c92e4021a0f20082080c28909be13948f14021826e08ac06f827701ca270c06494830742106c1198e4902b2276415091031d5a301cb7d80e700b6043c0af813906124cdc49486790cf61aac8be83532462294c31a8021215635b2010c63513ea00840804139826e016c06494830456037c13b80e51386106c1198e49074205644ec82a102be04e4186415f82b20fac6638c7a827308acb7d80c90f3e039c0728f43026e440c06f82771386520c1d08ead083608cc724815900b6043c1f1958b1f62105c72c81d90cf620fc094845102be0ac409c422b846614f428b80c9087204dca4194e507423ab402d822a8897007415343e1861e0f84189422b957e27d47f1822b02864cdc18983f9076e3f8221cc13700b60324119853d290609dc21c806f1dfa511c0258ad0887355b4500804b009a2b4209ccc9f07862e32080c1431856040433e8d208043228c2a88c511b3a3354010874902710a061df8ad884fb32c41e18b9284df27d4115c67d18d504e662a84051a810406758915b05a648ea064c3d100b741e4881826f107e04dc09c83c70456016cb7d80e501be032433589c3135e106ca4183a305b20402137c137027208ac02d96fb01ca037c064866b1386039c06889af0836043c11994831c920e8c14e82d91d5a27640e8830d039e1db463d8ea104dd08ae09c805b2df6032409b83c725c209f433582e5050e08aa13ec1370272016c07280e71e860f1c97096fb01be032433589c30836043c11982e51c920c147e9969b01f616dc04f8e2d2d7a09f4158853084fb1cf4ace8fb081f718e431a85e10b69032683c813900b65bec8818309026e0f1c4d7841b019220fc07d81019fde440c0878c070e2e2754018917520ba46649c48e8e81f7032402d96fb220609dc07d40c9826e016c07396fb06120c1c20b8c0705ca17e4139829d13b1027e8948ee32586499487b88632339)) (q (ReplayFast.packedGroup 6 0x357a5d7cbcd190e022c59e46479032191a39ccbaf07fe2ef21f7ca5310a20fc41f787392b392fa60148d408bdb07342f64647904220943234be790a2294c7d848eb81b204821b2c36517ce0d844754be7a38e0d748564365a47246cc1b2907e97bf15fc92b4bb381ae0f0c5d94bc7841607fc4f54adfa6623b042788e308f9300842a0c5410465160e56f925b202e160c7fa47af866a2fc22f9c7c90be515069bb854086b7018435c87ae86b30d641b9835b1fa10d667f5835923692ed63e087fc946720741238755020a00ba062c81d048e031401749e5818a28ca3f4c15113c914465ef83b9176912e68598f488913144424484b887830f043f44bbf82260c425d6c40719652e1e41a903c970745848af87db22b5289eb5a8a2701ad2e0605e8f3096b739dc18b8e8092af03344ab4b4b8d2a2c2618b8438943f551457f438b8716287a36bc1150dad06fe17381be8a2347842888e9e9593189406a45258a4e149457f49c58d3210e24b5c9c5076e25aa521c52f022527e6a1b8a53181927a61b083791f9d271606b83c3177125ae1dc8bea92670de4499447b88f62d6c27589e88ad3208436644d382f207dc40e802e88f7478c90584d323e50e6e2b494c8857b11ec01741bfa906236c603896b057a00840df841d1692050c1378b08837f520c46d82330a2e25ac15e89c5273220fc5008ac924063a948ee84991c7a0fe40df839a938b2d240a1826f00422c224b5c2bd1bca25ac50082bd095e12ac2978b491ef21c249c88de51e1a27c42438021138a014499247eba4063a9424c91dc8f5f4d7c36c42bda906236c5009483180e0af420e96530042480c8a38ea523ba126404b42bda906236c01087af0fd60af44fc83a1048a1c7c3f4826f14862cba3f5c7af0042451c9018ea5240a43448ee8695093210e418a80968f5f520c46d82330a2e008429787af170227e45a583a1048a066438f8b330fd204ec38b825b105e19544b1887b148645a48cd84ef0fd52e06119852f090e00849019325228e3a9490290d1138a1a541829421087127d63ad87630d210ed62da85c307691ebe46d89f50f5d193e32793010fd71faca3780f318b92dde07480e106412d6e8ef84d923b12d5e4f080ea93df27bc55c4b09a28e025e04b8b0887830efc1e08ace905b1c244164b2d85fe1a42591c50502192c2662d8af4948754ec1e189ef866a2e0a4e2d1dd240a1e7c83a9531138a4c924f3d1812335271626a84eb23de4804954855d0bbe4c624decf030c690eb63848554874f0eb41d349a7ad2a509457f49338fba2fa2467c8cf25bd0a2614491e3165a476a199c33317020ff45e4451b8ac2170454743a7874e528223ecead08f9126e0108540892f451c28d8fc488fb2d2c23e94ab0d8e0e8215ec2bd126639ca24acaf50a52322a19fc145067d0afeb5b82bf1dbe125475d42bf8936125c93042bd857e0af476f493385aa0af487948d19cca124c84947e99572502458043b58b6a16dc2e08294874f0edc1d343ad876a0efc1d68bac8d931aa42d3844c854b37bc7bc85c50b8e1b2484b419ba5da0a8c5a482a503363a323e8c7ad140119f65bb90708bb305541a944e790862742253cd1507fe350222fc145028e470a1f1cff1210e0d8c8db439b991e0ffc63e438b880e101461d42f5a92a234469342af934e24cc273926909d23d8a106c1bd0bb1080611e867c83a3083410082468097012c064413d83a217ca025c021009502963e485ee8097012c02380a5073604f4a538b23163e012c17a804701d60e6c09e94a707c651d4052806d00d62d6c5ab807108be1eb404c87e900fe129c28b949d0f5a0abc7cd89bd27ca473c83f836f1fcd04f617a804b008e03ac09e949f13dd04f602582f5008e03ac052839b00da01ac3f48b57170a04f4a308305175650dc1e4878707460e2c9eb413d8792012c17a804701d60e6c11984a5103e0f8c052807100da026403587e916ae1e54243878707461f442ba89c513ce396409e80a91f42281c58493832dca53da4f3c4bf073527165ab839b0f0e012c02380a500da0e8c038809905ea1fa411984a501d6207c1f187d100d62e144e28e590396290c3e78622938b08cc25289c48fa316c42db8cb715063ec43e889e6970b207c5adc20903fa091a5abc04b008e01bc593c0210149286650c8f7487370e6c58fc4a504652c4e4128f08879f19dc9ce439b8736012c0988e01079d0e6e02582f5008e03ac1cd83cd1402207c58f43cf94020f3c1cdc04b07360f9459383d116250e6e01084870096011c052806f00360bd44e187e908360f44500934507360c8489f835310422d5c54b804b008e029403789ef07c650dc7dc9149060a162c157953120a12d5e2078a96966f010c999428d805e05560aa828c96472a5c4f7c04703ee080c4f74b1f87c648048ee84eb24092c4e0258047014a01bc17a876e95d31c1436646d3810e060a2c6c273072a286a09ccb570da6163409c4adb87a20f244228ad98f0e1ea21d3c3a7170d2b46845830e957f0b1ca984aab8c4a1312547c6e909892a160c1881f010d29ee25e8c70937b52844de4a63897a348a52fd5230d124eca501cfbf140645ea4f3d49f13ce140c3e64a19943241447dc837b229d294637484ca946b0dd451a49bf94a23cdc4df916a94a3294427584ed1e7d29468d084ef1e75) (q (ReplayFast.packedGroup 6 0x1a7c1ee861703f6210ca9c8ad9065107ee1e583930d0a006ca78831306220a1416f8e3b095607ec10380c48d3f021432783cb0c2e520c34292d506223d3c45186488d0b0844b174643940a24722dac20f2c5d0d864df8adf022a0d847b28f67146a2d2c79443618d3e13ac7c58a4f1e4d02160428232837331645464085810a193c41f81290a5e520c40f8717151e0f44a0f89e6810b193c2978c072906207c0dc808501c203a41b083d10b6a38c41e543618b6e082c0ff86250b6a006c1e589c301f62f1c71a881d27e503ee00d89c305420e8a042c1b90c9e16d42db85390af618d4a1f8561010a2a5c384951913e2068c0288de518a5021629c80fb289618d440f864f0a5e185c1568a97090e0f2c13289eb072a0e4c04282e50f42128c3218684810b0c141848f030a9248dc1b08084837316dc0dc8625103e193c29783cb07a2363c3244e31871a0a5c7d88f4e9b1f044c26293d3098e0c44187868103a2007416f819d178106e62db853903712ed66c782e489bf137c8b74a55895638d46f28a552909193ea4184be8bcf179c26345698ffa15a45da455384b6193a042c553010934d669a95c29c5313ac26a90068d4f3b0475b84dd1c61153e2a790550d3645b22b2c0250aca260a040d3f301011a1635386851a52490c932908729862a72321d5310d4e1a146949093215a38a4321435d86ba3eda738c2970bb539767238e5d1d2d363e66a82a0946b3c8408a8e7093773eec51a905286530ca44dd4d8da2d240b482e4d8b9b1a363c3008d8a8c2f185c1e84e6183f205f20ccc82523760e8c0cc93f897d31a5c21c49bd937a105a014c02917d136167308efe931b18ec31f86411b0903f64c680fc9cdf2b9c3068aea9ccb013c0c14e61ac52115272fc86f0555047e129811e8d9b20643664d9f8d9612aa69ecde505c927168cb92bb21e2497c76e96c3138931460e49196989f44140e44029805217dc69e4bad975a31c25b4d0131cbe300a36dc6db20b907260e48c5118aa18046274b659cc2465a1bbcb6916ca18045b6433d86ee510419e4c57a82e315c3078d9e9cc33b7408a8f7e86e717541b980d6913303840bc8d411131397e3078cb28f7b1ef40754d4182f2216a62cc33718b12a36577833116091cfe54680d683e718d40f9873e96d318342fb8b6899930cd46644d2f9cbe34bc3098d409cbf181c3068d329a4b0c946924e4d868a39326cdd2011e9213b48ee4d8d8bee18346c647838c0e17f43098d9a848309043c1400b8576002a6ceca971b39072630781c893f3044c4fc49b3894626ca1cdc62507351a1e3439080956709dc5594d6d8042006a60fc273183d1e4e40c87928adf19ec2b748a588662292623c30921911e0e11b8782885f10cc2174b99907a402a0e0c4070381174e3bc85d28e1b311c173415d82ba1cf4386421d8e520872566c17b02f200ba44cc0a305c91c3644c832d8e1a0cb242dc81f10b519f653082a886d32e6406b434b86960da433e8acd1f2d19f61b6836b1f510d2e33e834b20fa0de47ca4a7b94f20dda3ebca0114f50dce1b987d686d30dbc1b483711fd50d661ac91aa939f01544e74c3d987a43f21b9c3731f9a0dac8b0437386da0dcc7dd4b9987862e62546c3c316e91f5e89e914f06f23ee2268ca8d09a21f5c7d141c98c3235b2067c1c9019d2a367f38a8d20fd39761bd8e5c9cb35464196821b01d50d861b092389c9b4b6c0174b9b97363b8a724c29913e1390e4f882aa8047008c90b4e3d840a07e44874e2d802e5652353c6a7264d38ae82b953122c51bfeacf92428617028404e82df25ea1bfc0a88ef501460fac070830a869b45b4a989060865310641a642f985f20ca2700c0710946141a6f6cf932311367600d94f51421365616e804a99a301c4ad4447f90824f021f7d4bb021734ec1f7410799a2041c085847e8aa315448c183289b131524b5e4c399872467a1f7c3ef1d5a19dcac144d38406134a6b6c6031b3512a625480d69abf0d1c66b4d599fb616da6a9d46d299935461b0923920420d7c8e3432991320ca26a5c68309090d861b0837906ce46ca1b0cfd706c23f9a09ad0030269351600a89288f3b20dc3ce4d3998020364580409f9f0a3b8c08a809e8db745d48cc86db1d1d34d616982c71cc1293e52784309a5b16dc2d7815326811e06422878098f7098410e935518f513ce83f84f3242d34a67d195311fe129563418e3514a9347617283c72975345607080e9005d34468b4953120b9343e1af8a35209d3436b17814d029e3922684cd1107fa306a678c9911bde52ea669ccbf07f6334a622d5451a5d0a86530839505410fbe69d8ead0aa2311419441398a6215241f7813899af54346064cd5852e0b92663c62f0dbd331671d9341029a0e8a660c2ab078e0a9a65bd4df1e960f2a637c23f0476085a4e9c2e5078e274a62dc4af0a1212aa629c2e507a131366188183138605441d149b79f623be44db8f4297931e041e5410987f6101c5e44105820a0422614c3fb1851097e12f8fb0987f40bc72f46cd90361b3261ecbe71bdd30c600a94ac984f0ffc2a543ab8d720eaa39dd3fb25ea1ceca1b4c0d93860e8a353c6a70d4a1a6c9374bed9d62486424c923a97bf59d4a404a798c2a184c601489f913e29e25dec40707f6356244fc89f0b122f7a44fc89f24c9129e253840707f6) (ReplayFast.packedGroup 6 0x105438181ef0e0e1c24010830d06264ffc180820b03fe104c17482e30b3e116c36245cb8d42233a2ccc7c72b21165e71b8e291fe613647f6459585c6012a2c8c2ad00961e7a27ac66719d913b63d68a1888cb14cc84243e5886e1d12000c02100010f1638c849a863b0a2c18e43c184aa1ddc1e194fc864303d40d842d784a6023441c83c31a06342a04dc09b0095098e00c802b0305092e19092f081f303e4967420d8d8217920f7c81b0bfd03e6276961724c5016e010805b03de2c0202dc05b0466145c010879501f21c5c41f83c11606287c2038aee81f3008402d8aff0466145c55c956512ba24b4aed824b15f20b5ca4186fb0e0e1c2457b8aed16b203e49238457106e2bec2e593f3288a0624578820d0ba62bf2125c02100b62bfc41b82d715f608cc28b8ab92ac625844a18aef0e961f940b88af11bde150c2ca420d906e19344b0899915e20f1494c85d110aa582a0f7c02100b60b5c57d801b10861a1c38b8703142e4fc46a483a515de2c0c57c960115fd016e01082d715f608cca41801b108e594c299871715ea1c14381805b1602285c84a8af915261f8c221873115de283c55c8ceb02e2056cb19405b908e1c5c38187050df60084a418c07083a2bb4119853315ee594c16b8afb0a2e207c1068b0303de016c57e41ef9062190428b84b30c024cb43dc892f126a25bc4a8877927d607bc2eb8af1036a2b4c2a1945704c229b202dcaf5144a2be4221861304962b4c0e6826111ca18843aa8b3909923c5c8b5805b07c9092e3098af508861d1c12585970b21092e4a2890104c62ae2106c021083a2bb457b801b13fa2be41069247265a12c457e8b5d11ca1ed42328ab9036a2b4c1fc8945049605b430a9384841b008457a801b13fa2be42218705083a2bb457b8931125e250c493895108ca2bf42fe84b30d7e13d457980d1265e2b4c10685978a864402232c02115ea006c4fe8af90886187c427874115de2ae40b885990b2e18542a1864515a50b5e1198517103e520c6038021003616e44a68b010efe211cb298533083a1c5c57a89d515ee2bb416b845913fa2d6457c893108862524232800d24851dfe010894d160208cc28b8aff13e22c0c41f871727321c1c576877f15ee25744969247096212cc57e8b4f15a6183cad28aee93e300844a68b0115fe1774577494d8466145c01085bf1606253457f8aef2be22ae24a6c0210b7e2c0c421939915da1c5c3838af70466145cb298af508b22d6449b890115de50f455c45bf8042006c6a442d78042206c37d8b03046616fc4f882d715a516fe0108b010e0e2bdc37d851712ca253449a85bf15ea14e4b108afe93e32c043bb88310c7e25bc3dc8afd15de17740ad8afe85af0084580870915da1c1c57b82d707722bba16bc2330a2e0084ac488ff12ca24d416b8b5915fe1164b298af489db13b42758f82938b0084075484b8c3a1584512865f1042573a31bc4170c6e40540898f0286cf00dc425434386ce0d0a2cfc06b021906b62cf81ad24fd27063fe897799ce0cd45a3495f952a337a470c7fd1875228e5ce8335158507b612680d903d91c4e2ed87131bd522665d88d231a4e348476a8d1e909b3f648b743978f7e0e5c55a47fd8c32180461a47e996260e8a3cdc9e320ba3f148ce837b1b191b0e26c92488d4f4c3c228469f8b36115209ac5b7178a270409a46858fbe2a7c8d44643a3421f748d146178392376a1b0c3611f7917a61f988211756392a219c43300c621322f2c31700d223822cfc6b70d8243ca2b4c5690af3206c41187fc8acf20343cd45198d86120a287cd0909ef101461444c3ab461a9a1f2cebd248a3d8c9338b9f24d100fe28180cb07ca00fa254c27300f600ba229c6a908a5118606584c887cb17a426543dd9dda0de472b43619f921264723434f8a0e050a194c4eb1e3d058e6f683e502c50c2e2f2906483f73c64a9a412b82563d947c584eb1f0d04ae095926d09da4b1a095c4f109de499a07dc95f207e04aa062c4f109b64a5204fc3e1069e08aa042c519201d0006000883f010a301c3fe87fb0b3e084c314864f0c2e0f2c132871d147e106c6f793990e2e13dc0508b328003185c1198085000253c41ee81fb0c9e520c1e58393013e07e41098205048e16bc06280a31426031c54140c583f6021400083dd013e081432783cb072653c40fc8247003625dc255881d159a031c324409f92ee105c9a083e0800308cc04281fb0a7214bc1858d590b5e193c00d83cb07a216d4000809f02f607e410280c509464fcc2bc8689098a0442062d483083612ac52a85c32376031416c830e813f106c2d789fb04ca3e7420b8d2d15422ed2000c64f07a2520c60383cb083602140fd85b50a7214bc18585af07f205842bd801b0ac2159c194817b03f2081432193ef01f6044c00e80c70986286c2c696ad061e0624507869105be20bc35883d1055a0e9424389bf138a2b7c1b084a91eda027c34b846100010ca62d789fb1a5a34f2185c59f042626f4089850e840f2b843f441fb8466081c0fd85af0e7a297430b808506520c2c1724329980e07ec2d782071f6214bc69689f9286e0c1432442078c9e0f2c30b81fb0a5e021400d8c072906081c19488992c5d0ca630b801b010a14bc0fd83cb180e520c18982078b5e0b7c69682d900aa46ec1d18a5525de42344e141fb810a)))) (q (q (ReplayFast.packedGroup 6 0x110a071c0f716fa092407144fd8e821d249a185470f51038e07b8b7d108e006c0718b450807151c3d4876106af1d645074249866a32ec19a824909fa3392124c0970f2a142a071c1f50e92101c1dc80f716fa0d5c4af877701c62d0430e8773108e0922071c1f50e92101c1dc80f716fa211c3dc860101c6093c4618adc86af1f4c42388c310962b745a089c1049e1ee407140f783ea09743b79343077203dc3bf8b47080e1d241ab85dd1c8a23fc4af8b4112ca574c59e84032d06228a201c61115ba543c40b84028eff192c3b140f78c960cd407b876319cd03de19a83b9080e1d241ab85dd01ee391447f895f19ba33844b296372b7a302c28b871b2a1d13f627e88a28edf08cc3258755291907d60fa8b1a8807100c04b44fda91a09641db833500363524673949911fe24d44b288350df6208c3838cdb01ea59645be82670a3a302c27e84b109662394670476baa1e2d023b1c83f0f911d56383849a83db03d40de84b303da2254496894f09fa203c4b345ffa46220fc44487c30bfd1d2e6038021003620fc3fd87478eb6283a3a2c0570b464e8a39dc3cb19aa0f4239cc839107635f239ac57b127d045e08b82e68e471f7495f4577a966177c34493d30aee53644a343bb809a0eea36fc021014d1a16022869b058e3c444d2933c8cfb1ab47364663858200dc78888ad1e7a1a6c24c92a48c8749ec76b8493255d15ce26e90048a17211c20144d389a618643068c3689a7271c6bf442999922ca21c1ccb9066a2c62084c1090e71095ead494b900d601b45e24077903e2a5c03980771789081e3c48d5a83b308fc11d821882a34e3c1ce414da9763da2080cb830d0a190a043d62f01c2080c0fb81d902a2207c027948302b2021c025933722e206fc33b867c810f054402781d92c5e0384a418159040e080c0fb8211060a207c978814d10b635040a980871e2a04020a6c2330036207c85282e7048224948e0814d0a5e27aa103ccbd03b3520c0a8801b009e58bc07081d91a8230341e586732919076610181f72906301c119801b103e013c73286d329ba05340ec884329ce1efc28589ea83b30f2c1e882d9189905461038c070466054418283090036207c0279341177608440fb820301c21cec42d8acd09a650dc4e18925105a01f40ec904527a6465c8cd84d922fd081e0a883050612013c9a080e10e76216c3b741d98466145ca418c07074a054419d8305061209e400d881f009e05849a08bbb042207dc10180e10e76216c269943720ee24940408ef906a63ec482281d90d0619ec2b983c7090e198c0188207105e095c01492bb21e24afc76e96c317d1095e36f8429094e042412b956512c2237c1c1874916c60cd467f442986fa237c47d890d08511b7e36f837d11be23ec96687228dbf129c203810904ae365a080c47b0202141451446a3818626ca229c5ad08a5039660683a301ca53920dcc0210371194e0108b248833106411b823f0396273a323d5a90b2b01bc2ca4607810215d22fbcfc50b16465a2ecc5f70c0232ca146d33f10b9041e0839434829f053c73040cd84ee533c066828c86970d2c06b45af82a226549fd439984e605541cc8aa7005d163e2c7960f17e5163e0b58c6c8ae716bc45b85b28ae3191c2e2451185ea4562250c58f0d45110e16296c8885f06741f742c985920dbc5d143bb80e20eea1f4c08320210eee25080a687431a6c16694d11b850da634d94c303650d9e34d82cd0926018c1b3431985be012a120c71d00d6004c1208203121d088652880250e6904be09785d3264a04bc2fe82212406174c8ee9205103e105407480e1113613ac26a920123de189c3f981ff0416084452c932327a62ce426384cb0a02276c3e785d91fbe47f432991130dc2479c8d6872b04da10ba110c0030442174c99242218f0a174c20a866b01d20384110862f0632517c2b283688443299c3b582210e62260a1b4c02f095201c40df42ed91ba132214fc9e923623f920d5cc3126f105ee2558501095d04be09792f100220e9a097c5d3082a19ac097862f18121d8c18c875f14024c740d5829f0f821ffc0bd80e901c235040ac9587005d071e1b483b9076e2ea20bdc4150c5e0c642e9866b198e4bbc0bd839f1c9a26da0d5cb7725de0e82073c0e7178d04bea89851112a625ac500841b0ba6105433583e9025e37bc3a382ed01a2039c07095e71386181c2218a27035601fc05183bb038e03b45e28247255a080c4ef41ab85ce12bc255938f14d6316c5e281aa85db04bc6f7874707d2144450085d3082a15c40c18bbb28260a7c2b994dd05d915ce16d83128ae31d1c322841b0ba6105433587450dbd0bb61768e2f144d0bb65e08648825f280420a812f0ba62804a5282ed050e1d2c3aa85710ae6009443647558c4e3ae48e6876a8e97105461e90fd060a23044284747882a2804097c0e9025d0fa62e9841507d114462888b0d0786035a3a2d0bd09de138426a87470b0a403480287450f451d1e94f8f7b251e1d1607081ff04164f4c60c46c5a6460c4235fc5c90cd628e41004667a7fe028a2e9c5d30bfa1054a5893f48ba7193420a8cc70ba519363a785fc8bff4e6418045fd882a17962bc940e8baf30341e545d39e2a0c4a2e8c06105660d9a22dc2a11d450bb620a940f10561c240f7870508b60c4c010820b03fe410c17681be88b7) (q (ReplayFast.packedGroup 6 0x3bc481b85ab060601f4010823304e21ab4348805908a2127c3668569038501f601d806505fe0c0c2d586ad1de240dc02c827103963c542d385a9040231bc22885e9029e1a44119849f00fa1b341f58bc8829f016401d8f1500ca0c0c0e590370b4e16ac2d482010bd21cdc08cc443097e0f2a01dc5ab00ca0c0c01d86dd28f6053c01082f705fe1ab4778933704e2070478a8c7b0b5a04643c0850b01aa05a20e0c065060600ec0a785ab0dba51ec0e086ad1de200840e481199dce48f48d081191f11070e8cd8f831dc2046491b41c18b560194181803b05fa1ab4778903700b2072c97292ef0466301c1f98ab31c9e01f20b4cf3f09b646120a7c0590c9a20042d6906b08323e9201dc065060600ec3e3907680cf1684403403b8b5601941818169004200ec0338741155e51ec0a7416983c63fa478381e92049053e10f8f8309762b5c5758ae50f72070455b4067829e078c033414f9f963c1c08a842080cf087c91b814f06f2019c56b91a1022a3e220a7cf8d2352046608a954680cf0de42ad403b8b560194181821f00421ab47788eb31cae3b9c935803b1db62abc77683dd0ab500ee3568ef10b5638fc01d806506063acc775858100ce0ec477640678d5a3bc474a806506063acc17b827100ce1e9c1ab853080cf5a6c74c835f06462b5a032c0210b560c44208840f07f240dc02c86ad0aa20f4c99b82ad1de209e41d2806502c2508c0a78ee71d023a5473b8b5b1c7e019c9a784db023223147668ed3261a24246e2414f8b560c4403294230822103c1fc903700b21ab42a883a502d2469479f910d218e00cc13680b3038622f474d8387029e16bc05783cb07ee16b45d541dd8b5a1da20e1c745232610dc81b90c700c2215c0a0934082d31d14a3d827902d243e479381150d5a22dc495837682d31d14a3d83d302d23e2c7978f13062e22ec3ea933905de0bc47b980b10dc2132a0b4c161022a5b14033cad5160a2c54ac488fb11fe237c44e837d06763c0c0e18b0e80cb16ac188840f206e0164356855107a63bc40b480651cae3ed47e58faf1e0e0c5c7899305269d01962d583110822103c81b80590d5a15441e99337055a3bc41d2826b1b623a0474a8e7716b638fc35c934f118a4c3414988c900ca019c76381dd0232393c76941dd95aa2c540f081dd2a065622135d1270b5640dc1e9919b21ea0c5c78988bb0faa4d3c7c14169a0523bac8d290fb225a3e2c01a8061022a09ac18b80b315aa2c144e5934f02d234da2d5c5ab060a0c2402c80210c1514d601a80610d7214d2305cc070f7916ae1828309180e50da2b3d1710621156e3ef8c248a77008456a44bb822a466a152c2a50ee90d0e3ee8342886b030c28080eb0936493426340bb886a02ec6f343d58a0245f21a1c3d5068512de03186c105723902241c001093504d610580c30bbe52cc2bb93d30d1204d21a1c8ef0685078e24181e703c63e22241cf5b03ca48f2236d0332439119e19b87ae88ab0a043c7858b257d08867438adc838b177c0e2822088433c1c7f49021204a200410f87df08410ea60b58405070906be0458337035d0d464028566834b263c4d441a19f0213a40ba92a3121249fa0c2c53b0b36115400a801714bd05d694984dd01723e020b3c2111a1a16aa05cd29309aa4984007d293099e003c95140b79a1a4b4202ed3ff01d5003e3b78053103e003c80e85a90309003e259876f29624b0c40f805304f209a494984350082112445588b31f1e2214435805d255e166c34f83d92886217c33b8487093e3b7c93f8063001e02dc42480bb096e4494774846b21e616e49b0857501f6007ca6c8947238a523c1928387055502de76f927f008209e40b380fb29c1003e259927f00c64abc7c7837b0082388c1349293086a003c4248141028a4d848e293f306a1003e031800f016e12dc05c817508d611b40d281a10ef64eec449405d89664a4c305858709761c940a3837b008209a421a8449075222ac35889391092156c02e85b908ce49fc24f8482896712cc3b7d29309b24aea259c4b30edd1dfe317862710a11dbe94984d524c112ce94984cf25464a4c26e8f8109661dbc33e8ede8edf39a46e8866f8262129412b44b3a52613747c08053096616a440f8185842234340c244b3a526407425986ad215112ce26e8f812152248424f927f2962014c34f8921090e4abc0318035086a051c961876f1f1e24e44cb84bb09662124337846c8edf262c5b0830924691a3e09884a50c230904a0a460baa2a265a2f3c5a925a109264128248843b1a2410e4241903e09022c6c6992679159600b856481ef1a3c07b432d8a5e4312154c3271839074e0e989228197032c2f3407380e63492151c0210036207c41f908884e70aa434182730cee0cb4151456fa0f632da27ec9d305d104e61fc81388837106c2c642a188360a82221c66b1abd0e3e3358cd684c7098c626428f9a3a0ba2124c8270f250876347856e82bb09dc0ae42078cd608720fac3f91a1d03de341820681c71d7c67740978042006c04b8d4901c625da04bc09701ee2df204bc50b012d063e068888e81c703dc5be824903ea038c59e818f26862194451418f812e03dc5be80e3167a184c58381f5108e13f4203854511462cac3d58255287a30440b8818f11f623e4406888d11be238c4c381a9070a0e3c30586a1051e) (ReplayFast.packedGroup 6 0x18943e042319fa638642e385c5046208f441085ef27863702006c63f1a2e003470e87b51b551e36a22881910951b563d38fd301a214cc1d9c113061d061e320863d0c7e18ec0c38d910a66360a0c3c9090c8218f40c383b317ae24242998186876738647e987252012250445a85c70b8a08e440c878d0cbe4f0c1188db51b7600f449e8b530f7236e4156953d1b6d08c68048941116a11246e642299fa6245c48988b52642402427887ab1c3611249e18dbe830f515c7e9863d0c7635e46a692111b322f9436a8e0d030e245c48988b526422d4c8048dca830f0ecc1148231101618fc3dc818728ba11bca0d47c1989203643dfc02116bd1ebe26e8e248b131e9c713857b0b121ebc81a9187182a38123d7ce250f4e1ebc27787bd9c06061426e8e128f5f1ebc2bd800d1c311ee6320863f2b411ed62378e0a8b13389c3d385890af6434c60a8e028f4f38943d7849f094a38343d38e228f5f13bc70147ab9b92373c0c28dca8f4f36b45cf8de28f2713bc712478f918e11a230dc8b312b2186a3c5c48b08d11dee19a8cfc8eeb126c9e2865709011b0e9908fa688e31a5415c86d888d7190431f8063091a11aa162c2c525bd01a635b86410c7e0ad403492df122a11c22ccc01b008e14843198a970279148610581ff0ad2039a194c3290d86498a289c6bd29060a5227ac3bf17a912ce259958c88e705d495543ff977a344c1ff8d32863f096463941d9a9a60c3a0d8c8470e2d04760ec80a9004f04740138d49023a0764010884316162e841298cfb063e33dcb2983df012e33a4046852701ea32fca1e840704ce0edc47c8c0f0362261c1308cf3212a332c0ad87410bea03fc67a431f99f604742a388db106a00845d0811d16160e941e38cbf199a101c4d68cdd09ea08d20eccba103b20edc65f41d980422c2c5d0825303b2109447f887d0a2611cc66e808d0a424ad40908ce901b2303c130831e8a4300842938b0a88e7144c0108b0b1742094c0ec842511fe11cc290852b8bea24aa290d375181e00845238b0a88e704740108b0b0a3a11ca289ccf7174200845858a7519ba20ec12981d9084a23fc4b2811d2cb211ca27ac11d00422c2c2918473865a33a20ecc02116162e84129811d03b223fc4b28cbf19a610142038c0f19f620f44a9859919ee17d49be41d980422c2c5d08253085a428c41a8cf719f6254c3ba41afa5a612aa08ec521023a594c67b411d823a1dec3c58cbe823b2e8467c883900422c2c12c852b0a4202a462f90a314e213d47878d05011606bc47f852319e617d4117816110fa33a408e847301a2079428981d9181d1e2e2959545097a101ca0f940f19f51dee0108529161514ae3c58cf88a4314ac67c8cdd00422c2c3bd8ce90a422e8416b850b01511dee1ef852b99ee337467c877b00422c2c2958de9197d1dd63ba8c0e8ef71d8c3bd478b877232fa3c4c5f508fd1e165ee881318851e06310849a8ef732fc2038cfa8eeb101465f476f941a029a0e2c81f0389059e40f81668aef207c2bb466f903e19ba09ac81f02691d1640f8d0c8733207c1cc4257903e095a39bc81f1c79039e40f80e68e27207c4f2445b903e116a2b8c81f0ae10bb640f82ec8a33207c28c46eb903e1c4a1cbc81f072d13f640f84fc8dd3207c5e246dd903e28ca28dc81f0a351b6e40f8a5082ab207c0aa41d1903e0742369c81f0dd51b3640f86e88bc7207c2f146c1903e2a3a359c81f0f99120640f84808d23207c742464d903e2982305c81f183d17a640f881c8b5f207c4f545ab903e27822c6c81f128d15a640f890e8ab7207c46e4551903e2722123c81f048d14d6a16856115c5097e2c5825e86e30dc481045319f223efc7e483a11c8d132e12989b4821b207ca6e810d0da512ee667865288432994647860d191502de40f80b68833115c04c43eb802a00941d842f9802a0be21d5c69b07550f761e196e083bb0b64143828503b90be601282f8876339242aa437d87a206fa0f5c16b03d50dde3438717180e1c0c5cc435f8fce28543c043578e0e5232191c3a511b50bfe38496b885e3121c177d3d902850aee18894cd0c590ae6156804b133e0aec16982b921e50aee76f899f057639ca13ac27505fa00ba149c375008223c2138d4bb1bde4e3a0e1c3eb053a070a135c021010d002e35987d90015097e2c4902083c756642c641e19fa6050a0eec2f70aa1070e17f82fd0f150706a5f907482d3207c0298b56829f4ffc0d1831282931a8434d91a48233418c267905881cb55c438487070d561d743b080e50cb2594c35587610cf6214c3ca86db0286025a072c81f0e121c1c010849b0c721bd4255820b051e20747198bc727f20e4c0a440bb8dce02ea06fc6b907c902063f687f310dd0196040825e8077019401d875b1e2900ee032872d0e661ab4778903704e200ec78a87590232037c07283ca82333c543ac86ad1de240dc13894e50add00ee032803b0eb23c5201dc14f26a200ec08c81dd0d5a40dc13894a30add053e78a8305010e0c24032873126a200ec99b82ad0d5a3bc481b87592336053c2a491791d66436c920922f1fd2447429a9226829f0c24356903704e2396c2b740658d5a09c403287670f4e283a08cc549082e48da03ec81f1a61019678a93510d5a1d2a01dc0590076089c032805900fa0c0c81b9483023101f603286ad05fe))) (q (ReplayFast.packedGroup 6 0x5c00682310482388c6fb8dcd1c320b246e0802d1c3212642be80388483003411882cb1c42167412042cb846213ac71242b38462229c0028219002e00347118dcd056638642268dc1059615f401642cb893200e2159c017001a0b2c1598dc085970b2c2188a5b120a0d8c3ec8df1110629741c38e9b1ba900166d68231002e229c00282cd1c1908c60068e030d5208c210cc219002e0c246fd8de3083e37da1f7ceb507dd0b36351858884330034a308dad002e0034182805120e60b347118dd51bc608646eb444d8b0a3f0c21842cd801a1aac118c005002e3834453814b1c05086634c84991611080609881348297127c49041358946334201cc699007211144838f3d120a24e431e863f059a2afc6f085570cda1b62002c0051c32229c118844d08a604d42fa8240826b04d411885a30432115c0a1814b1f1e24147118699088a08046e04453826a08c42d1821908ae050c0a58f8f120a15ec22286991c45113600682b3002d04d609a8017008e00140068e190b4a370209ac231000a38644538e23026a0b2e2bd858b0483090426a8e248567013c2d24241802e38842bb8e1284630864701415382a6216c9e74229806e0acc96f4219801a1aa4002801725a6168470c4005802e00342a1800529621aa44538e210e9e24846e08e6d090e16042298dac800b380c00b800d000a16142be88a71b8200b60b38e20800b00144828f8f0431001631e863f04523e9c01685590aae00143348445090e123400b88a71b8236b46f8804f10c2090455942299276442c10cc78b1c4508062c58e2083bf008457341cd909620640e64017802e1e4c6d940179c06005c6d988a7001a1aa4243844d0b4e52bc6d68e211c46136c2498e13121238320e6c8170a6901a628080710ee9005e70188a700d20034320863d0c7e18ec3548229002e17d40ef8231040235e46b28d75151247340e684c10e1e086423c8992840317d4a51800d093e0802118c2292946190431e863f04c208640e68231093e14b49a694871b0508c600686a90c7a18fc6b9844d14d251cc46141df845217d4a51800d0c7a18fc48481df04c2086494681cd0a5a35cc53485c683bf242411485f529460034354863d0c7e18ec118844d1af2077c6ba4231921217d4a51800d04031aa411885c70132019a00bc069114e08a400686a91c42169c3648227093e005400c80170402174c16582310a5a188426342cb8ae24844a7c42318a5e2632100c00d0c7a18fc31d82310ff22d3c4a982010b8e3642118c00d0c8218f431f82cb0eca53e439785710cea0d5411842cb8c8218f431f9211059608c431842cb801a073420085f2802f003411380170b4e282c3138aae845300343548db31cda08a424f82cb0af616842348da11b5236ac7ee814a88d33704706845388de244c3618e18859736cc1148db305963c546e6849f08a6245c25044539c4622d46e142cb9e2a127c00686a91cda36bc6d18da908d2245c45a80891b4908c62968d828453003435486c9089a11445348019045237040f28e208453003436486a90c8218f431f863b185e30dc6198c350f1a11e44848aa480d300341148db300d208c400682cb1c0a114c6d942319b660034165846b046237fa235d4b5001a50cc188445389e23822165c49f08a501a600680690e9e37f2114c74f11d901a61148e070d6e11a47c789751c1201a46ee8da680d3381c2348f8f12ea245c45a86b70d2a11ac6e3803d00d2502c6e982cb1b2a37ca235ce07001a4124238423189ba3822114c74f0019052e234846f1b5d00b6395814b005904d6245878f21d500360068db3026a229c7138053046211ac2bd822888d708c4453813500a6389c2358229a886113c78a849f0c8237047118dad1b9a08a4706446b8462229c09a8e270c7a18ec235859b1c4637047128e2109b21f6c70985ef1b5a19f40988d9d0afe37322f7c8a7026a242470686b71c4a19043a884931f1e25d44658de28aff076c30d844888d711ac7118231026a229c713863d0c7e370470c8725201222044a08e0d116a127c5aa8f451b9911ae11885b3114e04d43378dac846300847118135114e1a3c1188dad1c4e1c9404386410c7a18fc34b846b1c4a3734706826900c61adc2498881114a15fc3718e210aba384a235c135114e127c48493c31c26388426c8e248463229c09a868f04623e3c2358187090e127c2f791571b5d17be09a88a704623e3c2358187093e121c250c46f20ce383a237c6410c7e3e62235c8a7026a1a3c31f8dab1c3e38742378e0b093e24249e18e1109b2386a118c8a7026a22ac043868f1b5a388c6e18dcc826b04d47018e2509d6388209ace030462229c71381351b5a00e42f78dc10b121b5448884a11c3224142ef8f8f255211ac2808e0c8bdf36b401c85ef0dab126471145ef9c4e24444ee8e188b4700e40218da0826b08c44538131026a121c12b45899c4a1354709417d8262095a09ace25114e08c4098801b008e389c0be8dc10086244426a8e19026a384a0bec04704221d140be4135826a3672118c00d1b6508a68368b54801b229c71284ef1c4a00343de8e2109e238920c3c5a31829003670187af0b1238943d38e27001a38448048941116a13c470a93c31fa636f42248dc8801b380c3d785891c4a1e9c71389090452061c00686d5046213c4710863f0c76) (q (ReplayFast.packedGroup 6 0x1c5c38194830d0e01d4010801b0f52285406580e91086520c3d486870e2e1c0c010801b142a049ca4d80e10e0e539c2a080ad04c24d3471981d903fe085407296b908b6110c4eb40f780ee51d454b40cb809601ce25586a9035d009e03a84a3093e14bc29c81530206009c010813700e60c1c39d8c07152e121c065940f0e0a5a3c9fc814d0ff200043578633036e0ddc07b414da81e314c5a482ad006234442fb91688197009c0398307026e040c29c852f093e128c03a80cb06ee26f2065c02104ca1cec1e882e51b3e09c477f82490196005a039c49f0042040c09b80270a7214bc2518075061a52d40a682e500e63d54172938f061a4ffca4182711622170c0cd85ff281e07bc2fc8a1c83370a5400b414d820601d41e841378042009ca7a8a97093e040c0a985390a5e01d428b830500a20c240758c07017a02fc9e583f5029a04dc1e5414d85b22d2209bd483074a04dc8dd8199090a503c34183cf0a9200046a88735188904de7d88353072617246a54027893e0084081815300ea006c07080e9026e0c1418483cb07a2520c03e8c0705b23034b4d9437214a00047d882b1004e0ffc5db9158826f128c24f8021020614bc03a83d107960b941ca829d052e4e44073820908d6005a081c52f093e128c0df8d9f271e040c00a80bd0182030c0708c07089a4f2c87e8def03361cf41ea82e8820714bc24f84a3037e4e3c6cf81530a72121c03a8021020603ac0289483180e164417495611692067438486bd0a2605342638df90a6a1b84a7c8a7b026e086423c92bb157e429a0a6ca0108f5040e297849f094606fc9c88d9f271e008400d8d15147203a47869483180e17240a68f79043a15b408182e908c60f5614381b682a714bc24f84a30042006c02783d5037e4e449c78401279e2b340a99483149910069c78021010e02f406093cb05d2066a1eac52f093e128c03a82f30422080c0fb85e907aa100406180168803080c027802100362b3408686bd0ed10f56101804f0042021c0008c310e760432179c0212c5d01d603a81979086008400d8402820b210c3e4407580ea0804010801f1086006c08294e70a8e523414787a90e064fe428386ab032e11d2082c687003e210c082852f27321c5c2428b4929da38ca082c01f10860f5203ac0750042006c68a807510860f5442187170a5e01d417984bf001a100424285390c72210c08284a3273201e427c8639082e152421e44f9988e4fa41478a0b1bde38ca1eac5070e2d01d603a8079893e0f6203ac021108601e403a807100f62a5c37481bf0c9e1e940828016857b51f438b41058d9a0f52067c1050a2a033c15e44df80d6145218fcce3063e2d0a165c0210596045a260c313061e103c10994cd022112862d485ad0ff50f861f08416891b03d427c448ba1ea2a6c94044799fe2497c843926324ca01043ed85ca88df1f6c33885ca88d7044c1864469908e187436044559cde183c30c8b6c88a701ac5c243718a0a167a1b7c36f06e10a7614b80e901c2006c14e89c30e5216ba226c021152e0aac38494f51c8510c671c95dd1d91107e19a8b6a882b06e43eb4413866e54ea1bbd2e118a50d765bf83b916e909de39987f50d5209dc507434590de0a9a18fc0f3063d0c9e010801b13ad0016002897285f300144b6425f8fea1fbc7a3424985ca58942d582a083eb07d47af905483eb01140208fbc810326ec0fa835d1f2101f609785fd0042006c21887f300fa1aac0408a0e8327050c2558096810301f4040828505b20ddc21885fd0fe6008400d872d0eae064c01882f9083d020603e85fd0d5610c43f68415004245c4188824901020f42124c7f30036092203ec5fd08621fcc010801b144201f2124c683141d01f62188415061a17f43f6808107a2105418685fd08621fb41bb86bd00fa0204018940e81031b4c5cc407d8d7a10549ff802100360c4c074843103fe082c04082e50ad200bc18685fd0fda18bc33b86810d060c0420983452a6650c429089ff00f9020621884150626082c0ff80e9061a4ffc2fe87ed0fe618bc1bb80210036020403b844d05f60c94193871104be15447a38297049111361538b31072e13f40184431882a4fd220fc7330eae175a205d0830b2e0dd421e4377882a0ddc205830d26464fd2205c377025e10542fe840b083e038421893f482bf057c8c784df2341057e0af916709ca45aa0afc4e102bd10c6313862f0fe6442436d87a514cd107e1bb84150d8a087a205c5fd06ee10540108055010e1694188864501a90dde2e9802106ee102c043862c881710541bb85d306260844311437786ee04bc2188d95082a102c186841f0ba617f41e892e1055a56e420994d514ce15ec5978d108863102c20f80e101d204bc20a80210036254c41f939929061504a078c0707a20f2c6068a3f03de0b944e1877f0c5e1662205c41f01c203a409785d30bfa008400d86ab060a41cc35a83770796270c3f48fb1081650c21bbc415107a0dda20fc5d30c590d8e3178a6686533ef47e084d51f950b3625282e8859701c417342c9a8860b92159cb1d0c590a06140864d05c90a06adc9625048e031c591427fa60e503a12fc3250c15090660389d08463142412342198502115412f901a8073007400a86de805b1adc8604017865209fa006c8430eba008400d8a3c800b229c15980050432) (ReplayFast.packedGroup 6 0x6be9788002826318449e78179014500f658f803c8237092c001403d807a52bc3548fd30466012c156811b0d1e3f9c2689233246e41fc91c829d008211ba08dc03d246648dc2788f56807b48d4a5786a90d263f4c11981310af616a40d78fe70236052c02582ad05ba48dc7ab907f21ae134491c922d007a112413486b9086e1c940bec9cd29b622aa0a5c17d046504c658f8d168237147c3d6834a81ef01c426f40eb81ee1bb2034c36d06d64082001c0eb1d4a000c0348e6d046501a68a3811b20ea03ac75291dd02623d246cd84d709c647bc8fb806923ce1a149014131a40a477408d80eb1d4a13ac26a889b240247bc0988d9d02fa290c0ec411ba40a08cc0758ea5000639b49d491ef228e477401080eb1d4a4c94351830523ce012c9b882ad21a250840f1920282074774902848713e615ec82684d509d6008420091ee81d7480c119920500fe451c169810300b612e41b78103046603ac902811b21a201fc8ee84ab09aa13ac5a491ef2402030ca5a93d50bbe0a92081d147046603ac03f82e90296127c081932481d7481400180eb23ee13a47a484e112424772075c0eb09320e748ee40eb858248141ce91dd264a1354275830500a247bc900914701862ce404b93dd1a764f543c080ea8583481408d90d100fe41d43cf8dc3073a4774a3f84d505810e76902800312423d2426e839d23dd0b068f393d923dd052e902807f23ce12ac5cf814b1e9108a601384aa8237046c1ea9204823708a4160828b00fe451c173811b00b508a68f786b900c20b04145807f23ee0fb48a392050d2a232c21c897d12fe508443588b5045241d41828f4909723dda200d2010aee157498c43ed892612648f3890923b90f5626e8f4900fe133c26a91f723ba0dbe1b7814ba406000c490814b090e479c18291130dca1a5418491cf228e5b2c4bc93291ee21be490387e1296248021b7d20306de3a9483a8dc3115a3cf41ea849f23ce5b2c8a343d5800624847a48b671d4a480c7a4839d921228ec8f3436fa40a480c52287eb1d4a124c8f3890923de416c752836f23ba1264901436f890e000c490428981860a221abc42f1321010e02180412aa50d568aa915109aa457a178c5490b990b6e314892a839b18740e642d1907a04a2165ce931da10aee1bd836f240d0a76a658a9c852b0d1415c4275803604f41aa8a9684e317aca64917884730e4453b40758bb201d4657421d82ea4b1a103c3ed1966184c64e41fb83f6180c47041fb8ffa35ea05dc26d017507be292849483c3014c02e41c3a9ce0f420d7c59b288506ae7e98159809a165405341378c6a301c0994069894601a208bc6e7041903de07b813716f1033e0b58ac2819b008400d83a5035e08cc067852f2906301c10e93a7263a045c14382850e520784066943703860fca066c1e10042006c1d281af019e520c10e931d046614bc9d38117050a1ca40668f1503560e7c0ac823901c2085c2d48206835708740d783a5019e00840f782330a5e520c9d395e7038e045c0f0807d2d360e9419a91590baa586408440cd874a087401081af019e520c5ec81e103de08cc29793a7022e0a1413c931d090e01f438682db04965b9c1ce8b77004a08e4122969b05760c441a981ab019a10fc390857b096607ec1b682d083c30e940d781ef0466033cb299483043a4e9c1fc8517038e25ac01095e7066a15aa08bc2e3059a045c20781e1061e533432441e184120a7208bd31d00360c4c14e8d1508d6536400b40cf83c207bc1d28c0725e209c40678423081e0bf4a1b40cf84e2038401283a5290606bc0f7811705d24bc498e8a270042579c14282e703c208cc00d807d0a0e11f49ec80cf060609d47e981fb098602340844271874a06bc08b82e903de07849789483263a0a14010801b1e1a00ba125c3a5050a0b6c12541e1874a06bc13881ef03c2045c14a42b19066289a14ac9a1144d045e1d281af2906087498e93a7022d07860f781af074a507c38b93bf29060e940d7827103de078408b931d25e1045e0109047074a06bc08b95a926e2029c1878c41009a1bc432441e1812e0e940f082e884e3264416542499fa60bc20a8d0fd090a1b1c0a8421da5e207be1d28cbc835f0e94010801b00fa012c50088430466520c60386870f5a4e6438b8073074e1c0cb238a150e6635844eb86a9037e0d1400e8c408337005462041958c3a24aa0c5d40f2d521d2a0a9c18b15462bfa09bc16d02e62ec207bc16d02e2306a072c9b90061032e281849a80eb18346554073819601d4010854501ca04dca46830902a61c1c03982e501ee126a0a9d4e7291a0c2498f413781ca008400d8687291a35243819539142a0534ad481370a72085431c414d952e01b422941378042006ca4695390d0e1c0c50a94430e0e5a3c00b40e5997a032ca7380750042006c1ab80e50a7204dc16f84a5291a301c6a4846b0ce6005c33a86f50c0e247c186413781ca01d4a4680738042006ca9c867300e503961ab80750042126c09b948d01ca54e4a458142826f095ca3a94b881cb032ca73809706ae126c2a280210036523441187030e0a54e45cc8a1501ca0b94623851081cb03dc98a40cb90861c5cab888430e2e1c1cb47870329061a1ca7380750042006c0658a97032a58bc66082b90f52285403983d902862fd46438c6b02e6025c19440cb9086))))) (q (q (q (ReplayFast.packedGroup 6 0x3d422c84fb126e21fc09193cb13dd092e11187c51082092c3af87fa8497036c1e182108447326c6448afd0a4e03646ab853315fa32245c8808d192603d4148811f194621ec47e824b0446036c3af90b684970fe41fe838918fd038e1078bff0bea038c4958bf481c7038c1078bff0bea2dc4243847f015a3d442c780af1ca1038e1078bff01c659fc125425384a6036c850853317ed092e06d82db17ea2b4c2938b7110820b5c9cc846681c717d43af8bab01c508461e88002841f17d4307902f20321f145b880e301b62824010884f20ee2284569874104be2fcc2948771077a092cab24107820e2fda101cbfb039a2ff20fbccaf039a32a20c7c55b0f8e1ec43828b98826303b40c78c6e81ab292416982c71cd5021e54c80d4809f013c10181f70422083c3358233056e0084043813105ba193416094750592589414b841b050216ac1508acd0a5a142422781930c450b2610882c128ea0f2a160c20303ee04c4326820f0cd60b040278acd294a2a1455982b700fa0b740108087046608440b083a500e60f2cadc8769050237bc15083650bda14bc2848d2f16f62262160c2b70262080c16e8021010e08cc2d5962500e60f2a098c23300e6008404382b7046604c416481310582008404382330a2e083c10881f7009e0f2c5dd83a504c601f4a52876906ca208444f83f307fe3112098c0e10042021c15b813105c90b1606b840705c2035a160c2111d150ade119807307a10ad63ac8761064d0abe0398232854b52dc0014095812a4d74985429f806a0d6a14cc02f0532155214ec66b055d04b609683708513124cb65406980d20a7a0a6c75f05a1026e04d814c84cf00dc162422384aa0f72033c6a900cd00ae015856483e70084152411d804204720f6c68303e506f69ee8e5883770ad41d5403f8d9a00fa0b1c163057d04d655c80d916e1045e0dd96a681b7099c65880211602036c6008953196a045c6328413053a008458080f304ce32c44a98cb5106a2e5412c842b11fe21f409a85170a72132c646413584ce4d5c658411784ce23d465840db83b6036c09a8b9481b70084580826719620a2406d8c97022e17d4314861f193e32b40f6816d1729045e1338cb11256036c64b802116020a240ed8d3904ce32c44238c8d2732319425a8875125a088c9968ca7195a212c08b8a0107a2591206dc02116020a240ed8d3904ce32c4423853301b6319425a8877112e196c1338cb10bea18a430f8c9f195a06f42dd8b94851300845808267196214741ef8c9684cf00845ca8289196a099c6008b0110b2035a144c83f0512099c60080d7140256da157c5790eb63012144c0211602145c2918803192d099e133807d196a0a24066823485130a7465a4267804214a45804135996a30040108b0104ce035a08bcb952cae3002081c08d191502e61658ecf18d502c6280849b06164f1432c86570bd21202007c00f008b00846ce400f80960114010800f0346030405882ad022e0b7405c8103234a4a6c89690fb08e61b9c106813524fd045e05c920c801f068c1dd80c101620ab400782dd022d003e007920c822f0a2405c9289253644b408b90fa8513003c8d2410381724a6c266926c808b008402284872971011615b89e7008a00840d180c1056e012c13c8103061a16d488c82dd055a04d434d96e5035a4b7c45588ad0fb23cf4238848a820700840d182b700960ab413c8103208d011601081a3056e012c28b82c10512145c06082ad04f20b7418685b5055e011427083e90d7227da157c2ff099e438c1578ff685ff3fb415790dc8583145c41482b780422a5c11980471be90abe35c804107d10906b62919a83f30edc5bf401980aa006402b804903f2090405741f980aa07e2120c57b165e03ec68841f9809e07e41894205869e25c20fcc21300ae00644df40e595620c3a00cc36d06de015402b804f06260c3c00c84c1081e07e410982050222354c1ca8325048d0066120804f00aa0c3c189836f01ca006400a8ad1015e0adc160424186de03943c3807d1a0202ba072c36f00aa01240728cd5080508c61228e1681cb03941b6805500ae013c00a8313061e0adc11882410e2a14bc62542419e8e507c1e84231802a013c02a836d01ca0084189805709820dbc024883f108e105c5508c530466099429782a081cb0084157836d06de01540248057009e004c1898241072a0e4417f842309821004072850b281e099420b83d503262a841188fee8803012402b84008847004c1b6824105fe4d2c1b742ff8d0e539c660424180aa013c1b6804900ae0b9412081c309810906120804900aa0b94027831306da0dbc1f08ad123760f4402a804f06260c3c00a82b70092015c00988430a32064a120c04f00aa0c3c189836f002a20fc208842305fe0902211c05500920b94201c3d106d910065a4819287ab26440c943a78dde1a2411542af8092013c1b6836f00aa015c00a8313055e084c1878313074e0bdc15f8096874f0e9c1578417060231a43f887f70dd50db61b683d507db280400143d5a0de0dba1d3c6f1162d0dbe02a804906de0ba41e5836f00aa012402b82e529ce0e76a5d819286df0f241d3800286db015402482e886d714bc010884307be15021a5c7090e0a1c1c2259692858319cc27342a58e121c1c1ed429d880e035a125d37f0f39076641a91d301fd) (q (ReplayFast.packedGroup 6 0x4fa40fd4167812e18b428b83f90042376c9c393c3031a2c6c5238c1a824705645138021012e1ce42a0883f09a6308c12b8b4301b230da067c2330a2e03440108159144e02041fc82b311fe21f444e80cf04b2048a067c021012e2c6c56e962f019e3f12091c097096a048c65d8c0b173a08b40f54081855a008404b831302ce02040f08a2d0af606aa040c167246a025c829915f02b2289c89e82330a2e0c3418982ad009e3f9c1b49153040252d4172915506ee3ab426c808107be15320b3c31304660c346038159144e00841588167071603a40e59623053a0bd61bb82e8853b034428b8097014e15a41308739097a095a0b3cc07062608cc010809700fa48c4a07907704f60a7459c816701d60ca2158c15929aa143c15882f48567025c213842504b22d12158d07706c648c20fbc0971b0207dc5ea4257812e0c7a0acc021108605642a041ab815e03ac7f341599ada5234343870306be5234157854707be210c04b87a9231a056405780eb1de63f2c2778fbc82b3025c0ad82b28237008459e87191685001612a94fb11f626644a4888d1202494c0458004820b176c12740fd804202b408d80210c8e056407c8021015a095c08280fd07f2046c18941058042095c11981ab2b564ed40588d4f012d03f606480210a8220bc082807f019a07e44b580fd2bcd046e01090472906041408d424f893608ca082c105019308cc06485391fa600840ac40c98a72211c12780c929061c5c46d8e01283e0ac2127c5390a66211c38b8e010e06353c04b913f229a13bc799917d09aa450a064c539019106964c0824f116219c40d2436f802a007459342c181b20b0212ecb4516362d0c5a38b3d080e0974304961e821b30c4086436d81b207e21b2c54f069a1b644be897f121622d42228f1120a90d7682f8e91233e0e848bb435981e603d466d434f8042579a1a3c34700050bf606680028593030c16442bb85763f7a04fc09f061e0bf4a79409786b20d3c0e1809686b72bd41df8ac286b3025ca73834f041d0bde17b946b07190d3e04b94e70466142c1a78e7109350d3e04b94e707960d3a1a9c46d1fcd093e3ee824e869f0ebc0014347874a1f420b6d0ff02d90cbe26284c70cf2351201fc03f08c105b60b68784865b121c0588142864b1e6406d417782ee351a190d54517710296a6f83cf098a118405242ff989e1d9a17cc5a70c71035606a946685c35a6c56542db82ea563216bc1752581015e02b867e85a31a54005897514ae4a920e6c1cd165a0d4a165c7e105250b2602793ce8583147437b42a587722f6a148c8331a210a0e20b8549004509f62b3830c84f7078418941f98e7e0d741de81f883b32f540ec8bce82db5a440b681711841097e3b385490e5e0fca12dcfcb1f8e13ac7de4253948e1e5a127c6a10505092e2ef936b004a131a03bc02100ed080e0108a96821f043c09a8b71172212345c540058406494c03188352c5652041e087770d2e4c2c35b874312ea3cf47c788a908ba256c37e80048453097c20b422390461434a8884808423539cadc41bba9ce0f2a030c0610375024696e87ca811f188c8be89be811b2ebc0468091011e2b1a046caf9011a2e32107c26f0005083611484ae840f0f4c206420384aa2f7ca7d41f79afe376453841efa5963bbc13d8ff4839b1a241a38300832b38b4a0a87370c090646059820c829b0cbc3b7413b854a1eb406d411f8f76309a07fc60101fd045e72a81151e0901a60348358820f2dcc08e4103a83e503a03ac0e300fa038c2fa80751d16081a03ac5f501c60084083860d022e01d441a8aff04b231c45d68103101a1ecca64950f0a8606546528aff029a31dc5c988fb03224eea081c117020e18345d68021106a2bfc12c81cd023e07bc0a68c7711fe23dc43e893505f21dc409d8b8703ee318c25a890309b6491c08141f78e82210c3848bab1e8d04ee41a860d027507be08381170042183403a81cd023e2eb441a8aff04b2036c13e932b11ee0be43bc877718f234fc65241cd8c1a2eb4638802115fe09644d381ef09ca0cb42c9827d14e5047e4088117020e18345d68c7100422bfc12c811f032b1dcc06d411f8c1a2bfc0a6811e827713c49ef813a829b539c0a9411f906a31dc47f887d023e04eea738c62823f240c3808103992a0cb40818b92822f038c08b94770421045ea3b8a00820f038c38c80e300ea00845818cb30a52045c0838b96822f096c41d865512d22404aa287b718ce547464183fb18e9041e1db8c7481c7008408f80e316d217d408b8c030c02041c5fe4117823e038c30c8603022e32ba08fc0e314f22fe430c8ca0822f038c5b485f5022e041e5b8810721d2047c1db8bf2823f2b4c12c85170b9e080c56981950a662fd47a8832117ed041e2e7820315a6073406d83c3032a2fd47a88a372bda094c0838466822f038c5b485f50c322c0c06c8c75172e173c0fb8b03110e036c08b8c990522065464741178a6643a2071c5f5041e038c30a811f187e32740108aff01b22e4c3e2814d20ee036c09d841118e220e4640816b022d047e3c485f501c61854301852b0446092c57c8c8701b2149c4208a6f0cb62e3411b823b0a6602349e88c910962044c07a811f10ea24b492393cb0239092e1278223108207341258b8915722e3c29380d914de196c11b823b0a664f445c584b10226) (ReplayFast.packedGroup 6 0xba418090912379017e045808100aa08cca078b39055e507cb29807d001a17d4af48dd9004253d402f832909da0e94000816c811701f4010808100aa2a5ca078c072ca608cc41f9399001a52c425295e905ca0ba472f839504ca05a202ac83f273201f40108a970116027c02a408baca6020202ac08b001a015406d807d004220fc9cc8081147e52c4a7a808d134e179c1e88a01082a0aec0e0408b8096022a04fcc07052902361848305281e15e4355827c81170834040c2330ec60034039807d00422a5c04085bd0c520f6441f9399180e0d141be4081801a1d8c31483d900fa008454b83df107e006c0028d490a160af4419400da7ea0204006883f0316503c6618707283e022c0474081810200341e840818102026c0238b268103008403e8a97010206fc045c05304fe20fc010801b024e1aa43a34081907e09fc3f7939906890036039800d0e3633ba02ac073001a22fa003c005012e008402a8081074a001c9b6808d19162d0c5e88c37011602bc43d88fd084a1014691408d8042001c9b68081074a001404b82330a66023405c809f10f623f41c58424813f025c010809f04424ad461740b9811a08cc2998021000e4db404083a5000a025c05c8787019e03ac21288ff10fa027e04f809711d503ae1fc818f0a1d033e010936d000a025c1108c2f18364ad443d88fd084a0fe40c784f6817300141e88080811b08cc29988470042001c9b6808115ba2cec1d280971636101421288f7119a033a003c00500aa001c645802116862f440458081074a025c1e8807d1afe090c07994e719c5001e040800507a202041d280eb0f0e51dc119807304b2254c04b800717aa2ec45e684070e9a184c08f81d91786103c4cd4007a8ee09644a982330a66001404b8007101220d46478d671a4e35c404580f502e24ad443c8875111a24b40d4936f09fe062420c8d76800f08cc2998005011a001c04b802101721aec68d408d812e008404686bb1ac5001e0108953000e101c12c8097085a23ec46f82330a66001430981710e9a0e0408f854b06761eccb11841d18fa0d6434540eb8042254c5a3883501020e9404b8ac304aa10b447b88cd046614cc59d8847019f001457a809727320ae41618b06815f025c4758c36813f025c1608bcb01163212040c081000a1e541074081800a0084040835b000502060028097004202b404080db013e2f4a040c08111b5027e1df9394810300143c3820e80ab001404b805504de12f202ac7870646025c25e4007968e08cc0028c8f04b2025c28b8bd509ea022c345842d045e501a002c08102b200143b48005000e211c6b680570d56283c398808107be520c0ac88c3013e11a405240058102015c0038fd307be211ca418005118601542db8469013f3f4c04b838b0c5a0c241aa4055800e211c00288c300ae08cc7e981b11ada01546968f9d26821c7432c828703e6252a002c057000e08cc7e99483180e10741ef8021012e00144f1887100aa196408640058102015c00381b10e061c140ac8a270042025c6b88b3d14fa29fc6b78bcd0baa0a1c00282d90796239c6b44081800e35b40d889fd00fa025c05780eb1f89001e119851702b2289c04b84bd02b21ce4513809700422d0c12c842d11f2261c47d89991afa020403e8d7f000e17d469184072735001e6bf808102b21ce4513809700422d0c12c842d11f6237c6be805704f2348ca4184070e920e141bf81610676051400380d12946027c1d182d9073d027e6bf80cf1af9001e0ac8739144e025c0108b4304b210b447f887d1afa2a2c54382ad04ae04849e3800701da03bc078871f123a05dc21d4081986e020426980810bea056439c8a27012e00845a18259085a23ec46f805704f21af412b81e903ca503c691966d260d02060ac8739144e025c0108b4304b210b447f8d23080a291a02bc159144e008404b80570d7a08cc9cc8517108e02041c582b315a223fc06884d318462d0c3308c368103015c9cc88470d7a05640fb80572732211c119851702b2289c04b808107ae35f2040c0572732211c40b882f0466145c0ac8a270042025c0408259085a23ec471809f01da08bc38f891d0516516c1eb8d46819f025c25e8a630ee61de46a3409f80ae4e644178159144e025c12c842d11fe21f41198517024a01fcadc40579bb2015a040cb4316361f4c3a485dd04ba39143b58b3e80af015c0108159144e02041fc82b3012e033c3258953023603fc04f8ce481ff033c0108159144e02041fc82b300ae192c4a9811b012e03fc04f8b9c81ff056c0108159144e02041fc82b300ae033c42388f9130e048c43280fe82b700840ac8a2701020fe41598057019e192c4a9811b012e027c673412380420564513808107f20acc02b80cf0c96254c08d8097013e32ea07fc74901fe056c4618d6a823705640108b4516362b0c5a388650235033e0ac8a27012e12f4067409f91ee233447f887d013e12d2067c1590e720084513808107f20acc47b88cd11fe21f404b82571686338c04fc0d101e6240c187807f05d60c7417240578102033c119851707f2025c187812307be044c31680570bea027c0c68416813f301c0c5918d109d015e04080cf0466145c18783f902460f7c08980970042056451382b30c5a06c438188ff02ce376c1f08277013e08ac02b865909da0e4c389418d8bea))) (q (ReplayFast.packedGroup 6 0x854027805303fa08242438f171242522c2d9867700622684020c09b238100c62f486a70b82170c0158176801f0c1c18480410062003c0248061046e0b9402b89a11d5a0d5c2d583df020d018600783090082015c018800f00922cba007c03100820ab41798309001a08cc1578c072ca6009c0308125046e003c09b80bf0be207241ae4061890e07d403087690af60d341b286b71c550186b29848700020cf431c825b233e018482f400f824a0e9400784a502324622018c00d006101861b4924514564a1a021d0830b2e0da4922927509aa4a12018c031008e0104184830704060fe406883a5082e01e41728233055e301ca0f82f50a2e56e41cb8f0307ee20bc0e481b50086035c25d95510641010e03080432a8a07aa030c8d3182e4f7c057404383e255140ef93df182500c60208309060e047c10189c5017e105c018806101220b740548c07008502a61f58cd50e76208c146909481230b941019653238101864e281070b5606740304031938a030c018804106120c1c1d28091020e16ac0cf8393072a26f4841800f05c902460208079855e142a030c2af079500c611b80bd00820c1c00693cb055e301ca4180310a160184354822920f6074a030c00d046e02fc0928c07026618d4119805305e6080c030849f00f21a9c2d985c3020e05a2030c00d046e02fc0208c0704660c1c05e93cb0612047c1018b81049e12941728043882e074c048951a8083037c07180d5090e02a402582f306120c1c101804302861244092823700a6089c1ec8921017a2e6c2bd859b0cee1a4c16b88d104d239e432184370e4a01cc9e580db054e1b3c030804103660dec0be4043860e0c24179804b01be038c243810b1692010c030ce511f463ecc7d6901d006e0c5c030404381c6121c18380df01aa02a402583090406010c02983d90d4e166c6f7823300e60f32021c48702162d245038043157a058c66c92df016222ac3ec955905ae126478990de81c7037c04b80e3004e08ca071c0a90096038ca5884aa81db12b429c81370955038e00680e301522b6c09b40e3809612aa06fc04b05e60c2408f80d501c6037c0b589a1029207d496f88b312161e6c07684ab21222fd42988c6b02e614f40eb416b81aa038c17980df00960c1c0b580ed16920834085416b80962cba076c14922d203b47238fab0cc63f22076d5310af6163c74785d12185037e071814901aa02a42fa82f3060e047c1018125046e014c11380bd02d60864076848707b2166c7e281b311564674861919b220e466406f919081db0fe41d282550a2e127c0768bf5049a094a12ad18922fe133c8cd421984e620b45a44137846e02fc092813682d7012c0548053044e038c06a82f3061205ac006821882d726845fa8c6b1f8a39744ec8a0302d60d9a10cc237017e0494054804b095a14e409b40e38612417206ac309009603ea054c04b061203ec071919700960bcc184830701aa09540548125046e02f410e93cb2522448c76e901b214e4afc4aa83a121e22d2493e40a984aa0bcc2db8219038602a212ac0d500960c2418382551dba4aec10680970932497a12ac2f3009641041018125046e522c10e80bd090e095412b8e5306d208cc0138ec484af1a6c13388ad1e7a4af424388cb05124a9435882332796009c15390e684ab42c48258e670d2a2c24119903b00e600349e583cf054d0356025830901c6035427584d91a6a04940ba82d3058e398a035cd6d00d5008601082c8839b35b40e640a59ada0292121c02104f50176010805c846f00844744135804204d2117c021213d06560108194845b35b414c422b80420f6a0f0c02103c108860108270841f008413a41fb9ada34520a9c02102a507de010841e83e70084140414f8042053a0b4c02102d107b6010843483d7008423b41e980420e0a0f2c02108510766010864683a335b460641cb8042167a0e0c021121906ae6b681ec8353008422a41a39ada35520c7c0211c5906366b6856e8313008415041819ada27d20bbcd6d0db905c6010954681530084054416d9ada1f8a0b3cd6d204d056e6b6867282b3008432841459ada28e209ecd6d142104960109178824735b450741219ada517a08fc02129e9046e6b68550821b35b44e141078042099207fc021164100be6b6802e81e7008458a40f180422d32077c02116d503b60108af481d7008455c40cf80422aea05cc021159d02be0108aea815b00845b640a7876e2eca04cd23505aa3aba046cd5d09e228ba045c7831b1501c6a2c85f080d7210c5074049804252e200dc01b0ec21d6419381b08037006c0268047009200840569047010206c47008823104a015c20e87031066571c6208107066a2ab200dd48d056a008471680fd015a0f1c7cd80a7011619642b4806d00d60204038809929d2006c0e881ff0625006e010808100360f7c6a48637029d022e4228021269a411c0d18a410042029c0368071013201bc0568e2d208e020417187a5137e211432f8237269a006c04b81110db6022c39894e90ec2283a045c18128f60a0a040c021237e03f201ecf350ff23d02008c0110205008e01e802280bf19f411940558e7a40aa006c05f01020154119940f16721c14a41855b00fa008454b94f5180e594c41f9399001a006c3fc89f50c66022c1438285141e1cc409e408b8042053c9ff830d05ca) (q (ReplayFast.packedGroup 6 0x524324401b803626ba01bd653000a06c438283df02cd008605382a5176500461568011006e268c119948300420f1c42194e700e6065c031809101260b7c8cc812b05b6178c08981c5186203c406f926d225a43ec81492b7062e03ba078cf651e0a3c947be80ef8b0a047206fc4ef21c23afc36b91208127004401b8021078e018c119807313460c3c08982da81230f1c031868729ce3bfa031c687032e539ca468233094a3c54a9c82e50d523612010c2330a2e00dcb2989a3090e00441d282ad2332040c010849f094a037c7c082d70962044c187831105b20fe485280ef034213c40318e751cfe1b940c8406380660454031809310ce235c19c8f5d01e212ec05681f7248e24d404840ef855a4a24775912d21f6045411240df846600dc010849f2906268c008800f02d211ac16b4021a58246640818c07006e594c4d1801102ea044c010830f062204ac16c90a501be0c2c3b482e129be2aaa06fc1750256037c4d18113000218e41098583023a3c9427790e1062e448206fc9a30bbe092c0008630804300dc4d181132332040c008800f255245f4010923514a6537c00083ff102a177c2c14037825e3f4c11985172906037c960800500220e941568175121200dc2fa93c30d9206144d0815d024a3e0412183f9061e426ca4681b11b262e6c2e280ef022a036408b8e6901e63b62077cf5d01de1df43df415d81be04bc9608175006e3f4c172801101ba4b541868ac907b103760078233061e103c84d94cd291a56e201bc233025e4b040ba89091fa6037c0028011055a05740ed8037246a003c7c084f11dca123c8579313022a1a8496f88b3115e21cc46b80dd067202cc18a912b081e533201bc233025e24247e980df2582001400883f9006e0084189403787f23f4c10f83d9291615ec5cd84d11dbe42a401b81a482bb04bc9608175024a3e0427892ba825f08cc06f92c1000a00440ba812f028e0cb409541478466003c010805103da050a097d2c102ea08cc06f800505de0b9206fd2c1000a0044119948301be093c3e4882f05ba176c28b83a5233205d4280812f009a110403f80390382048424e891b123222444b1865503d6494c3bd87be825f49847b684eb02964aea06fd1990466142c0d8801b2a710346364948b02c50046008800502ee0b9c960817501a205cc9ec82be81a305dc3a9801182ee0ab424389a305d20a1c142801102ea044c06f80d109e205748a5812f028d057665e815d01be05ee1b6834e82bb0574066914a82bb05740bb80df134600440ba811305d20a1c24382ad019a051e27880d11d524454b77920923fe00cc08a826d01664ebc0d08433028e3f7a0aec01101be13c4068817705d20a1414380cd025f5bbc34f920881bf268c0088175022605dc1748285050e08cc0bd81db025e05f4754914b1e9a4454039826b061245f47ef923529be00d490780e30fba037c1bc91ff235e05740f2417d819a05ee008817502ee0ba41428f810187030c4e2401182ee0ba4119920d234a00440bd8f8b00e60c24a0f9235019a1c5c0a9854882f7469400881771dd64834b298115019a06a49638639032e0d3a0bbc2fd01fa2c7c7b6804505ad05ce2558143000905a6603800f00a60ab418282d91e2a05a409292a901864a344fc839b0c4a41140b5c1d1079505a60ba91a5251244b494d898921f5032606482e882cf20cca968b2e80ab015410680f880ab14045358def2722054439e8f0d0f224f149db805526d6177c28d84c50cae19e415182fd0769058e0ba8f81043a136c94d415f8e161bca0a9c309050a4b6c4e2414f8ab6060204cc099185500fe366803e8293206c11140f38b0e03ca09ec6a903a904b602782f28233031c096410d9a864e62085c0610aa503ee33d81aa81eb121c10240f38d4a2e92071c69d1265037e1bc834281ab0edc1d440cf81020762058c3ff1d1102be3298407015902a62b19200803300640c140978baa1e7c06d40918e9226744d5835126a50186030801307d901861e880138026018402d4013866e0cc411985170026539c29c80cf02a606e41df95f12b6e03cc03e853a802708cc039884329ce1c5c15c809f0696004c324844f0fce1142030c23329ce145c19a884306d6317404880970a721c5ca41815302b6047446d8061074a377a048c33500c203d428b82590b7e319c42184090e2e0e9437d932b11fe24d427f845708b2555c6304061837210142038bf100fa319a02bc00f061901060a7800f801e085402b80410cba01cc28583d080830abc1e88057001e0abc11980610612093c04b8c0700fa07f410a804f04120f2c02082f52c4a33540f98b850be214245bd81930052522c3d04061856e003c0fe820906120124157823300ae0adca0f852f2906003c023809b05ba0f2c10480e103f60184115816680c30c1c765832a80af024424382af00ae003c03e804f041a0c6402582ad00c21da43cd406180c202461198517055e015c0488041165d024600380050799023e08683ca80c3003c0278057042a16dc2d8807d0412188c0af80c3012201840bd86b329be023a048c5e127a61632030c09b0279015e1848031163e003c10481fd00620adc024c0e105ca08cc157852f0e7606241e540318062003c03e83a51fa6010402b80490466145c07d84208093003c10481fd042a1a3478b4031801e) (ReplayFast.packedGroup 6 0x268c0358113214a0b649da801b00ce268c0358113214a0a5ca7392f080d700f4316406780aa00f4031cb2f0009016600d821100ab015417e801b05ba176c852803d1895015600d870911ea029c02a80a1134600f400d86bd0e1223d4603830f0762044ca1d811080ab006c47a80fd05ba041201ec03d007f006c08694e7019100f601e803f003633540dd404d8da23dfa01fc03f1c9e08ca01fc01b29ce520c01f82d90d5a016485283ad0e3e2ba417d853707960d24118403f8036539cad3803d80361c241198a0d00671294117401b80c6466c0318f390036018c26e917e803700f4031803f00362b1479c919b09e2465a016c6b90059006e031803d04662424548801b007e0b6402689a1000a268c0898011055a3ce474791752336441c0d6919100661a5405986d9010a25d201fc03d046601340318909134200144d183b2807b018c0554021867a4fbc045401b807e268c2438021009a0ba4031801b2906301c00882ad11b601540b986ad1e2a15ec03385d50cca25ec4c7806d019a01ac3e9883f0546213c2f284a10e420fe424b92e716fe00f406c80b880db453479984dd228501ae62b8ddb275e125c05c8beb16fe2fbc9f088d880cf0134174805502e63c5402c802100c6006c603874f0b42089c24b8ddb0bd6062c2fd80cd01190156119803f0042018c24f862c807f01341748063000a3f4c5974021809a0ba41738233004209240024021809a0ba4173801b2906301c4d1802100fa20fc176886f0d82005400e80c71cbe041c1cc8151007e20fc0a78128807f3c540b94021803600fc421882f134612c40108002807f013400d82e705d2301c11989a30e2e5a4c00e8e5f007e01540b9403f8466268c38b9693018e007400a9483007e1b043568f1502462d44882822701f6041c1cc406380ce5234ab8809500d6018c07c406b80ce0f1ca4687030e0e210c343879500c6013400d94830466004415680cb0bc6044c262848702b600740128c31061e173c2ef8665050e25d403589390e421e8c5e095390b723e6c22f855f24ae3dec27792b080cf018c02680670466145c00d806d012a0e9404480c509750226119801b009a01b404a83a5283e503ca4181c10796037404480ad015e07ac05d877329321d2413c82d9101a1ddc47d8c1111be17d41bf838501aa0cec0b091bb0746528c62440dd80da08cc28b8095074a0316aa283f9177d02ee189830f299a103c1f383cb020e07ca056c9b1015902be20389b1015d025603186488043071c1a7896b15520082036c04d05ce018c1198173073a019c75680550c91019e0b982330a021922031c06d00b21ab4119851700ce3c5406e838700c6507c38b940f093e268c243804d0036520c6038095074a0b6457480bb03ca12ec306831b046a07a41fc92db039e0e3c0e68310812b000c119806700da3c54031941f0e2e20bc24f89a3090e013400d8011055a0334041817b12d607e47b58f830c1e1a5406f80950b523c0205dc0110176037c0728113018a3c8c71c8f830d2a0022072c1ad00220ab407284f121ea3b841208ec3022a542205dc011055a2b142d485a70176044c07280f321ea3b849628697001103ce07890e5173e39ca078c69505a2002473e40e59e463e0c1688f2a8177520c57481ad0d5a301c00882ad01a61a5c36c89750fb203bc1bc8091060606dc39080f301ca03c40b2816f1e4638e47b780bb1e5503ce87a8ee1250212dc89340f189ba2a02077cf010ae6407a048ceaf0012435a036c23300ce127c06e80630a2e268c026801b00220ba417283a507220c4c18783f9022601b406f8091270e1c9c3d040e58d2a11c44ba897d10d603947918f01053e38e2072c4dd1b0e2a047718ed702260f9473e40dfa4fa3dfc76e8b9f25790376033806301930f2c0d7408d8bea02346ae84db23e502467ae84ba80db004406284311ed60e8478d40638a8a018a033c04d0ea601b47e9801b074a0134119851706260b9414783f9297626445888def030e019c3d09545097502260fb8d0680db3f4c002804d17c2006c0268313061e01b47a980050466004473c84dd1502126ca66850507ce091c06e810680db0b946038843291a0f1c1548091081e041a026c01b00da029c1878233011201344d184a514950136044801b00da029ca46948301fa0b74055818f00720e9c0264089803601b4053948d2906037c16e80c90072063c1d38089009b01340b54089803601b4072810701be029c064818f062600e41d38195000a0b74187948d0466004432494cd02320f4c1f383cb048e0e1c8dd88d51dee34acae38f0b011222ac09f84ef236e0f8c19f40e581be006c03680a70192063c1898039074e0b74187948d2906103ca6683cb03a2013432440c9803601b4053830f019208ca06fc01b00da029c187823301fa03264d1876c814f1c5c417948d00fe020416f89a301270bf40018083869e00844b5825103f101b6036808104661294a4182df11b6507c055406d861e0c4c119870700360044156824f2136121c252806d283e0394616879502b6553433288b9010501b61878233213618b200dd4830362211c1ef96530e0a1c0c002801b1fa6032401b850b012608bc01c818f00da0e9cb71409385ca3ab44d0409185520f9c348403782da1ea200dd653000a06c43818233290600dc285801b0286)))) (q (q (ReplayFast.packedGroup 6 0x6b474186d912ea25fc3ec88b50dfe07bc81c81e32125002e00d800f046600244d1846b0002510c00b40098036010416e8047025a003c01c814b031e015c10d8e5b075a002400d804705ba063c1d691c10466052c00780012906093c3aa80f70016021c2ba89568003006c000826b004604b41744023803600041358023009e0102011c01b00020bf41794009836209844c296b88003006c00480010af6008c01680390056011c017806f075a006c119814b040203f401c8005008e20cc228948b046e00c402b86930cf23f1408081db22b253541e9829320b900b6015801b0466009c25282ad052100ae119801b00e60034040830905be0a1c051915905fa0dcc83d80bf04bd008e00d8009008e0094015802305be0bf44e2402b803e00cc1194023804a0004004857b03ea008c00d8047046600441568487004e271417e836505ba00b2011c0010012001401a8832800300240008233003601cca0f8717105e142c03f800d01020c2416f805f13460bf40a9804501060bc2000c023134608cc28b801b001200ec007846b013a010425280010e82009ca4182dd074a121c039941f0e2e20bc285807f0af600340fd80e1005600f438f82f700c60ab469480b506ea28c48434063843617d40e084f301ae0424253888b026203fa01ec14103b6281c00d8011055a072c0d68d29002e1b64105897f02aa22d474181ef166e421a01dc0090466008c00d89a300e6507c38b882f0a1601fc04940238012006c0678009006a0014119801b00e6507c2858047001a520c16e8ae92382052c0a6809b049e017402b802301ee076c3788d53010e255c1e988690d2600eca4584d103ca00f439192bc807b1f843ef92c48077571c695886305963c2a01ac01b040208ca005c0470072080409040098036520c01e805300123f4c3a982e5001e4ffc0058121005612a2005c01b046600f4004948b29061d4c03980670a16093c7e982e500a6003c02e800b0436076c18693ff074a114433c8005283e0034603851700220ab44c88e790052134428a8b9b11a244243ed92cb073622c411680ad11e6535410395448017003c02984510cee166c03b81ff0c4a1afc0fd829b04720aaa004c03d00120ba403589a3003600f4029800905d2003c235805d00ce301c9f7800a805349f476e83a1214d002e00d82e9001e0e941198073283e1c5c285800d2b720ddc741923f03ca12ec014831b03d10026004801b060a01a416c83090466009c243807300ce142c01e8053001a520c00882ad07960e1c00585b300da019434b83a3071e024472d854880170f2c1c38447090e00ec0c680f1047a396c17f90f08013006c182806905b20c241198027090e01cc033803d00220ab4a58859b00c6076c1e581ad070e01b434b86d9001225d47398e7d00163b82004c697006a00247d6406da1ee4b141689128806b00d434b8009012243d407190ee80d308cc00d807300ce142c01e800d00d20bf409b4069803608cc01e83050612111c013807300ce0034603806d00d216cc83d83f1000648cc066854880d32abc03280a900d2035a036c01b061208cc039941f00a60c140de80270a1600340368aaf00ca01a40f2860d097501b6119801b00e6142c0068c0704420bf40e44067803608cc01e8073001a301c0338753059a125c4d1844706120c141b994b1027a41ec05283f10212457c8aa84d922b5019e00d803d00a608cc0068c07001e019c03681e1040604947a281a30a723142036c0670466006c01e800f00a601cc00694831cb601b4013844700f60c1416c83cb01c206340e880650b6501ee0088e8f20ba0e848ba406d8036520c0028fd313420b944c8807b005607ea033c01b007a014c119859b00c618ac0ff820b00ce00147e983c50eaa268417285090bd21a9c67895190235019e031806700d7006c0318049841607fc02440678466006c0078073001a301c28b8305286e456408482c514e2129a031c2330036003c00681e11e8a009c076403d807a018c106801a80b3083400240558036080c1198073001a00444268361187203d474481b103ce1f8462b81a90a7e315201fc01b05d20c240288305001a301c4e280c3017e0fd42a48354807b006c10681730466006c0398055007e003c00685010a12016407480e1007a023c374403d83b615ec72d806705b200f2033c597055a281c172908308162e9c2544059807e08cc2848501003601cc02a800f000a507c38b800d00b20144033843d081601ac78e854880d7006c00696a5066a05c2033c01b180e003411980730a16507c38b8005007e0154280805900a20b944c894830c6a4fdc2b0914480b3003c4e292db1b110156119803f000a006c039941f0a16003460382e705d20c1402882871a76015428094bb0d960fbc0af85372d3621a443685b7041e038431a405580360ba40288489170203344e2403f8466006c039850b049d00f6143818d0b6d006e00d8059007e539c47a806703ba1af4a4182d9050a1c241d890a506061c7c11f823b00d615241228287074a015401e83cb031a08c46628fb106a601b45f1815880db016400d803f29ce0774a4182d90e3e4294142870907620c0c11f823b00d61af41438245031a01542a48eaf07d600f40088001000a53145b78ff909321374909406b842e0f2c0bc826280cf016401e801b00ce) (q (ReplayFast.packedGroup 5 0x5e00083d1108627b41e84015800200541a580171a321c5a00ac001002e006400a83d10792210c3598ad88033005c00089290cf21324012801d2936018400d832f266e0e9411982b90a2e008424180191446327403a90fe804308cc28b80010362594c07a80070791006e778867906de132200bc0170006004400081bf0696000438b88431401005e000933680130024008c00100950026119800900e60032007c0292575003600083d0801332f4004400b8286001a004c2330a2e0024000820d000a2cbc0038ac100050026000806105fa00340008203046e030405e93cb00121e7c04f826b06124b6c24b83330131002600482330a2e301c11b80bf024a014c220800101b6016c2ea80710e9e400424b89a3021d002600080050012014c0938f15012d002617e8233037e00140068001040602dc0048639108e0f7c29c84971d5a4e640a1809f171100260028001140244fc8a684eb2291001603080018002002417e4001803600041848005090e002400d80cf05d10006004801b00020ba4023805c800300142438081003601441828009046600041ec8073001a301c4e2803f017e142c1fa833d0c7215245f64005800208cc00d8073001a001429c863900160c2418280511e2a09ac0618769027210f2005c01b04660014000800d0a7218e419e811f004e002400882ad05d20b34023804502fe010a004c0010036002416f8f1500b2006c0048305001e301c028800b138a02fc1fa800d0a92006c00480011e2a0b7c00796bc8017002416c801b00023c54028830505be003c1198073001a520c60380e10016005c01084870796051c0e88be70ce9008600d800900023c5416f8058802f006c00480011e2a0b7c02c800b00120b7c24380168017301c00d800f00120c14a1b823300e6000400687691e2a0b7c096965300f2278c05880048013000400d823300120b94005800507b2008423280178466006c00083d9049e005c0b9402180160084119801b00020f6400482e502e626447568509028a1ba2010c01b0002002c1ec80050012003410180210c7206c403c80f48043006c119800100160f640028009025a003c1d28073001a0154285824f067a5b1c00bc501002d002e004801b025a003c000800d046600441568487134614e4013800b067a0784076830d0226010a005c2330036009c29c89a30012003c000800d180e0044005846b004200a2005c01b0092002600d800f000208cc0068c070012268c29c846b001619d401181570ccd008e11980090a72000400d800d001e268c2358c07001619d404e8027090e510c503804105ba04b4a418011055a284c0738575062a) (ReplayFast.packedGroup 3 0x400480ef034e03ac29c8b9300ea268c28b8b65019a04d417c86bd0215008e007800b001200040ba8f81234a0b3c08a805a8043018431640158016005400dc0090c910056007800b002a0b54000807500120064364804c8033002400080d30f5a0c9200acfd30022002c004800101a205d485a83410275003e0058011001210c2005c0151346003c00c8011003608cc004800100c20084421800b02860ebc9da400b8a2e002a010d3770029006e00a85010465003e00a89a3002200047e9801b00ea08cc280800f002a268c00080190d920d1a00dc01513463f4c2c88019802a1c1ca46800c802b044c00a8009061d))) (q (ReplayFast.packedGroup 2 0x1922002c00b001200040109483002e211c0d887050e0600dc1198517000600041e68007002e06c41ef8847002a00140018001079a26840048001166a0af40cc801d003e0e9a00bc233180e000c3aa8016802b000c00081c2801f002400586488007000c005801b04660054008800b0046003c16a80190e9e) (q (ReplayFast.packedGroup 1 0x301cb29800f266e0c3c18980071086004ca7381970f5216fc09386d30336002c004841707ce04cc31a8616800f00340014005801600240008005266e) (ReplayFast.packedGroup 0 0x11000a000c00480012906)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38253 : (runProg 6 (evenMask 217) (s38253,get4 s38253 0) p38253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h86 h88 h90 h96 h102 h108 h116 h118 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s38253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3228 u118 118),Z7144,(R u1 Z3 1)⟩,⟨Z707,(R Z4104 u76 76),(R (R Z7678 u44 44) u108 108),Z707⟩,⟨Z1507,Z5071,Z1507,Z1507⟩,⟨(R u38 Z2356 38),Z6543,(R u38 Z2356 38),(R u38 Z2356 38)⟩⟩,⟨⟨Z146,Z3412,Z7247,Z146⟩,⟨Z888,Z4564,(R (R (R Z7789 u44 44) u108 108) u118 118),Z888⟩,⟨Z1814,Z5254,Z1814,Z1814⟩,⟨(R u113 Z2530 113),(R Z6791 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3619,(R Z7402 u88 88),(R u79 Z335 79)⟩,⟨Z1075,Z4782,Z1075,Z1075⟩,⟨Z2004,Z5499,Z2004,Z2004⟩,⟨(R u63 Z2826 63),(R (R Z6896 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3810,(R Z7542 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1311,(R Z4920 u76 76),Z1311,Z1311⟩,⟨Z2143,Z5788,Z2143,Z2143⟩,⟨(R u127 Z3045 127),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3253 127),(R (R Z7166 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z723,Z4216,Z7701,Z723⟩,⟨(R u32 Z1623 32),(R Z5111 u90 90),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2378,(R (R Z6675 u44 44) u108 108),Z2378,Z2378⟩⟩,⟨⟨Z183,Z3460,Z7271,Z183⟩,⟨Z960,Z4672,(R (R Z7823 u44 44) u108 108),Z960⟩,⟨Z1848,Z5297,Z1848,Z1848⟩,⟨(R u49 Z2548 49),Z6820,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z376,Z3668,(R Z7450 u116 116),Z376⟩,⟨(R Z1154 u31 31),(R Z4820 u90 90),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2037,(R Z5546 u90 90),Z2037,Z2037⟩,⟨Z2912,Z6922,Z2912,Z2912⟩⟩,⟨⟨Z567,Z3866,(R (R Z7562 u88 88) u118 118),Z567⟩,⟨Z1392,(R Z4959 u76 76),Z1392,Z1392⟩,⟨Z2170,Z5959,Z2170,Z2170⟩,⟨(R Z3096 u44 44),Z7047,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3293 127),(R Z7188 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z749 79),Z4356,(R (R Z7730 u116 116) u118 118),(R u79 Z749 79)⟩,⟨Z1712,Z5171,Z1712,Z1712⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6731,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3510,(R Z7311 u88 88),(R u65 Z226 65)⟩,⟨Z980,(R Z4739 u76 76),(R (R (R (R Z7846 u44 44) u108 108) u116 116) u118 118),Z980⟩,⟨Z1911,(R Z5425 u90 90),Z1911,Z1911⟩,⟨(R u49 Z2610 49),(R Z6846 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z406,Z3706,(R Z7503 u88 88),Z406⟩,⟨Z1259,Z4863,Z1259,Z1259⟩,⟨(R Z2078 u102 102),(R Z5583 u90 90),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2965,(R Z6958 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z633 15),(R Z3974 u76 76),Z7611,(R u15 Z633 15)⟩,⟨(R u32 Z1412 32),(R Z4989 u76 76),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2229,(R (R Z6151 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u127 Z3151 127),(R Z7087 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3341,(R (R Z7212 u88 88) u116 116),(R u1 Z91 1)⟩,⟨(R u79 Z788 79),(R Z4408 u90 90),(R (R (R Z7760 u44 44) u108 108) u116 116),(R u79 Z788 79)⟩,⟨Z1774,Z5216,Z1774,Z1774⟩,⟨Z2504,Z6754,Z2504,Z2504⟩⟩,⟨⟨(R u86 Z281 86),Z3572,(R Z7359 u116 116),(R u86 Z281 86)⟩,⟨(R Z1017 u88 88),Z4761,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z1936 38),Z5468,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2700,(R (R (R Z6876 u44 44) u108 108) u118 118),Z2700,Z2700⟩⟩,⟨⟨Z459,Z3760,(R Z7521 u88 88),Z459⟩,⟨Z1295,Z4892,Z1295,Z1295⟩,⟨Z2110,Z5707,Z2110,Z2110⟩,⟨Z3005,(R (R Z6996 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z682,Z4026,(R Z7649 u116 116),Z682⟩,⟨Z1478,(R Z5043 u76 76),Z1478,Z1478⟩,⟨Z2328,(R Z6379 u88 88),Z2328,Z2328⟩,⟨Z3197,(R Z7115 u116 116),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3234 63),(R Z7150 u118 118),(R u1 Z7 1)⟩,⟨Z711,Z4122,(R Z7682 u116 116),Z711⟩,⟨(R u32 Z1516 32),Z5090,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2360,(R Z6563 u118 118),Z2360,Z2360⟩⟩,⟨⟨Z154,Z3432,Z7253,Z154⟩,⟨(R Z914 u90 90),Z4574,(R (R Z7794 u116 116) u118 118),(R Z914 u90 90)⟩,⟨Z1819,Z5272,Z1819,Z1819⟩,⟨(R u113 Z2534 113),(R Z6795 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3637,(R Z7407 u88 88),(R u79 Z344 79)⟩,⟨(R u86 Z1119 86),Z4805,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2010,Z5505,Z2010,Z2010⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6900,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z512,Z3830,(R (R (R Z7547 u44 44) u88 88) u108 108),Z512⟩,⟨Z1350,(R Z4927 u76 76),Z1350,Z1350⟩,⟨Z2153,Z5834,Z2153,Z2153⟩,⟨(R u127 Z3056 127),(R Z7032 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3260 127),(R (R Z7170 u116 116) u118 118),(R u65 Z30 65)⟩,⟨(R u15 Z730 15),Z4246,Z7711,(R u15 Z730 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5128,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2386,Z6713,Z2386,Z2386⟩⟩,⟨⟨Z190,Z3465,(R (R (R Z7284 u44 44) u108 108) u116 116),Z190⟩,⟨Z967,Z4704,(R Z7828 u118 118),Z967⟩,⟨(R Z1867 u116 116),Z5302,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2575 113),(R Z6826 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z380,Z3675,(R (R Z7482 u44 44) u108 108),Z380⟩,⟨(R Z1176 u88 88),(R Z4825 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2045 38),(R Z5562 u90 90),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2926 49),Z6936,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z586,Z3875,(R (R Z7566 u88 88) u118 118),Z586⟩,⟨Z1397,(R Z4964 u76 76),Z1397,Z1397⟩,⟨Z2180,Z5995,Z2180,Z2180⟩,⟨(R (R Z3118 u108 108) u116 116),Z7052,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R (R Z7197 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z758,Z4368,(R (R Z7743 u44 44) u108 108),Z758⟩,⟨Z1754,Z5179,Z1754,Z1754⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6735,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3524,(R Z7319 u88 88),(R u65 Z237 65)⟩,⟨Z984,(R Z4745 u76 76),(R Z7850 u116 116),Z984⟩,⟨(R Z1920 u102 102),(R Z5430 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2635 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3719,(R Z7508 u88 88),(R u1 Z420 1)⟩,⟨Z1277,Z4876,Z1277,Z1277⟩,⟨Z2087,Z5615,Z2087,Z2087⟩,⟨Z2978,(R (R Z6977 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z646 79),Z3990,Z7633,(R u79 Z646 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5001 u76 76),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2238 u108 108),Z6203,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3355,Z7218,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4416 u90 90),(R Z7764 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1786,(R Z5222 u90 90),Z1786,Z1786⟩,⟨(R u49 Z2511 49),(R Z6761 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3589,(R Z7375 u118 118),(R u86 Z290 86)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4766,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u38 Z1940 38),Z5481,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2738 113),Z6880,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z465,Z3764,(R (R (R Z7526 u44 44) u88 88) u108 108),Z465⟩,⟨Z1299,Z4897,Z1299,Z1299⟩,⟨Z2116,Z5768,Z2116,Z2116⟩,⟨(R Z3014 u90 90),Z7000,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z691,Z4036,(R Z7657 u116 116),Z691⟩,⟨Z1482,(R Z5050 u76 76),Z1482,Z1482⟩,⟨Z2341,(R (R Z6390 u88 88) u116 116),Z2341,Z2341⟩,⟨Z3202,(R Z7126 u118 118),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3241 63),Z7157,(R u1 Z18 1)⟩,⟨Z715,Z4132,(R Z7687 u118 118),Z715⟩,⟨(R u86 Z1535 86),Z5096,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2364,Z6607,Z2364,Z2364⟩⟩,⟨⟨Z161,Z3439,Z7257,Z161⟩,⟨Z939,Z4588,(R (R Z7808 u44 44) u108 108),Z939⟩,⟨Z1825,Z5285,Z1825,Z1825⟩,⟨(R u113 Z2540 113),(R Z6802 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z359,Z3644,Z7424,Z359⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z4809,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2027,(R Z5522 u90 90),Z2027,Z2027⟩,⟨(R u127 Z2850 127),Z6904,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3848,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u15 Z519 15)⟩,⟨Z1369,(R Z4932 u76 76),Z1369,Z1369⟩,⟨(R Z2157 u44 44),Z5853,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3063 127),(R Z7039 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3265 63),(R Z7174 u88 88),Z35⟩,⟨(R u15 Z737 15),Z4322,Z7722,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5150,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2395 u102 102),Z6721,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨Z194,Z3493,(R Z7288 u118 118),Z194⟩,⟨Z972,Z4718,(R (R (R Z7835 u44 44) u108 108) u118 118),Z972⟩,⟨Z1871,Z5308,Z1871,Z1871⟩,⟨Z2594,Z6835,Z2594,Z2594⟩⟩,⟨⟨Z392,Z3683,(R Z7490 u88 88),Z392⟩,⟨(R u32 Z1187 32),Z4836,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2063,(R Z5570 u90 90),Z2063,Z2063⟩,⟨(R u113 Z2946 113),(R Z6946 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z590 u44 44),Z3881,Z7577,(R Z590 u44 44)⟩,⟨(R u32 Z1401 32),(R (R Z4969 u76 76) u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2184 u108 108),(R Z6023 u118 118),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7068 u88 88),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3321,(R Z7203 u88 88),(R u65 Z67 65)⟩,⟨(R u15 Z762 15),(R Z4392 u90 90),(R (R Z7749 u44 44) u108 108),(R u15 Z762 15)⟩,⟨(R Z1761 u102 102),Z5186,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2477 u44 44),(R (R Z6743 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨Z247,Z3542,(R (R Z7338 u44 44) u108 108),Z247⟩,⟨Z988,(R Z4750 u76 76),Z988,Z988⟩,⟨(R u38 Z1928 38),Z5442,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2656,(R (R Z6864 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z440 65),Z3735,(R Z7512 u88 88),(R u65 Z440 65)⟩,⟨(R Z1285 u90 90),Z4882,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2095,Z5649,Z2095,Z2095⟩,⟨Z2989,Z6981,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z657 79),(R Z3996 u90 90),(R Z7640 u116 116),(R u79 Z657 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5017 u76 76),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2300,(R Z6222 u116 116),Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z7096,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3375,Z7227,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4444,(R Z7768 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1791,(R Z5231 u90 90),Z1791,Z1791⟩,⟨(R u49 Z2518 49),Z6769,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3601,(R (R Z7388 u44 44) u108 108),(R u15 Z305 15)⟩,⟨(R Z1045 u22 22),Z4771,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u38 Z1944 38),Z5487,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2745 113),Z6886,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z475,Z3773,(R Z7530 u88 88),Z475⟩,⟨Z1303,(R Z4904 u76 76),Z1303,Z1303⟩,⟨Z2130,Z5773,Z2130,Z2130⟩,⟨Z3018,Z7012,Z3018,Z3018⟩⟩,⟨⟨Z695,Z4048,Z7663,Z695⟩,⟨Z1495,Z5058,Z1495,Z1495⟩,⟨Z2345,(R (R Z6431 u44 44) u108 108),Z2345,Z2345⟩,⟨Z3213,(R (R Z7132 u44 44) u108 108),Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3249 127),Z7162,(R u65 Z22 65)⟩,⟨Z719,Z4176,Z7693,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5103 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u38 Z2368 38),(R (R Z6655 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩⟩,⟨⟨Z167,Z3454,(R (R Z7267 u44 44) u108 108),Z167⟩,⟨Z949,Z4652,(R Z7813 u118 118),Z949⟩,⟨Z1834,Z5291,Z1834,Z1834⟩,⟨(R u49 Z2544 49),(R Z6816 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z369,Z3656,(R (R Z7439 u44 44) u108 108),Z369⟩,⟨Z1132,(R Z4814 u90 90),Z1132,Z1132⟩,⟨(R u38 Z2031 38),(R Z5531 u90 90),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u120 (R (R (R Z2908 u88 88) u116 116) u118 118) 120),Z6909,(R u120 (R (R (R Z2908 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2908 u88 88) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u79 Z555 79),Z3860,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u79 Z555 79)⟩,⟨Z1381,(R (R Z4952 u76 76) u90 90),Z1381,Z1381⟩,⟨(R Z2162 u44 44),Z5864,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3086,Z7043,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 (R u32 Z3271 32) 63),(R (R Z7183 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z743 79),Z4342,(R (R Z7726 u44 44) u108 108),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5155,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2400 u102 102),(R (R Z6726 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3500,(R Z7293 u88 88),(R u1 Z212 1)⟩,⟨Z976,(R Z4734 u76 76),(R Z7841 u116 116),Z976⟩,⟨(R u38 Z1879 38),(R Z5419 u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2598 49),Z6841,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3697,(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z402 u88 88)⟩,⟨(R (R Z1205 u22 22) u56 56),Z4848,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R u120 Z2073 120),(R Z5577 u90 90),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2955 113),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z620 15),Z3886,(R Z7595 u118 118),(R u15 Z620 15)⟩,⟨(R u32 Z1407 32),(R (R Z4975 u76 76) u90 90),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2189,Z6123,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z7083 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,(R Z7207 u88 88),(R u65 Z71 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4400 u90 90),Z7755,(R u32 (R u15 Z766 15) 32)⟩,⟨Z1770,(R Z5208 u90 90),Z1770,Z1770⟩,⟨Z2495,Z6747,Z2495,Z2495⟩⟩,⟨⟨(R u38 Z262 38),Z3553,Z7349,(R u38 Z262 38)⟩,⟨Z998,Z4755,Z998,Z998⟩,⟨(R u38 Z1932 38),Z5453,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2670 u56 56),(R Z6871 u116 116),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3747,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u65 Z449 65)⟩,⟨Z1291,Z4887,Z1291,Z1291⟩,⟨Z2105,Z5692,Z2105,Z2105⟩,⟨Z2994,(R Z6989 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z669,Z4012,Z7644,Z669⟩,⟨(R Z1468 u31 31),(R Z5032 u76 76),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2317,(R Z6354 u88 88),Z2317,Z2317⟩,⟨Z3188,Z7107,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3394,(R Z7235 u116 116),(R u65 Z129 65)⟩,⟨Z864,Z4488,(R (R Z7777 u44 44) u108 108),Z864⟩,⟨Z1808,Z5243,Z1808,Z1808⟩,⟨(R u113 Z2526 113),Z6778,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3615,(R Z7393 u118 118),(R u15 Z320 15)⟩,⟨(R u86 Z1052 86),Z4777,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1977,Z5492,Z1977,Z1977⟩,⟨(R (R Z2775 u22 22) u56 56),Z6890,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨Z492,Z3795,(R (R Z7536 u88 88) u116 116),Z492⟩,⟨Z1307,(R Z4911 u76 76),Z1307,Z1307⟩,⟨Z2135,Z5779,Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z7020 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z703,(R (R Z4066 u76 76) u90 90),Z7669,Z703⟩,⟨Z1500,Z5066,Z1500,Z1500⟩,⟨Z2351,(R (R Z6476 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3222,Z7136,Z3222,Z3222⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3229 u118 118),Z7146,(R u1 Z4 1)⟩,⟨Z708,(R Z4106 u76 76),(R (R (R Z7679 u44 44) u108 108) u116 116),Z708⟩,⟨Z1510,Z5072,Z1510,Z1510⟩,⟨(R u38 Z2357 38),(R (R Z6551 u44 44) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩⟩,⟨⟨Z150,Z3417,Z7249,Z150⟩,⟨(R Z889 u22 22),Z4568,(R (R Z7790 u44 44) u108 108),(R Z889 u22 22)⟩,⟨Z1815,Z5257,Z1815,Z1815⟩,⟨(R u113 Z2531 113),Z6792,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3620,(R Z7403 u88 88),(R u79 Z340 79)⟩,⟨(R u86 Z1107 86),Z4783,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2006,Z5501,Z2006,Z2006⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6897,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3811,(R (R Z7543 u88 88) u116 116),(R (R Z509 u76 76) u90 90)⟩,⟨Z1312,(R Z4922 u76 76),Z1312,Z1312⟩,⟨Z2144,Z5823,Z2144,Z2144⟩,⟨(R u127 Z3049 127),(R (R (R Z7029 u44 44) u108 108) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3254 127),(R Z7167 u116 116),(R u65 Z27 65)⟩,⟨(R u15 Z726 15),Z4222,(R (R Z7707 u44 44) u108 108),(R u15 Z726 15)⟩,⟨(R u32 Z1624 32),(R Z5113 u90 90),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨Z2380,(R (R (R Z6679 u44 44) u108 108) u116 116),Z2380,Z2380⟩⟩,⟨⟨Z186,Z3462,Z7277,Z186⟩,⟨Z964,Z4678,(R (R (R Z7824 u44 44) u108 108) u116 116),Z964⟩,⟨Z1851,Z5298,Z1851,Z1851⟩,⟨(R u49 Z2549 49),Z6822,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z377,Z3670,(R (R Z7479 u44 44) u108 108),Z377⟩,⟨(R Z1155 u31 31),(R Z4821 u90 90),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2039,(R Z5547 u90 90),Z2039,Z2039⟩,⟨(R u49 Z2914 49),(R (R Z6927 u44 44) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z568,Z3868,(R Z7563 u88 88),Z568⟩,⟨Z1393,(R Z4960 u76 76),Z1393,Z1393⟩,⟨Z2171,Z5963,Z2171,Z2171⟩,⟨(R Z3097 u44 44),(R (R Z7048 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R u120 Z3295 120) 127),Z7190,(R u1 Z44 1)⟩,⟨(R u79 Z750 79),Z4362,(R (R Z7736 u44 44) u108 108),(R u79 Z750 79)⟩,⟨(R u38 Z1723 38),Z5174,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6732,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3517,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u65 Z227 65)⟩,⟨Z981,(R Z4741 u76 76),(R (R (R Z7847 u44 44) u108 108) u116 116),Z981⟩,⟨Z1917,(R Z5426 u90 90),Z1917,Z1917⟩,⟨(R u113 Z2632 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3710,(R Z7504 u88 88),(R u1 Z411 1)⟩,⟨Z1260,Z4864,Z1260,Z1260⟩,⟨Z2083,(R Z5586 u90 90),Z2083,Z2083⟩,⟨Z2966,(R (R Z6966 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z634 15),(R Z3976 u76 76),(R (R Z7618 u44 44) u108 108),(R u15 Z634 15)⟩,⟨(R u32 Z1413 32),(R Z4992 u76 76),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2230,(R Z6178 u88 88),Z2230,Z2230⟩,⟨(R u127 Z3152 127),(R Z7088 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,(R (R Z7213 u88 88) u118 118),(R u1 Z92 1)⟩,⟨(R u79 Z793 79),(R Z4413 u90 90),(R (R (R Z7761 u44 44) u108 108) u118 118),(R u79 Z793 79)⟩,⟨Z1775,Z5218,Z1775,Z1775⟩,⟨(R Z2505 u108 108),Z6756,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z284,Z3575,(R Z7360 u118 118),Z284⟩,⟨(R (R Z1018 u88 88) u116 116),Z4762,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z1937 38),Z5469,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2706 49),(R (R Z6877 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z460,Z3761,(R Z7522 u88 88),Z460⟩,⟨Z1296,Z4893,Z1296,Z1296⟩,⟨Z2112,Z5761,Z2112,Z2112⟩,⟨Z3008,Z6997,Z3008,Z3008⟩⟩,⟨⟨Z688,Z4028,(R Z7650 u118 118),Z688⟩,⟨Z1479,(R Z5045 u76 76),Z1479,Z1479⟩,⟨Z2329,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2329,Z2329⟩,⟨Z3199,(R Z7116 u118 118),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3235 63),Z7151,(R u1 Z8 1)⟩,⟨Z712,Z4129,(R Z7683 u118 118),Z712⟩,⟨Z1519,Z5092,Z1519,Z1519⟩,⟨Z2361,Z6579,Z2361,Z2361⟩⟩,⟨⟨Z158,Z3433,(R Z7254 u116 116),Z158⟩,⟨Z917,Z4575,(R (R Z7798 u44 44) u108 108),Z917⟩,⟨Z1821,Z5273,Z1821,Z1821⟩,⟨(R u113 Z2536 113),(R Z6796 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3639,(R (R Z7408 u88 88) u116 116),(R u79 Z346 79)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4806,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2013,Z5508,Z2013,Z2013⟩,⟨(R u127 Z2846 127),Z6901,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3842,(R Z7548 u88 88),(R u15 Z513 15)⟩,⟨(R Z1362 u31 31),(R Z4929 u76 76),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2154,Z5843,Z2154,Z2154⟩,⟨(R u127 Z3057 127),(R (R Z7034 u116 116) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3261 127),(R Z7171 u116 116),(R u65 Z31 65)⟩,⟨(R u15 Z731 15),Z4250,(R (R Z7713 u44 44) u108 108),(R u15 Z731 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5134,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2387,Z6714,Z2387,Z2387⟩⟩,⟨⟨(R Z191 u76 76),Z3488,(R (R (R Z7285 u44 44) u108 108) u118 118),(R Z191 u76 76)⟩,⟨Z969,Z4708,(R (R Z7830 u116 116) u118 118),Z969⟩,⟨(R (R Z1868 u108 108) u116 116),Z5303,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2576 113),(R Z6827 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z383,Z3677,(R Z7483 u116 116),Z383⟩,⟨(R Z1177 u88 88),Z4828,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2048,(R Z5564 u90 90),Z2048,Z2048⟩,⟨(R u49 Z2932 49),(R (R Z6941 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z587 u44 44),Z3878,Z7567,(R Z587 u44 44)⟩,⟨Z1398,(R Z4965 u76 76),Z1398,Z1398⟩,⟨Z2181,Z6007,Z2181,Z2181⟩,⟨(R Z3119 u116 116),(R Z7054 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,Z7198,(R u65 Z64 65)⟩,⟨(R u15 Z759 15),(R Z4370 u90 90),Z7744,(R u15 Z759 15)⟩,⟨Z1758,Z5181,Z1758,Z1758⟩,⟨Z2454,Z6736,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z238 65),Z3525,Z7320,(R u65 Z238 65)⟩,⟨Z985,(R Z4746 u76 76),(R (R Z7852 u116 116) u118 118),Z985⟩,⟨(R Z1922 u102 102),Z5433,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2636 113),(R Z6860 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3721,(R (R Z7509 u88 88) u116 116),(R u1 Z426 1)⟩,⟨Z1280,Z4877,Z1280,Z1280⟩,⟨Z2089,Z5639,Z2089,Z2089⟩,⟨Z2981,Z6978,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z647 79),Z3991,Z7634,(R u79 Z647 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5013 u76 76),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2240 u108 108),Z6211,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,Z7219,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4418 u90 90),Z7765,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1787,(R Z5225 u90 90),Z1787,Z1787⟩,⟨(R u49 Z2514 49),(R Z6762 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3591,Z7376,(R Z295 u102 102)⟩,⟨Z1023,Z4767,Z1023,Z1023⟩,⟨(R u38 Z1941 38),Z5483,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2739 113),(R (R Z6881 u116 116) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z471,Z3765,(R Z7527 u88 88),Z471⟩,⟨Z1300,Z4899,Z1300,Z1300⟩,⟨Z2121,Z5769,Z2121,Z2121⟩,⟨(R Z3015 u90 90),(R (R Z7004 u44 44) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z692,Z4042,Z7659,Z692⟩,⟨Z1490,(R Z5052 u76 76),Z1490,Z1490⟩,⟨Z2342,(R (R Z6392 u88 88) u116 116),Z2342,Z2342⟩,⟨Z3203,Z7127,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3242 63),(R (R Z7158 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z716,(R Z4134 u90 90),Z7689,Z716⟩,⟨Z1536,Z5098,Z1536,Z1536⟩,⟨(R u38 Z2365 38),(R (R Z6611 u44 44) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩⟩,⟨⟨Z164,Z3445,(R (R Z7260 u44 44) u108 108),Z164⟩,⟨Z940,Z4624,(R (R (R Z7809 u44 44) u108 108) u116 116),Z940⟩,⟨Z1828,Z5287,Z1828,Z1828⟩,⟨Z2541,(R (R Z6803 u88 88) u116 116),Z2541,Z2541⟩⟩,⟨⟨Z360,Z3647,(R (R Z7429 u44 44) u108 108),Z360⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z4811,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2028,(R Z5525 u90 90),Z2028,Z2028⟩,⟨(R u127 Z2852 127),Z6905,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3854,(R (R Z7555 u88 88) u118 118),(R u15 Z531 15)⟩,⟨Z1370,(R Z4933 u76 76),Z1370,Z1370⟩,⟨(R Z2158 u44 44),Z5858,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3068,Z7040,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3267 63),Z7176,(R u1 Z36 1)⟩,⟨(R u15 Z739 15),Z4332,(R (R Z7723 u44 44) u108 108),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5151,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2396 u102 102),Z6722,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3495,Z7289,(R u1 Z200 1)⟩,⟨Z973,Z4720,(R (R Z7836 u44 44) u108 108),Z973⟩,⟨(R u38 Z1873 38),Z5309,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2595 49),(R Z6837 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z394,Z3684,(R Z7491 u88 88),Z394⟩,⟨Z1188,Z4837,Z1188,Z1188⟩,⟨(R u120 Z2064 120),(R Z5571 u90 90),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u113 Z2947 113),(R Z6947 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z591 u44 44),Z3882,(R (R Z7583 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1404,(R (R Z4971 u76 76) u90 90),Z1404,Z1404⟩,⟨(R Z2185 u108 108),(R (R Z6083 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3124,(R (R Z7077 u44 44) u108 108),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3322,(R Z7204 u88 88),(R u65 Z68 65)⟩,⟨(R u15 Z763 15),(R Z4393 u90 90),Z7750,(R u15 Z763 15)⟩,⟨Z1762,Z5188,Z1762,Z1762⟩,⟨Z2478,Z6744,Z2478,Z2478⟩⟩,⟨⟨(R u38 Z251 38),Z3543,(R Z7340 u116 116),(R u38 Z251 38)⟩,⟨Z989,Z4751,Z989,Z989⟩,⟨(R u38 Z1929 38),Z5447,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2661,(R Z6867 u118 118),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z441 65),Z3738,(R Z7513 u88 88),(R u65 Z441 65)⟩,⟨(R Z1286 u90 90),Z4883,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2096,Z5668,Z2096,Z2096⟩,⟨Z2990,Z6982,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z658 79),Z3998,(R Z7641 u118 118),(R u79 Z658 79)⟩,⟨Z1447,(R Z5019 u76 76),Z1447,Z1447⟩,⟨Z2303,Z6255,Z2303,Z2303⟩,⟨Z3177,Z7097,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3378,Z7230,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4454,(R (R Z7771 u44 44) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1796,(R Z5233 u90 90),Z1796,Z1796⟩,⟨(R u49 Z2522 49),(R (R Z6774 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3602,(R (R (R Z7389 u44 44) u108 108) u116 116),(R u15 Z308 15)⟩,⟨(R Z1046 u22 22),Z4772,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z1945 38),Z5488,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2750 u118 118),(R Z6887 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z478,Z3774,(R Z7533 u88 88),Z478⟩,⟨Z1304,(R Z4906 u76 76),Z1304,Z1304⟩,⟨Z2131,Z5774,Z2131,Z2131⟩,⟨(R u63 Z3019 63),(R Z7014 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z696,(R Z4054 u76 76),(R Z7665 u118 118),Z696⟩,⟨Z1496,(R Z5059 u90 90),Z1496,Z1496⟩,⟨Z2347,Z6455,Z2347,Z2347⟩,⟨Z3215,Z7133,Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3250 127),(R (R Z7163 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z720,Z4194,(R Z7695 u118 118),Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5105 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2371,Z6659,Z2371,Z2371⟩⟩,⟨⟨Z173,Z3455,Z7268,Z173⟩,⟨Z950,Z4656,(R (R Z7815 u116 116) u118 118),Z950⟩,⟨Z1837,Z5293,Z1837,Z1837⟩,⟨(R u49 Z2545 49),Z6817,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z372,Z3660,Z7440,Z372⟩,⟨Z1142,(R Z4816 u90 90),Z1142,Z1142⟩,⟨(R u38 Z2032 38),(R Z5543 u90 90),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u120 (R (R Z2909 u88 88) u118 118) 120),(R (R Z6912 u44 44) u108 108),(R u120 (R (R Z2909 u88 88) u118 118) 120),(R u120 (R (R Z2909 u88 88) u118 118) 120)⟩⟩,⟨⟨(R u79 Z556 79),Z3861,(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),(R u79 Z556 79)⟩,⟨Z1388,(R Z4954 u76 76),Z1388,Z1388⟩,⟨Z2167,Z5865,Z2167,Z2167⟩,⟨Z3093,Z7044,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 (R u32 Z3274 32) 63),Z7184,(R u1 Z40 1)⟩,⟨(R u79 Z744 79),Z4348,(R Z7727 u116 116),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6727,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3501,(R Z7307 u88 88),(R u1 Z213 1)⟩,⟨Z977,(R Z4736 u76 76),(R (R (R Z7843 u44 44) u108 108) u116 116),Z977⟩,⟨(R u38 Z1880 38),(R Z5421 u90 90),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2606 49),(R (R Z6843 u44 44) u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3699,(R Z7500 u88 88),(R Z403 u88 88)⟩,⟨Z1235,Z4860,Z1235,Z1235⟩,⟨Z2074,(R Z5579 u90 90),Z2074,Z2074⟩,⟨(R u113 Z2956 113),(R Z6955 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z621 15),(R Z3919 u90 90),Z7596,(R u15 Z621 15)⟩,⟨Z1408,(R (R Z4977 u76 76) u90 90),Z1408,Z1408⟩,⟨(R Z2210 u44 44),Z6135,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3128 63),(R Z7084 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨Z87,Z3327,(R Z7208 u88 88),Z87⟩,⟨(R u15 Z767 15),(R Z4402 u90 90),(R Z7756 u116 116),(R u15 Z767 15)⟩,⟨Z1771,Z5212,Z1771,Z1771⟩,⟨(R Z2501 u108 108),Z6748,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u38 Z265 38),Z3560,(R Z7351 u118 118),(R u38 Z265 38)⟩,⟨Z999,Z4756,Z999,Z999⟩,⟨(R u38 Z1933 38),Z5465,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2671,(R Z6872 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z450 65),Z3756,(R Z7518 u88 88),(R u65 Z450 65)⟩,⟨Z1292,Z4888,Z1292,Z1292⟩,⟨Z2107,Z5694,Z2107,Z2107⟩,⟨Z2997,(R Z6990 u118 118),Z2997,Z2997⟩⟩,⟨⟨Z671,Z4018,Z7645,Z671⟩,⟨(R Z1469 u31 31),(R Z5034 u76 76),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2318,(R Z6362 u88 88),Z2318,Z2318⟩,⟨Z3194,Z7108,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3395,(R Z7236 u118 118),(R u65 Z130 65)⟩,⟨(R Z885 u22 22),Z4560,(R (R Z7782 u44 44) u108 108),(R Z885 u22 22)⟩,⟨Z1809,Z5245,Z1809,Z1809⟩,⟨(R u113 Z2527 113),(R Z6779 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3616,(R (R Z7395 u116 116) u118 118),(R u79 Z328 79)⟩,⟨(R u86 Z1053 86),Z4778,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1999,Z5493,Z1999,Z1999⟩,⟨Z2806,Z6891,Z2806,Z2806⟩⟩,⟨⟨Z503,Z3797,(R Z7538 u88 88),Z503⟩,⟨Z1308,(R Z4916 u76 76),Z1308,Z1308⟩,⟨Z2136,Z5782,Z2136,Z2136⟩,⟨(R u63 Z3035 63),(R (R Z7022 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z704,(R (R Z4068 u76 76) u90 90),(R Z7671 u118 118),Z704⟩,⟨(R u32 Z1501 32),Z5067,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2352,(R (R Z6515 u44 44) u108 108),Z2352,Z2352⟩,⟨(R Z3224 u118 118),Z7137,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3232 63),(R (R Z7147 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z709,(R Z4108 u76 76),(R (R (R Z7680 u44 44) u108 108) u118 118),Z709⟩,⟨(R u32 Z1512 32),(R Z5088 u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2358,Z6555,Z2358,Z2358⟩⟩,⟨⟨Z152,Z3418,Z7251,Z152⟩,⟨(R u86 Z902 86),Z4572,(R Z7792 u118 118),(R u86 Z902 86)⟩,⟨Z1817,Z5269,Z1817,Z1817⟩,⟨(R u113 Z2532 113),(R Z6793 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3632,(R Z7404 u88 88),(R u79 Z341 79)⟩,⟨(R u86 Z1108 86),(R Z4799 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2007,Z5502,Z2007,Z2007⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6898 u116 116),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R Z510 u90 90),Z3813,(R (R Z7544 u88 88) u118 118),(R Z510 u90 90)⟩,⟨Z1314,(R (R Z4923 u76 76) u90 90),Z1314,Z1314⟩,⟨Z2145,Z5824,Z2145,Z2145⟩,⟨(R u127 Z3050 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3257 127),(R Z7168 u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z727 15),Z4228,Z7708,(R u15 Z727 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5114 u90 90),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2381,(R (R (R Z6683 u44 44) u108 108) u118 118),Z2381,Z2381⟩⟩,⟨⟨(R Z188 u76 76),Z3463,Z7279,(R Z188 u76 76)⟩,⟨Z965,Z4680,(R (R (R Z7825 u44 44) u108 108) u118 118),Z965⟩,⟨Z1857,Z5299,Z1857,Z1857⟩,⟨(R u49 Z2550 49),(R (R Z6824 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z378,Z3671,(R (R (R Z7480 u44 44) u108 108) u116 116),Z378⟩,⟨Z1167,(R Z4822 u90 90),Z1167,Z1167⟩,⟨(R u38 Z2041 38),(R Z5549 u90 90),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2920 49),(R Z6929 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z576,Z3873,(R (R (R Z7564 u88 88) u116 116) u118 118),Z576⟩,⟨Z1394,(R Z4961 u76 76),Z1394,Z1394⟩,⟨Z2172,(R Z5975 u88 88),Z2172,Z2172⟩,⟨Z3101,Z7049,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3296 127),Z7193,(R u1 Z45 1)⟩,⟨(R u79 Z751 79),Z4364,Z7737,(R u79 Z751 79)⟩,⟨Z1736,Z5176,Z1736,Z1736⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6733,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3519,(R (R Z7317 u88 88) u116 116),(R u65 Z232 65)⟩,⟨Z982,(R Z4743 u76 76),(R (R (R Z7848 u44 44) u108 108) u118 118),Z982⟩,⟨(R Z1918 u102 102),(R Z5427 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2633 113),Z6852,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3715,(R Z7505 u88 88),(R u1 Z414 1)⟩,⟨Z1273,Z4866,Z1273,Z1273⟩,⟨Z2084,Z5611,Z2084,Z2084⟩,⟨Z2976,Z6972,Z2976,Z2976⟩⟩,⟨⟨Z643,Z3980,(R (R (R Z7624 u44 44) u108 108) u116 116),Z643⟩,⟨Z1414,(R Z4998 u76 76),Z1414,Z1414⟩,⟨(R Z2236 u108 108),(R Z6180 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3153 127),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3352,(R Z7214 u88 88),(R u1 Z100 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4414 u90 90),(R (R Z7762 u44 44) u108 108),(R (R Z810 u76 76) u96 96)⟩,⟨Z1783,Z5220,Z1783,Z1783⟩,⟨(R u49 Z2509 49),(R (R Z6759 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3578,(R (R Z7365 u44 44) u108 108),(R u86 Z285 86)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4763,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u38 Z1938 38),Z5471,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2707 49),(R Z6878 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z462,Z3762,(R Z7523 u88 88),Z462⟩,⟨Z1297,Z4894,Z1297,Z1297⟩,⟨Z2113,Z5764,Z2113,Z2113⟩,⟨Z3012,(R Z6998 u116 116),Z3012,Z3012⟩⟩,⟨⟨Z689,Z4032,Z7651,Z689⟩,⟨Z1480,(R Z5047 u76 76),Z1480,Z1480⟩,⟨Z2330,(R Z6386 u88 88),Z2330,Z2330⟩,⟨Z3200,Z7117,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3237 63),(R (R Z7153 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z713,Z4130,(R (R Z7685 u116 116) u118 118),Z713⟩,⟨(R Z1525 u22 22),Z5094,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u38 Z2362 38),(R (R Z6583 u44 44) u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩⟩,⟨⟨Z159,Z3434,(R Z7255 u118 118),Z159⟩,⟨Z922,Z4576,(R Z7801 u118 118),Z922⟩,⟨Z1822,Z5275,Z1822,Z1822⟩,⟨(R u113 Z2537 113),(R Z6799 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z349,Z3641,(R (R Z7409 u88 88) u118 118),Z349⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z4807,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2015,(R Z5511 u90 90),Z2015,Z2015⟩,⟨(R u127 Z2847 127),Z6902,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3843,(R (R Z7549 u88 88) u116 116),(R u15 Z517 15)⟩,⟨(R Z1364 u31 31),(R Z4930 u76 76),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2155,Z5846,Z2155,Z2155⟩,⟨(R u127 Z3061 127),(R Z7036 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3263 127),(R Z7172 u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z732 15),(R Z4314 u90 90),(R (R Z7718 u44 44) u108 108),(R u15 Z732 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5137,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2390,Z6719,Z2390,Z2390⟩⟩,⟨⟨(R Z192 u76 76),Z3489,(R (R Z7286 u44 44) u108 108),(R Z192 u76 76)⟩,⟨Z970,Z4714,(R (R Z7833 u44 44) u108 108),Z970⟩,⟨(R (R Z1869 u108 108) u116 116),Z5305,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u113 Z2577 113),Z6828,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z386,Z3680,(R (R Z7486 u116 116) u118 118),Z386⟩,⟨(R Z1179 u88 88),Z4831,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2061,(R Z5565 u90 90),Z2061,Z2061⟩,⟨(R u113 Z2940 113),(R Z6943 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3879,(R (R Z7573 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u32 Z1399 32),(R (R Z4966 u76 76) u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2182,(R (R Z6011 u44 44) u108 108),Z2182,Z2182⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7063 u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,Z7201,(R u65 Z65 65)⟩,⟨(R u15 Z760 15),(R Z4374 u90 90),(R Z7746 u118 118),(R u15 Z760 15)⟩,⟨(R Z1759 u102 102),Z5182,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2475 u44 44),Z6737,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),Z3536,Z7332,(R u65 Z239 65)⟩,⟨Z986,(R Z4747 u76 76),Z986,Z986⟩,⟨(R u38 Z1925 38),Z5436,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2645 u116 116),(R Z6861 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3722,(R (R Z7510 u88 88) u118 118),(R u65 Z434 65)⟩,⟨(R Z1282 u90 90),Z4879,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2090,Z5643,Z2090,Z2090⟩,⟨Z2984,(R Z6979 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z648 79),Z3992,Z7635,(R u79 Z648 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5014 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2241,(R (R Z6215 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R Z7094 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,Z7220,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4420 u90 90),(R (R Z7766 u116 116) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1788,(R Z5228 u90 90),Z1788,Z1788⟩,⟨(R u49 Z2515 49),Z6763,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z300,Z3596,(R Z7381 u118 118),Z300⟩,⟨Z1038,Z4769,Z1038,Z1038⟩,⟨(R u38 Z1942 38),Z5484,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2743 113),(R Z6883 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z472,Z3767,(R (R Z7528 u88 88) u116 116),Z472⟩,⟨Z1301,Z4900,Z1301,Z1301⟩,⟨Z2122,Z5770,Z2122,Z2122⟩,⟨(R Z3016 u90 90),Z7009,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z693,Z4044,Z7660,Z693⟩,⟨Z1491,(R Z5053 u76 76),Z1491,Z1491⟩,⟨Z2343,(R Z6398 u88 88),Z2343,Z2343⟩,⟨Z3209,Z7129,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 (R Z3247 u31 31) 63),Z7159,(R u65 Z20 65)⟩,⟨Z717,Z4152,Z7691,Z717⟩,⟨(R u86 Z1546 86),Z5100,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u38 Z2366 38),Z6615,(R u38 Z2366 38),(R u38 Z2366 38)⟩⟩,⟨⟨Z165,Z3451,(R Z7263 u118 118),Z165⟩,⟨Z941,Z4634,(R (R (R Z7810 u44 44) u108 108) u118 118),Z941⟩,⟨Z1830,Z5288,Z1830,Z1830⟩,⟨(R u49 Z2542 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z365,Z3649,(R Z7431 u116 116),Z365⟩,⟨Z1129,Z4812,Z1129,Z1129⟩,⟨Z2029,(R Z5528 u90 90),Z2029,Z2029⟩,⟨(R u120 (R (R Z2906 u116 116) u118 118) 120),Z6906,(R u120 (R (R Z2906 u116 116) u118 118) 120),(R u120 (R (R Z2906 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u79 Z550 79),Z3855,(R Z7556 u88 88),(R u79 Z550 79)⟩,⟨Z1375,(R Z4935 u76 76),Z1375,Z1375⟩,⟨(R Z2159 u44 44),Z5859,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3071,Z7041,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 (R u32 Z3268 32) 63),Z7177,(R u1 Z37 1)⟩,⟨(R (R u15 Z741 15) u31 31),Z4338,(R (R (R Z7724 u44 44) u108 108) u116 116),(R (R u15 Z741 15) u31 31)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5152,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2398 u102 102),Z6723,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3496,(R (R Z7290 u116 116) u118 118),(R u1 Z201 1)⟩,⟨Z974,Z4732,Z7839,Z974⟩,⟨(R u38 Z1874 38),Z5312,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2596 49),Z6838,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z397,Z3686,(R Z7492 u88 88),Z397⟩,⟨(R u32 Z1190 32),Z4843,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2065,(R Z5573 u90 90),Z2065,Z2065⟩,⟨(R u113 Z2952 113),(R Z6948 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z618,Z3884,Z7587,Z618⟩,⟨(R u32 Z1405 32),(R (R Z4972 u76 76) u90 90),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2186 u108 108),Z6103,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3125 63),(R Z7080 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,(R Z7205 u88 88),(R u65 Z69 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4396 u90 90),(R Z7752 u118 118),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1763 u102 102),Z5189,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2479 u44 44),(R Z6745 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u38 Z256 38),Z3546,Z7342,(R u38 Z256 38)⟩,⟨Z990,Z4753,Z990,Z990⟩,⟨(R u38 Z1930 38),Z5449,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2667,Z6868,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R Z7514 u88 88),(R u65 Z446 65)⟩,⟨Z1287,Z4884,Z1287,Z1287⟩,⟨Z2099,Z5671,Z2099,Z2099⟩,⟨Z2991,Z6984,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z659 79),Z4002,Z7642,(R u79 Z659 79)⟩,⟨Z1452,(R Z5020 u76 76),Z1452,Z1452⟩,⟨Z2304,(R (R Z6275 u44 44) u108 108),Z2304,Z2304⟩,⟨Z3182,Z7098,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3392,(R (R Z7233 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4456,Z7772,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1799,(R Z5234 u90 90),Z1799,Z1799⟩,⟨(R u49 Z2524 49),(R Z6776 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3613,(R (R (R Z7390 u44 44) u108 108) u118 118),(R u15 Z309 15)⟩,⟨(R Z1048 u22 22),Z4774,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u38 Z1946 38),Z5489,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u38 Z2761 38),Z6888,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z483,Z3793,(R (R (R Z7534 u44 44) u88 88) u108 108),Z483⟩,⟨Z1305,(R (R Z4907 u76 76) u90 90),Z1305,Z1305⟩,⟨Z2133,Z5775,Z2133,Z2133⟩,⟨(R u63 Z3023 63),Z7015,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z697,(R Z4062 u76 76),Z7666,Z697⟩,⟨Z1497,Z5063,Z1497,Z1497⟩,⟨Z2348,(R (R Z6474 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3216,(R Z7134 u116 116),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3251 127),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u65 Z24 65)⟩,⟨Z721,(R Z4198 u90 90),Z7696,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5107 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2375,(R Z6663 u116 116),Z2375,Z2375⟩⟩,⟨⟨Z177,Z3456,(R Z7269 u116 116),Z177⟩,⟨Z951,Z4660,(R Z7817 u118 118),Z951⟩,⟨(R Z1844 u44 44),Z5294,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2546 49),Z6818,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z374,Z3661,(R Z7442 u118 118),Z374⟩,⟨(R Z1150 u31 31),(R Z4818 u90 90),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u38 Z2034 38),(R Z5544 u90 90),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R Z6914 u116 116),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z557 79),Z3863,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u79 Z557 79)⟩,⟨Z1389,(R Z4956 u76 76),Z1389,Z1389⟩,⟨Z2168,Z5868,Z2168,Z2168⟩,⟨(R Z3094 u44 44),Z7045,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3291 127),(R Z7185 u116 116),(R u1 Z41 1)⟩,⟨(R u79 Z747 79),Z4350,(R Z7728 u118 118),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5168,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6728 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3505,(R Z7308 u88 88),(R u65 Z221 65)⟩,⟨Z978,(R (R Z4737 u76 76) u90 90),(R (R (R Z7844 u44 44) u108 108) u118 118),Z978⟩,⟨Z1891,(R Z5423 u90 90),Z1891,Z1891⟩,⟨(R u49 Z2608 49),Z6844,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3703,(R Z7501 u88 88),(R Z404 u88 88)⟩,⟨Z1236,Z4861,Z1236,Z1236⟩,⟨(R u120 Z2075 120),(R Z5580 u90 90),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u113 Z2958 113),(R (R Z6956 u88 88) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3934,(R (R Z7600 u44 44) u108 108),(R u15 Z622 15)⟩,⟨Z1410,(R (R Z4978 u76 76) u90 90),Z1410,Z1410⟩,⟨(R Z2212 u44 44),Z6139,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3137 63),(R Z7085 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨Z88,Z3328,(R (R (R Z7210 u44 44) u88 88) u108 108),Z88⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4404 u90 90),Z7758,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1772,Z5214,Z1772,Z1772⟩,⟨(R Z2502 u108 108),(R Z6750 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R Z268 u22 22),Z3561,Z7354,(R Z268 u22 22)⟩,⟨Z1004,Z4758,Z1004,Z1004⟩,⟨(R u38 Z1934 38),Z5466,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2672 u56 56),(R (R Z6874 u44 44) u108 108),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u65 Z452 65),Z3758,(R (R Z7519 u88 88) u116 116),(R u65 Z452 65)⟩,⟨Z1293,Z4889,Z1293,Z1293⟩,⟨Z2108,Z5703,Z2108,Z2108⟩,⟨Z3002,Z6993,Z3002,Z3002⟩⟩,⟨⟨Z676,Z4020,(R (R Z7647 u44 44) u108 108),Z676⟩,⟨(R Z1470 u31 31),(R Z5038 u76 76),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2319,(R Z6363 u88 88),Z2319,Z2319⟩,⟨Z3195,Z7110,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z139,Z3397,Z7237,Z139⟩,⟨(R Z886 u22 22),Z4561,(R (R Z7787 u44 44) u108 108),(R Z886 u22 22)⟩,⟨Z1812,Z5248,Z1812,Z1812⟩,⟨(R u113 Z2528 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3617,(R Z7400 u88 88),(R u79 Z331 79)⟩,⟨(R u86 Z1057 86),Z4779,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2001,Z5495,Z2001,Z2001⟩,⟨(R u63 Z2820 63),Z6892,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3799,(R Z7539 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1309,(R Z4917 u76 76),Z1309,Z1309⟩,⟨Z2141,Z5784,Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R Z7024 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z705,(R Z4084 u76 76),(R (R Z7673 u44 44) u108 108),Z705⟩,⟨(R u32 Z1503 32),Z5068,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u38 Z2353 38),Z6535,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3225 u118 118),(R (R Z7140 u44 44) u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3233 63),Z7148,(R u1 Z6 1)⟩,⟨Z710,(R Z4116 u76 76),(R (R Z7681 u44 44) u108 108),Z710⟩,⟨(R u32 Z1513 32),Z5089,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u38 Z2359 38),(R Z6559 u116 116),(R u38 Z2359 38),(R u38 Z2359 38)⟩⟩,⟨⟨Z153,Z3420,(R (R Z7252 u44 44) u108 108),Z153⟩,⟨(R u86 Z903 86),Z4573,Z7793,(R u86 Z903 86)⟩,⟨Z1818,Z5270,Z1818,Z1818⟩,⟨(R u113 Z2533 113),(R Z6794 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3633,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u79 Z343 79)⟩,⟨(R u86 Z1110 86),Z4803,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2009,Z5504,Z2009,Z2009⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6899 u118 118),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3823,(R Z7545 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1341,(R Z4924 u76 76),Z1341,Z1341⟩,⟨Z2146,Z5833,Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z7031 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3259 127),Z7169,(R u65 Z29 65)⟩,⟨(R u15 Z728 15),Z4238,(R Z7710 u118 118),(R u15 Z728 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5123,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2384,(R (R Z6687 u44 44) u108 108),Z2384,Z2384⟩⟩,⟨⟨(R Z189 u76 76),Z3464,(R (R Z7283 u44 44) u108 108),(R Z189 u76 76)⟩,⟨Z966,Z4696,(R (R Z7826 u44 44) u108 108),Z966⟩,⟨(R (R Z1865 u108 108) u116 116),Z5301,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2551 49),Z6825,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z379,Z3672,(R (R (R Z7481 u44 44) u108 108) u118 118),Z379⟩,⟨Z1168,(R Z4824 u90 90),Z1168,Z1168⟩,⟨(R u38 Z2043 38),(R Z5550 u90 90),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2921 49),(R Z6930 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z579,Z3874,(R (R Z7565 u88 88) u116 116),Z579⟩,⟨(R u32 Z1395 32),(R Z4962 u76 76),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2179,Z5991,Z2179,Z2179⟩,⟨Z3110,(R Z7051 u118 118),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R u120 Z3298 120) 127),Z7194,(R u65 Z62 65)⟩,⟨(R u79 Z757 79),Z4366,Z7741,(R u79 Z757 79)⟩,⟨Z1752,Z5177,Z1752,Z1752⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6734 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3521,(R (R Z7318 u88 88) u118 118),(R u65 Z233 65)⟩,⟨Z983,(R Z4744 u76 76),(R (R Z7849 u116 116) u118 118),Z983⟩,⟨(R Z1919 u102 102),(R Z5429 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2634 113),(R Z6854 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3716,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u1 Z415 1)⟩,⟨Z1274,Z4867,Z1274,Z1274⟩,⟨Z2086,Z5613,Z2086,Z2086⟩,⟨Z2977,Z6974,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z645 79),Z3982,(R (R Z7626 u44 44) u108 108),(R u79 Z645 79)⟩,⟨Z1429,(R Z5000 u76 76),Z1429,Z1429⟩,⟨(R Z2237 u108 108),Z6195,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7091 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3353,Z7217,(R u1 Z102 1)⟩,⟨Z811,(R Z4415 u90 90),(R Z7763 u116 116),Z811⟩,⟨Z1785,Z5221,Z1785,Z1785⟩,⟨(R u49 Z2510 49),Z6760,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3579,Z7366,(R u86 Z287 86)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4764,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z1939 38),Z5472,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2719 49),(R Z6879 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z463,Z3763,(R Z7524 u88 88),Z463⟩,⟨Z1298,Z4896,Z1298,Z1298⟩,⟨Z2115,Z5767,Z2115,Z2115⟩,⟨(R Z3013 u90 90),(R Z6999 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z690,Z4034,(R (R Z7655 u44 44) u108 108),Z690⟩,⟨Z1481,(R Z5049 u76 76),Z1481,Z1481⟩,⟨Z2339,(R Z6388 u88 88),Z2339,Z2339⟩,⟨Z3201,(R (R Z7123 u44 44) u108 108),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3238 63),(R Z7156 u118 118),(R u1 Z12 1)⟩,⟨Z714,Z4131,(R Z7686 u116 116),Z714⟩,⟨(R u86 Z1534 86),Z5095,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u38 Z2363 38),(R Z6591 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩⟩,⟨⟨Z160,Z3437,Z7256,Z160⟩,⟨Z934,Z4584,(R (R Z7803 u44 44) u108 108),Z934⟩,⟨Z1824,Z5276,Z1824,Z1824⟩,⟨(R u113 Z2538 113),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z353,Z3642,Z7411,Z353⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z4808,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2025,(R Z5519 u90 90),Z2025,Z2025⟩,⟨(R u127 Z2849 127),(R Z6903 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3847,(R (R Z7550 u88 88) u118 118),(R u15 Z518 15)⟩,⟨(R Z1366 u31 31),(R Z4931 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2156,Z5849,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z7038,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3264,Z7173,(R u65 Z34 65)⟩,⟨(R u15 Z735 15),(R Z4316 u90 90),(R Z7721 u118 118),(R u15 Z735 15)⟩,⟨Z1659,Z5149,Z1659,Z1659⟩,⟨Z2393,Z6720,Z2393,Z2393⟩⟩,⟨⟨(R Z193 u76 76),Z3491,(R Z7287 u116 116),(R Z193 u76 76)⟩,⟨Z971,Z4716,(R (R (R Z7834 u44 44) u108 108) u116 116),Z971⟩,⟨(R (R Z1870 u108 108) u116 116),Z5306,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R Z2593 u116 116) u118 118),(R (R Z6834 u44 44) u108 108),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨Z390,Z3682,(R Z7489 u88 88),Z390⟩,⟨(R Z1180 u88 88),Z4834,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u120 Z2062 120),(R Z5568 u90 90),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u113 Z2943 113),(R Z6944 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z589 u44 44),Z3880,(R Z7575 u116 116),(R Z589 u44 44)⟩,⟨(R u32 Z1400 32),(R (R Z4967 u76 76) u90 90),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2183 u108 108),(R Z6019 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7066 u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,(R Z7202 u88 88),(R u65 Z66 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4384 u90 90),Z7747,(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1760 u102 102),Z5183,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2476 u44 44),Z6740,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨Z244,Z3540,Z7333,Z244⟩,⟨Z987,(R Z4749 u76 76),Z987,Z987⟩,⟨(R u38 Z1927 38),Z5439,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2655,Z6862,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z437 65),Z3733,(R Z7511 u88 88),(R u65 Z437 65)⟩,⟨(R Z1283 u90 90),Z4881,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2093,Z5648,Z2093,Z2093⟩,⟨Z2986,(R Z6980 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z656 79),(R Z3994 u90 90),(R (R Z7638 u44 44) u108 108),(R u79 Z656 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5016 u76 76),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2295,Z6219,Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z7095,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3372,(R (R Z7222 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4432,(R Z7767 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1789,(R Z5229 u90 90),Z1789,Z1789⟩,⟨(R u49 Z2517 49),Z6767,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3598,(R (R Z7383 u44 44) u108 108),(R u15 Z302 15)⟩,⟨(R Z1044 u22 22),(R Z4770 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z1943 38),Z5486,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2744 113),Z6884,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z473,Z3771,(R (R Z7529 u88 88) u118 118),Z473⟩,⟨Z1302,Z4903,Z1302,Z1302⟩,⟨Z2125,Z5772,Z2125,Z2125⟩,⟨(R Z3017 u90 90),(R (R Z7011 u44 44) u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z694,Z4046,(R (R Z7662 u44 44) u108 108),Z694⟩,⟨Z1494,(R Z5056 u76 76),Z1494,Z1494⟩,⟨Z2344,(R Z6400 u88 88),Z2344,Z2344⟩,⟨Z3210,Z7131,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3248 127),(R Z7160 u116 116),(R u65 Z21 65)⟩,⟨Z718,Z4164,(R (R Z7692 u44 44) u108 108),Z718⟩,⟨(R (R Z1549 u90 90) u96 96),Z5101,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2367,(R (R Z6635 u44 44) u108 108),Z2367,Z2367⟩⟩,⟨⟨Z166,Z3452,Z7264,Z166⟩,⟨Z948,Z4636,(R (R Z7811 u44 44) u108 108),Z948⟩,⟨Z1831,Z5290,Z1831,Z1831⟩,⟨(R u49 Z2543 49),(R Z6805 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z366,Z3651,Z7433,Z366⟩,⟨Z1130,(R Z4813 u90 90),Z1130,Z1130⟩,⟨Z2030,(R Z5530 u90 90),Z2030,Z2030⟩,⟨(R u120 (R (R (R Z2907 u88 88) u116 116) u118 118) 120),Z6907,(R u120 (R (R (R Z2907 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2907 u88 88) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u79 Z551 79),Z3858,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u79 Z551 79)⟩,⟨Z1376,(R Z4936 u76 76),Z1376,Z1376⟩,⟨(R Z2160 u44 44),Z5862,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3073,Z7042,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3270 63),Z7180,(R u1 Z38 1)⟩,⟨(R u79 Z742 79),Z4340,(R (R (R Z7725 u44 44) u108 108) u118 118),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5153,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2399 u102 102),Z6724,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u1 Z207 1),Z3498,(R Z7291 u116 116),(R u1 Z207 1)⟩,⟨Z975,(R Z4733 u76 76),(R (R Z7840 u116 116) u118 118),Z975⟩,⟨(R u38 Z1875 38),(R Z5418 u90 90),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2597 49),Z6840,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3688,(R Z7494 u88 88),(R Z400 u88 88)⟩,⟨(R u32 Z1199 32),Z4845,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u120 Z2066 120),(R Z5575 u90 90),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u113 Z2953 113),(R Z6949 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3885,(R (R Z7592 u44 44) u108 108),(R u15 Z619 15)⟩,⟨(R u32 Z1406 32),(R (R Z4973 u76 76) u90 90),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2188 u108 108),Z6107,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3126 63),(R Z7082 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R Z7206 u88 88),(R u65 Z70 65)⟩,⟨(R u15 Z765 15),(R Z4398 u90 90),(R (R Z7754 u44 44) u108 108),(R u15 Z765 15)⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨Z2494,(R Z6746 u118 118),Z2494,Z2494⟩⟩,⟨⟨(R u38 Z260 38),Z3547,(R (R Z7348 u44 44) u108 108),(R u38 Z260 38)⟩,⟨Z996,(R Z4754 u90 90),Z996,Z996⟩,⟨(R u38 Z1931 38),Z5450,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2669 u56 56),(R (R Z6869 u44 44) u108 108),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3741,(R Z7515 u88 88),(R u65 Z447 65)⟩,⟨Z1290,Z4885,Z1290,Z1290⟩,⟨Z2104,Z5682,Z2104,Z2104⟩,⟨Z2992,(R (R Z6987 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z660 79),Z4004,Z7643,(R u79 Z660 79)⟩,⟨Z1464,(R Z5031 u76 76),Z1464,Z1464⟩,⟨Z2316,(R (R Z6331 u44 44) u108 108),Z2316,Z2316⟩,⟨Z3184,(R (R Z7102 u44 44) u108 108),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3393,Z7234,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4476,(R Z7774 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1800,Z5237,Z1800,Z1800⟩,⟨(R u113 Z2525 113),(R Z6777 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3614,(R (R Z7391 u44 44) u108 108),(R u15 Z317 15)⟩,⟨(R u86 Z1051 86),Z4776,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z1950 38),Z5490,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u38 Z2770 38),Z6889,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z484,Z3794,(R Z7535 u88 88),Z484⟩,⟨Z1306,(R Z4909 u76 76),Z1306,Z1306⟩,⟨Z2134,Z5778,Z2134,Z2134⟩,⟨(R u63 Z3024 63),Z7018,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z702,(R Z4064 u76 76),(R (R Z7668 u44 44) u108 108),Z702⟩,⟨Z1499,Z5065,Z1499,Z1499⟩,⟨(R u38 Z2350 38),(R (R Z6475 u44 44) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3219,(R Z7135 u118 118),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3252 127),(R (R (R Z7165 u44 44) u108 108) u118 118),(R u65 Z25 65)⟩,⟨Z722,Z4214,(R (R Z7700 u44 44) u108 108),Z722⟩,⟨(R u32 Z1617 32),(R Z5108 u90 90),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2377,(R Z6667 u118 118),Z2377,Z2377⟩⟩,⟨⟨Z179,Z3458,(R Z7270 u118 118),Z179⟩,⟨Z952,Z4668,(R (R Z7818 u44 44) u108 108),Z952⟩,⟨Z1845,Z5296,Z1845,Z1845⟩,⟨(R u49 Z2547 49),Z6819,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z375,Z3666,(R (R Z7448 u44 44) u108 108),Z375⟩,⟨(R Z1153 u31 31),(R Z4819 u90 90),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2035,(R Z5545 u90 90),Z2035,Z2035⟩,⟨(R u120 (R (R (R Z2911 u88 88) u116 116) u118 118) 120),(R Z6915 u118 118),(R u120 (R (R (R Z2911 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2911 u88 88) u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z562 u76 76),Z3864,(R (R Z7561 u88 88) u116 116),(R Z562 u76 76)⟩,⟨Z1390,(R Z4958 u76 76),Z1390,Z1390⟩,⟨Z2169,Z5871,Z2169,Z2169⟩,⟨(R Z3095 u44 44),Z7046,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R u120 Z3292 120) 127),(R Z7186 u118 118),(R u1 Z42 1)⟩,⟨(R u79 Z748 79),Z4354,Z7729,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5170,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6729 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3506,(R Z7310 u88 88),(R u65 Z225 65)⟩,⟨Z979,(R Z4738 u76 76),(R (R Z7845 u44 44) u108 108),Z979⟩,⟨Z1897,(R Z5424 u90 90),Z1897,Z1897⟩,⟨(R u49 Z2609 49),(R Z6845 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3704,(R Z7502 u88 88),(R Z405 u88 88)⟩,⟨Z1256,Z4862,Z1256,Z1256⟩,⟨(R u120 Z2076 120),(R Z5582 u90 90),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2961,(R (R Z6957 u88 88) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z631 15),Z3959,Z7604,(R u15 Z631 15)⟩,⟨(R u32 Z1411 32),(R Z4981 u76 76),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2214 u44 44),Z6147,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),(R Z7086 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3331,(R Z7211 u88 88),(R u1 Z89 1)⟩,⟨(R u79 Z786 79),(R Z4406 u90 90),(R (R Z7759 u44 44) u108 108),(R u79 Z786 79)⟩,⟨Z1773,Z5215,Z1773,Z1773⟩,⟨(R Z2503 u108 108),Z6752,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u86 Z276 86),Z3566,(R (R Z7357 u44 44) u108 108),(R u86 Z276 86)⟩,⟨Z1010,Z4760,Z1010,Z1010⟩,⟨(R u38 Z1935 38),Z5467,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2673 u56 56),(R (R (R Z6875 u44 44) u108 108) u116 116),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z455,Z3759,(R (R Z7520 u88 88) u118 118),Z455⟩,⟨Z1294,Z4890,Z1294,Z1294⟩,⟨Z2109,Z5704,Z2109,Z2109⟩,⟨Z3003,Z6994,Z3003,Z3003⟩⟩,⟨⟨Z677,Z4024,Z7648,Z677⟩,⟨(R Z1471 u31 31),(R Z5040 u76 76),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2326,(R Z6364 u88 88),Z2326,Z2326⟩,⟨Z3196,(R (R Z7113 u44 44) u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z141,Z3399,(R (R Z7243 u44 44) u108 108),Z141⟩,⟨(R Z887 u22 22),Z4563,(R (R (R Z7788 u44 44) u108 108) u116 116),(R Z887 u22 22)⟩,⟨Z1813,Z5253,Z1813,Z1813⟩,⟨(R u113 Z2529 113),(R Z6790 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3618,(R Z7401 u88 88),(R u79 Z334 79)⟩,⟨(R u86 Z1058 86),Z4780,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2002,Z5498,Z2002,Z2002⟩,⟨(R u63 Z2824 63),Z6893,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z507 u76 76),Z3800,(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z507 u76 76)⟩,⟨Z1310,(R Z4919 u76 76),Z1310,Z1310⟩,⟨Z2142,Z5785,Z2142,Z2142⟩,⟨Z3042,(R (R Z7027 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z706,(R Z4096 u76 76),(R Z7675 u116 116),Z706⟩,⟨(R u32 Z1504 32),Z5069,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2355,Z6539,Z2355,Z2355⟩,⟨(R Z3227 u118 118),(R Z7143 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38253 ok38253)
