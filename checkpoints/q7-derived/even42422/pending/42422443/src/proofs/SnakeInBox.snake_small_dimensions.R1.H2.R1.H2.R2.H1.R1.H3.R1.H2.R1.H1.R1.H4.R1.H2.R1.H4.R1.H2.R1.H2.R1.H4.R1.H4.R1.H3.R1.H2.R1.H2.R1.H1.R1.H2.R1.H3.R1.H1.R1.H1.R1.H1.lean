import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37421 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375389) (lf 936849884542795832) (lf 90117)) (node (lf 1826959) (lf 864776894657298456) (lf 1826959) (lf 1826959)) (node (lf 1153027620231151800) (lf 1135039055815114804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726091) (lf 1098953083654569992) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3342667) (lf 16375513192) (lf 13624270987)) (node (lf 1053944579064422538) (lf 783712100156801052) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 114912858300615) (lf 131955757547606) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 6789167512429386874900) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155217544) (lf 3408255) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33538661834773) (lf 7822284270745919422504) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510330785941) (lf 134155384815664) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303956283577) (lf 103365233573926) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361547) (lf 8855193839290336739344) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 16643981356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567320846287716436) (lf 1062972122102333528) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1007727) (lf 1098981670956531760) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409359877) (lf 3506473) (lf 120958896275516) (lf 1409359877)) (node (lf 15369314437) (lf 100059182366744) (lf 15369314437) (lf 15369314437)) (node (lf 1035945575865442498) (lf 9298239977124063477814) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177963) (lf 7305676342096147333132) (lf 16175177963) (lf 16175177963))) (node (node (lf 86321394720901) (lf 3178845) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 10469408796) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 1004406080123928584) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 6936777493816350752788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 11677491246) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 95661001654316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 101162049855544) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 11408900138) (lf 16980599027) (lf 16980599027))) (node (node (lf 85835946946058649289785356) (lf 6862972500923845558288) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026805) (lf 102266258800686) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 6936642379230459625480) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 1062964968028782640) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3309875) (lf 990895279094595644) (lf 11208351879)) (node (lf 127005875364007) (lf 119852807651352) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593296392) (lf 116561118134336) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16040943823) (lf 6936804511016068513804) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 3178861) (lf 13892722831) (lf 13892722831)) (node (lf 35737416622097) (lf 116558702215196) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438002440724053245970) (lf 76972794044428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980628) (lf 8117414150532183326740) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558232961156) (lf 16644595832) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339772813337) (lf 131948911951916) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901719) (lf 13557555274) (lf 8120901719) (lf 8120901719)) (node (lf 68726792364093) (lf 9002857878166480322602) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572181645) (lf 9150404794865009737744) (lf 121506572181645) (lf 121506572181645)) (node (lf 33538661785629) (lf 131953073193006) (lf 33538661785629) (lf 33538661785629)) (node (lf 1089999768121016514) (lf 1062924286098276360) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17248952513) (lf 103366038880306) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 92918464454791) (lf 3375425) (lf 13959495760) (lf 92918464454791)) (node (lf 10920940896786848227336) (lf 14227767320) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 14027415693) (lf 117661569302606) (lf 14027415693) (lf 14027415693)) (node (lf 111225344864161882050265136) (lf 120955675049996) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 82209907429028706310520840) (lf 3375481) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 32439284441139) (lf 1116985074618040360) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 1004411579695415334) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 972858890352525332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 48929945329673) (lf 6420169578360718196752) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524816023577) (lf 12885426220) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626206978123) (lf 15838576735) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224522429) (lf 972875381952888880) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 188431) (lf 9298113855443775946768) (lf 188431) (lf 188431)) (node (lf 516151) (lf 1135009369000722484) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 8707709954294892953608) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 1098976173398753330) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 8707836081472738623544) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 92361929850904) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 8855301946572114755638) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 6936642381429482881036) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 1098987168515031110) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 10469343260) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858267791) (lf 9298239994716249522262) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 765693307493105684) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 79167790276624) (lf 5570207763) (lf 5570207763)) (node (lf 64325524332597) (lf 9298023796645367906344) (lf 64325524332597) (lf 64325524332597)) (node (lf 134704738771093) (lf 936853737799548978) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153058410315284664) (lf 114360350015526) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111123) (lf 79168327221264) (lf 14698111123) (lf 14698111123)) (node (lf 103916399583387) (lf 1135043453861691436) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766869) (lf 1099008066416705644) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138689183988937637950) (lf 14093533232) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1122437) (lf 3309867) (lf 8117459208518689669180) (lf 1122437)) (node (lf 15302197380) (lf 131948911886360) (lf 15302197380) (lf 15302197380)) (node (lf 8486466157489704943750) (lf 9150449853951027707962) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 828739301008605196) (lf 16980517101) (lf 16980517101))) (node (node (lf 702640716170477700) (lf 3318163) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 100066027552796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948559) (lf 1004411577682149384) (lf 16174948559) (lf 16174948559)) (node (lf 112434676543674628493180980) (lf 801722104512135188) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46731190542357) (lf 1597492) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 927837185984806956) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 12617244732) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846315739) (lf 93465468076074) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736230924) (lf 95667175669776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 105564793733166) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827023) (lf 666607518621007880) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 1062968266563715120) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 9003074060844199149628) (lf 13356032135)) (node (lf 1035923583082487942) (lf 138546787024920) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12175256455500754599946) (lf 117660629778496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040714415) (lf 8117396131735627300876) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3342701) (lf 13892706439) (lf 13892706439)) (node (lf 26941055115281) (lf 119857237147676) (lf 26941055115281) (lf 26941055115281)) (node (lf 133605092925651) (lf 828743701672427540) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 108861583835156) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 756683904919994384) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 12214255660) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385241) (lf 14966980688) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 120957688315946) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117288054694580748428) (lf 8855274904083629555728) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 9298239972726016966702) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 8707664918298619166728) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 8707709977384637136946) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92368171745412) (lf 3506497) (lf 120960372670546) (lf 92368171745412)) (node (lf 12416524425) (lf 16107044888) (lf 12416524425) (lf 12416524425)) (node (lf 15906611409) (lf 138552290541646) (lf 15906611409) (lf 15906611409)) (node (lf 132507192107217) (lf 8707754992490189996044) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 79724190736521) (lf 3506553) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 95668786282536) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369429) (lf 14966669354) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306077753) (lf 8707854076080038838292) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054144109948558278664) (lf 7600761199080276983824) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 136901614297257) (lf 13825065004) (lf 136901614297257) (lf 136901614297257)) (node (lf 138003542139091) (lf 16376389748) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104127525053) (lf 12348489776) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319063) (lf 8855419019271705673744) (lf 1319063) (lf 1319063)) (node (lf 1564855) (lf 1080969471201902644) (lf 1564855) (lf 1564855)) (node (lf 8121098345) (lf 115457848393736) (lf 8121098345) (lf 8121098345)) (node (lf 3457297) (lf 8117414170323392626744) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1062950674377801784) (lf 1597573)) (node (lf 4362346513) (lf 954855485616750616) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 116560447045686) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 666609717644263436) (lf 1941613) (lf 1941613))) (node (node (lf 9887580933094851559428) (lf 3227987) (lf 1098993765584797778) (lf 9887580933094851559428)) (node (lf 59927477755949) (lf 783712100559470620) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405532684431) (lf 9298239996915272777818) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 9932505108) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 13087506460) (lf 12013707411) (lf 12013707411)) (node (lf 11363716799950966136882) (lf 9150539916047970631720) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9003002018649834406036) (lf 1099000916571226162) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410180837560) (lf 11140923430) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 8043618171440365453450) (lf 927820693310373904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 11677368366) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 6789032397843495747592) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 15838576688) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1105927) (lf 3440943) (lf 936852083566051388) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 819750793317302296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159879) (lf 9150539925943575281722) (lf 7047159879) (lf 7047159879)) (node (lf 7584211051) (lf 972854491231944716) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3228003) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 8855274910680699322396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422773392) (lf 860288693293219852) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028069) (lf 7969822183543728963604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83418980732527781374738436) (lf 14227767331) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 1116988373152940076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 1004421476776607804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 97867943788586) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186381) (lf 864770297587728400) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 113261375242286) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 1098999263142838320) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1140924423) (lf 3506487) (lf 120959567364166) (lf 1140924423)) (node (lf 31339370061863) (lf 1116992771199516696) (lf 31339370061863) (lf 31339370061863)) (node (lf 14698537163) (lf 131954281152576) (lf 14698537163) (lf 14698537163)) (node (lf 62129722695761) (lf 103363488743436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175854093) (lf 3441009) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695672337) (lf 9298239962830412316700) (lf 62125695672337) (lf 62125695672337)) (node (lf 133604958691475) (lf 14966489108) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130791) (lf 120956211920916) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 819734300642705424) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542185) (lf 864793387331960876) (lf 35737953542185) (lf 35737953542185)) (node (lf 136354006221012) (lf 14496292952) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067180253) (lf 8707836073776157229098) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117414157133615890572) (lf 105562780467216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105565801365660) (lf 12214255668) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892455) (lf 828737105206640648) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 114361155321906) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033271307) (lf 3211591) (lf 120960775323736) (lf 5033271307)) (node (lf 90068884478223274941366282) (lf 1135043453861691416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129757137731786) (lf 8855401042256591503444) (lf 129757137731786) (lf 129757137731786)) (node (lf 132507124990160) (lf 9002983962463372509196) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 114908697043081) (lf 3244411) (lf 114908697043081) (lf 114908697043081)) (node (lf 102266796662930) (lf 954855485616848936) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327672078421) (lf 516144) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950812216) (lf 9003074038853966594068) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107194376) (lf 9297861653864642740240) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136351858475176) (lf 1080980466318344236) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029675162) (lf 111057654505546) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513899808129212) (lf 1062950674377408560) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269911) (lf 138548129792016) (lf 1269911) (lf 1269911)) (node (lf 96716463925156082222497824) (lf 14227767348) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108807751488355205487820840) (lf 129751499767816) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293461) (lf 114361557975096) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 111063291478076) (lf 1597587)) (node (lf 105563922071696) (lf 1116985074618007576) (lf 105563922071696) (lf 105563922071696)) (node (lf 98531217821735768159698950) (lf 131953610063926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 765688905688498188) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652997286160605188) (lf 3424599) (lf 9003074078436385194076) (lf 9887652997286160605188)) (node (lf 26941189349415) (lf 8855220867485170778140) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 9298276037806919712880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329415221) (lf 81370840170516) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013756563) (lf 138546786959395) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 136350717116456) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 891813887665029176) (lf 1761367) (lf 1761367)) (node (lf 8255332411) (lf 1098969576328986662) (lf 8255332411) (lf 8255332411))) (node (node (lf 33537050976269) (lf 1116971880478507024) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 100067235512366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353181) (lf 8117197971152999383048) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 1098989367538040880) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3211569) (lf 8117540273311982485564) (lf 9597689991)) (node (lf 127005338443943) (lf 1116988373152940056) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352457) (lf 131953878499386) (lf 5973352457) (lf 5973352457)) (node (lf 16175194347) (lf 1098955282677366796) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3178857) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688749) (lf 8855301932278463594524) (lf 62125695688749) (lf 62125695688749)) (node (lf 50033483997203) (lf 14966423564) (lf 50033483997203) (lf 50033483997203)) (node (lf 9298276040563618513108) (lf 9002839851673342902292) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117108525670533) (lf 14362894422) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 105557411659820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1099000917242314812) (lf 1777753) (lf 1777753)) (node (lf 68727732019293) (lf 8707691958588081111082) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121506840682645) (lf 1134986279256490000) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311925) (lf 117659421818926) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 93467615510536) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 6936804531906789441586) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1677860873) (lf 3440955) (lf 120959835799626) (lf 1677860873)) (node (lf 57727112241161) (lf 1080969471201902616) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698504331) (lf 9298239982621621616704) (lf 14698504331) (lf 14698504331)) (node (lf 70926084153393) (lf 108861046964236) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 44533509398541) (lf 3178869) (lf 44533509398541) (lf 44533509398541)) (node (lf 62126769446929) (lf 927833887449907240) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206034056162730178) (lf 1099000914557960212) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880247) (lf 7969930269934786052116) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 1080943082922508304) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279119913) (lf 1116994970222805036) (lf 66524279119913) (lf 66524279119913)) (node (lf 16644776150) (lf 1564776) (lf 16644776150) (lf 16644776150)) (node (lf 141304224719069) (lf 828760191729549360) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778273) (lf 113259361976336) (lf 778273) (lf 778273)) (node (lf 138551150198940) (lf 864793387331960884) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911047) (lf 7453331357280361742344) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 134152364916786) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10403029131) (lf 3162443) (lf 14764802140) (lf 10403029131)) (node (lf 102266259726474) (lf 7084306414808068325404) (lf 102266259726474) (lf 102266259726474)) (node (lf 129757137731724) (lf 138552693194836) (lf 129757137731724) (lf 129757137731724)) (node (lf 1990771) (lf 747678905225494548) (lf 1990771) (lf 1990771))) (node (node (lf 7674566190327676371080) (lf 3506557) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1089973376620322962) (lf 1134999473396023336) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510599237843) (lf 122609103093808) (lf 121510599237843) (lf 121510599237843)) (node (lf 136905775554777) (lf 936839987327270950) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107144219) (lf 7084306408210998558736) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 1135024762163740716) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605909) (lf 1062972121565462608) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056887) (lf 972880879511109680) (lf 1056887) (lf 1056887))) (node (node (lf 1237135) (lf 756690501989793816) (lf 1237135) (lf 1237135)) (node (lf 106115557171361) (lf 14630469684) (lf 106115557171361) (lf 106115557171361)) (node (lf 8255266891) (lf 8707800026287440527368) (lf 8255266891) (lf 8255266891)) (node (lf 3473689) (lf 12348883000) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 8707800052675719594040) (lf 286725)) (node (lf 8191210140627507527822) (lf 10469212184) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 102266795671606) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726059) (lf 9003074032256896827400) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3359055) (lf 134156257230956) (lf 11476885643)) (node (lf 33538393350187) (lf 85765396987932) (lf 33538393350187) (lf 33538393350187)) (node (lf 131405666967755) (lf 136353804124246) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 6936741465019331723284) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 64325524299827) (lf 105564391079976) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470319253) (lf 12819251250) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641107641) (lf 8117414160427787976742) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550643867) (lf 9150341744470226436112) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 16912449580) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567303803656110108) (lf 1062972122370768988) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1007711) (lf 13288128560) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409392645) (lf 3522857) (lf 12617318460) (lf 1409392645)) (node (lf 1376388) (lf 105557411594264) (lf 1376388) (lf 1376388)) (node (lf 963883583311200390) (lf 7822284280641524072506) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980484331) (lf 765688909446594572) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940485) (lf 3195229) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971431) (lf 1080949679992504348) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 12818907144) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727329169461) (lf 97866467393556) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29138736029715) (lf 13087653934) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957927) (lf 819750793317302316) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1062954527768805432) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 909820588183650346) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 7084333429808762830864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026797) (lf 8855274920576303972398) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 81372987424776) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 1098993765584617520) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3326259) (lf 8707854098070271393852) (lf 13355835527)) (node (lf 127005338427527) (lf 426008) (lf 127005338427527) (lf 127005338427527)) (node (lf 1477237858288402440) (lf 8855392024062220468288) (lf 1477237858288402440) (lf 1477237858288402440)) (node (lf 16040943791) (lf 101164465455116) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3244397) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446959) (lf 8855392004271011168284) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020455122562727954) (lf 1062972117002059788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982748884) (lf 846758100785922068) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 954848892909928580) (lf 16913031292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136309) (lf 138546787024940) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973401625) (lf 13556768842) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419772) (lf 108863060230186) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730837) (lf 9297978747454954586128) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810925) (lf 136351119769646) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 1098953083654111240) (lf 1876069) (lf 1876069)) (node (lf 1157563659344281792) (lf 7674692309255023198258) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 92918464454789) (lf 3408193) (lf 129756331606096) (lf 92918464454789)) (node (lf 12416524455) (lf 1117009263874179096) (lf 12416524455) (lf 12416524455)) (node (lf 15906611403) (lf 119860592590926) (lf 15906611403) (lf 15906611403)) (node (lf 111225898279995991998988336) (lf 9396092940) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 3408249) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 30240126951443) (lf 1134999473395957800) (lf 30240126951443) (lf 30240126951443)) (node (lf 1744981) (lf 1099000915765919782) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8707836061681529323540) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846101) (lf 702640710196887568) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279021593) (lf 1080969471201902636) (lf 66524279021593) (lf 66524279021593)) (node (lf 67626072694859) (lf 15839518828) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664527069) (lf 1062947375842476080) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778263) (lf 117657408552976) (lf 778263) (lf 778263)) (node (lf 516143) (lf 954868679756480564) (lf 516143) (lf 516143)) (node (lf 1108016365720617126) (lf 9002857859474782650376) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326221) (lf 103366441533496) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 9002983986652628320312) (lf 1106053)) (node (lf 4362346525) (lf 92362466721816) (lf 4362346525) (lf 4362346525)) (node (lf 614467) (lf 9150449851752004452406) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 81373255860236) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3211601) (lf 972891875701358672) (lf 1155085)) (node (lf 59927477723179) (lf 1080949679992438812) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405666967695) (lf 131956025983066) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 9002776801278559600660) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 79169333854224) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864341) (lf 113260972589096) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 1004418177570586674) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445854497302812229816) (lf 115459861659686) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550627467) (lf 819734300642869264) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 819750793317351470) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733455517) (lf 5460866824533992112136) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105595) (lf 14496235568) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3326251) (lf 891816087292264508) (lf 10000375941)) (node (lf 1867908) (lf 136347495268376) (lf 1867908) (lf 1867908)) (node (lf 5973352519) (lf 9298023806540972556346) (lf 5973352519) (lf 5973352519)) (node (lf 16980484325) (lf 846753699786522636) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 9150404801462079504412) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027448465) (lf 1004413776705437704) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028083) (lf 6936804515414115024916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29138736029701) (lf 13087719478) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802102669479) (lf 954858784151683116) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 14966816828) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 1062942977795948586) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 8855220860888101011472) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504349) (lf 8855301942174068244526) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 8707529810309797806088) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 1098997064119550000) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 114362497499206) (lf 7305658333200028598407)) (node (lf 1035927981128999046) (lf 864791188308672536) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12175328513094792527882) (lf 8855401031261475225664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 828739304229896204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3285391) (lf 13892968591) (lf 13892968591)) (node (lf 62125695672361) (lf 131951865233436) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211795902611) (lf 1004406080929234964) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986798647) (lf 114359142055956) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838675991) (lf 79167790186512) (lf 5838675991) (lf 5838675991)) (node (lf 31339772715033) (lf 1080963973643681836) (lf 31339772715033) (lf 31339772715033)) (node (lf 66526426865689) (lf 14094426194) (lf 66526426865689) (lf 66526426865689)) (node (lf 139105067245805) (lf 11409358890) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414157133615939732) (lf 7600923328666862616592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472891) (lf 9298276001523035996206) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443613413) (lf 6936804508817045258248) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 9002857882564526833714) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92368641532038) (lf 3522881) (lf 14093713490) (lf 92368641532038)) (node (lf 101166412513416) (lf 16643981336) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832771213) (lf 9150666037728258162766) (lf 14832771213) (lf 14832771213)) (node (lf 141303419347153) (lf 8117504218126684389388) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697059469) (lf 3539321) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619585683) (lf 8855220874082240544808) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045651) (lf 93465468461098) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305946681) (lf 9003001981259928535060) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252200188107210772) (lf 7822122127965194256400) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136902151184553) (lf 1117005965339246636) (lf 136902151184553) (lf 136902151184553)) (node (lf 138003407855819) (lf 1004421477447696454) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131228) (lf 936849882931986480) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319055) (lf 9150566924451595370512) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 1116998268757737524) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 118756383326216) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490065) (lf 8707709980683172020280) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1098979471933636664) (lf 1138823)) (node (lf 10805813393) (lf 981877083783626776) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 9150539923744552026166) (lf 1728707) (lf 1728707)) (node (lf 62129722712109) (lf 8707529812508821061644) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9887652990688889487364) (lf 3277139) (lf 1062968266563846232) (lf 9887652990688889487364)) (node (lf 59926672416781) (lf 7084333436405832597532) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297862) (lf 136355548954736) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 936830091722620948) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 360483) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 117659019165736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070630109332) (lf 1004406083345154104) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389615723) (lf 129753513033766) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 954842291477250064) (lf 1286173) (lf 1286173)) (node (lf 138001260109979) (lf 1080959575597154350) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353237) (lf 6936606350433440595976) (lf 16980353237) (lf 16980353237)) (node (lf 2105535) (lf 16375513136) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 8707800054874742849596) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 864786790262095896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973270537) (lf 9298113878533520130106) (lf 5973270537) (lf 5973270537)) (node (lf 7584211023) (lf 990868890009862156) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3260771) (lf 5301739535) (lf 5301739535)) (node (lf 26941189365801) (lf 9150422815860589019164) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 1004406080392364044) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 8117396136133673811988) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 83418980840614172431630340) (lf 14227767363) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 1135002771930857516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1004423675799896124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298289549712696230074) (lf 9002812842170206535722) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730843) (lf 954842291477315600) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 116559910174766) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 8707610875103090622472) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 129749620686896) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13745036271621) (lf 3522871) (lf 13288407110) (lf 13745036271621)) (node (lf 26940786663433) (lf 12482723864) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772278987) (lf 136352327729216) (lf 15772278987) (lf 15772278987)) (node (lf 62129722695729) (lf 7674692288364302270476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175854089) (lf 3457393) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416572945) (lf 783718697226567720) (lf 35737416572945) (lf 35737416572945)) (node (lf 133605361377491) (lf 1004413777510744084) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 9932963860) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 864770297587499024) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 954865381221548076) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564376788) (lf 14967046232) (lf 14564376788) (lf 14564376788)) (node (lf 139105067180221) (lf 9002983978956046925866) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270363) (lf 8855301925681393827856) (lf 270363) (lf 270363)) (node (lf 138551351550138) (lf 1080963973643681844) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047274567) (lf 8707691939896383438856) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 120958225186866) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5033385995) (lf 3424585) (lf 14496366680) (lf 5033385995)) (node (lf 90068884532266470469812234) (lf 756690502258327580) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120960239353996) (lf 119860995244116) (lf 120960239353996) (lf 120960239353996)) (node (lf 1153054011731837136) (lf 990868890815528972) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114909770817677) (lf 3375485) (lf 114909770817677) (lf 114909770817677)) (node (lf 133053390700723) (lf 981877083783725096) (lf 133053390700723) (lf 133053390700723)) (node (lf 51133264076821) (lf 1564720) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643491687329514818043960) (lf 828753594659766310) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269787) (lf 756683905188560912) (lf 1269787) (lf 1269787)) (node (lf 1116998273120780456) (lf 1117009263874179116) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956933029609626) (lf 1062972121162809418) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9335178535360133824700) (lf 1098979471933243440) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269903) (lf 9150666003643397701648) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 1080980466318344244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 134149546344456) (lf 1925227) (lf 1925227)) (node (lf 3375385) (lf 115461069619256) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 873778601320824964) (lf 3326247) (lf 114361826410556) (lf 873778601320824964)) (node (lf 319523) (lf 1134999473395925016) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 136351656640566) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429734148749317144620) (lf 6789167508031340363788) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321394720907) (lf 3490135) (lf 1099008059235991656) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 819740897712701468) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 105013293342740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 1062930883168043028) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 138546787147820) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508519) (lf 138549740404776) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 1004413779926663224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255266875) (lf 801734195516145706) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129237020685) (lf 1134986279256424464) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 8855256906177794457646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135028616763703452) (lf 630578721601978376) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056383) (lf 990906273405468720) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3244337) (lf 972880880585080892) (lf 10134560903)) (node (lf 100616656707719) (lf 100059182432280) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047094281) (lf 136351925076026) (lf 7047094281) (lf 7047094281)) (node (lf 16175194343) (lf 6789203536828359393292) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3211625) (lf 9731956875) (lf 9731956875)) (node (lf 35737416622121) (lf 9150449837458353291292) (lf 35737416622121) (lf 35737416622121)) (node (lf 63228026216531) (lf 1004413776973873164) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863588) (lf 103364025614356) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85771907383428) (lf 1080981565829988387) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 113254932578348) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 13289119814) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366109) (lf 9002839863767970807850) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914654638221) (lf 7084369458605781860368) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221912093) (lf 8855401021365870575662) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892547) (lf 828737101985349640) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 7674674294856513683506) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2751602697) (lf 3473723) (lf 13556842570) (lf 2751602697)) (node (lf 57728186064937) (lf 1116998268757737496) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634058124478159274122) (lf 9298276011418640646208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129454063665) (lf 114358605185036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26940249612297) (lf 3277173) (lf 26940249612297) (lf 26940249612297)) (node (lf 91880723694654925561987088) (lf 954855485616783400) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8043744303020015894674) (lf 12819152934) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 8117504222524730900500) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 1116971880478343184) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279119897) (lf 1135009369000722476) (lf 66524279119897) (lf 66524279119897)) (node (lf 16644776148) (lf 852063) (lf 16644776148) (lf 16644776148)) (node (lf 141304224719037) (lf 846774590507466800) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221207) (lf 116557896908816) (lf 221207) (lf 221207)) (node (lf 138551351550108) (lf 954865381221548084) (lf 138551351550108) (lf 138551351550108)) (node (lf 16040911015) (lf 7969840191345168711688) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 9002947954557074407474) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11476770955) (lf 3195211) (lf 129757136912476) (lf 11476770955)) (node (lf 128655344124075) (lf 7822176177757792567324) (lf 128655344124075) (lf 128655344124075)) (node (lf 1695823) (lf 9150666041026793046100) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 91269397528596) (lf 7852679251) (lf 7852679251))) (node (node (lf 936828446616682632) (lf 3539325) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 33538930286643) (lf 7084369471799921393704) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704738771155) (lf 122609640030256) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554745) (lf 1098969576328527910) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107389979) (lf 7600815242275805528080) (lf 6107389979) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 14630469676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294557) (lf 115455701016658) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 990895278289027120) (lf 1056879) (lf 1056879))) (node (node (lf 1564823) (lf 85764859985944) (lf 1564823) (lf 1564823)) (node (lf 141300197728441) (lf 16107044916) (lf 141300197728441) (lf 141300197728441)) (node (lf 7181262891) (lf 972852293282758664) (lf 7181262891) (lf 7181262891)) (node (lf 3490073) (lf 129754720993336) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 548869) (lf 3440925) (lf 9002947957855609290808) (lf 548869)) (node (lf 1318945) (lf 1080949679992307736) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151776) (lf 7822284278442500816950) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943819) (lf 666609713886167052) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3440975) (lf 7969930297422576746566) (lf 13624369291)) (node (lf 26941055131661) (lf 864776894657429532) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858300559) (lf 138552827412566) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 93468420816916) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 64324987412501) (lf 8855301938875533361192) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007239381) (lf 11946156082) (lf 134705007239381) (lf 134705007239381)) (node (lf 141303956054201) (lf 9002857875967457067046) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698127515) (lf 9297915697060171284496) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648923) (lf 1117024657037197356) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567320846287716380) (lf 1099000919389798492) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 974959) (lf 13556596784) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 129754989428796) (lf 9463472261)) (node (lf 1867944) (lf 116553870049304) (lf 1867944) (lf 1867944)) (node (lf 1035941177349128326) (lf 105565599039546) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091621) (lf 8707628891700623392780) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537279629) (lf 3244381) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971407) (lf 1134992876326256668) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965201) (lf 9127583752) (lf 7583965201) (lf 7583965201)) (node (lf 112434676557187077582389332) (lf 7969795161945964691476) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 29139004465171) (lf 426019) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957911) (lf 837765192095219756) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1062972119954849848) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599003) (lf 972870983906361386) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 7822203192758487072784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 7822284274044454305838) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 7969660047360073564168) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 990910671452045360) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3375413) (lf 9003002003250161090620) (lf 11208417415)) (node (lf 819750800968704134) (lf 131948911951896) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1663051) (lf 9150539929242110165056) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7674674273965792755724) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3260781) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688721) (lf 9298113862040845713436) (lf 62125695688721) (lf 62125695688721)) (node (lf 102158438020456222074355730) (lf 1099000914021089292) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 8707709960891962720276) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747780) (lf 1117024657037197347) (lf 116558702747780) (lf 116558702747780)) (node (lf 35737953558569) (lf 864791188308672556) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882073) (lf 14966931530) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658288700) (lf 114360618450986) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730829) (lf 7084387473004291375120) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 138550143057966) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315726437) (lf 97865662087176) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 7969840214434912895026) (lf 3162371) (lf 3162371)))) (node (node (node (lf 756683911430455428) (lf 3440961) (lf 134154378182736) (lf 756683911430455428)) (node (lf 11342766217) (lf 14362001432) (lf 11342766217) (lf 11342766217)) (node (lf 14832722061) (lf 131955220676686) (lf 14832722061) (lf 14832722061)) (node (lf 111225898279995991730552880) (lf 129751768203276) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 63225878470707) (lf 7084333443002902364200) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133264076883) (lf 12819185706) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528440393833) (lf 9002983966861419020308) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 48932092846089) (lf 6862891436130552741904) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288719529) (lf 1116998268757737516) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357961242) (lf 16376127604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 1098976173398310960) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614215221262) (lf 8855401004873196158992) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 963875879145439284) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 108860778528776) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 7674692312553558081592) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 8707854095871248138296) (lf 1138821)) (node (lf 2214797329) (lf 819747494782369816) (lf 2214797329) (lf 2214797329)) (node (lf 680003) (lf 9298023804341949300790) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 7674512144379207122956) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740152582149) (lf 3293521) (lf 8707836094666878156880) (lf 24740152582149)) (node (lf 59926403964941) (lf 1116978477548273692) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717255) (lf 136354072559706) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 828743699055116308) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 13087408144) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 116559507521576) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098999269854716114) (lf 97863514972210) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1121531563521802424) (lf 118758396592166) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698111115) (lf 837748699420786704) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393243) (lf 864786790262145070) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353243) (lf 6124949611188743929864) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 14764703792) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1155205) (lf 3359023) (lf 8117477222917199183932) (lf 1155205)) (node (lf 1368103) (lf 138546786959384) (lf 1368103) (lf 1368103)) (node (lf 7047094343) (lf 113262180548666) (lf 7047094343) (lf 7047094343)) (node (lf 1135039063399416036) (lf 9395634188) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140973579) (lf 3162467) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664260750) (lf 7084387479601361141788) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132505178595473) (lf 1004418174752014344) (lf 132505178595473) (lf 132505178595473)) (node (lf 136905641320661) (lf 101165002326036) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46732801155093) (lf 13087752250) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 11677319212) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1004413780195098684) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 1098971775351783466) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186389) (lf 9150368766067990708240) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860085) (lf 9150449847353957941294) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 6789149491433807593480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 120953259130928) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1122313) (lf 3408183) (lf 115462009143366) (lf 1122313)) (node (lf 1035927981531652230) (lf 12214255640) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175328519691862294538) (lf 119859653066816) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 8707691942095406694412) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737416605713) (lf 136349911810076) (lf 35737416605713) (lf 35737416605713)) (node (lf 133605361361107) (lf 12819005460) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 115458653700116) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 783705503086870544) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 1116992771199516716) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901657) (lf 14093639762) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245789) (lf 129753781469226) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615939724) (lf 7822284257551779889168) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 864791188308672564) (lf 139100906021021) (lf 139100906021021)) (node (lf 1941733) (lf 101164197019656) (lf 1941733) (lf 1941733)) (node (lf 3227907) (lf 108863597101106) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92368641532036) (lf 3547567) (lf 129756465823826) (lf 92368641532036)) (node (lf 1400875) (lf 16912449560) (lf 1400875) (lf 1400875)) (node (lf 15906513037) (lf 9298239990318203011150) (lf 15906513037) (lf 15906513037)) (node (lf 1153054011731837136) (lf 972854492306014220) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114908697059465) (lf 3187075) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213631667) (lf 819747494782468136) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995624981) (lf 122607894986800) (lf 51132995624981) (lf 51132995624981)) (node (lf 66527500640313) (lf 1062930883168501780) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252196339615170568) (lf 85771570872336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565532897448) (lf 1135020364117164076) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956933029675210) (lf 1099000917913403462) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131196) (lf 972878680487821360) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564833) (lf 131951059927056) (lf 1564833) (lf 1564833)) (node (lf 1581121) (lf 1135012667535654964) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 120955406614536) (lf 7584161833) (lf 7584161833)) (node (lf 3522833) (lf 9002857885863061717048) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 9003074058645175894072) (lf 1204359)) (node (lf 12953329821) (lf 11274616856) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 117659958689846) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 9002677717688710758412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997286160605194) (lf 3293523) (lf 1098997064119681112) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 7822203199355556839452) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 138554572243056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 972858889278455828) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 548908) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950966136852) (lf 119858042454056) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1098999269653364884) (lf 12348809272) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615707) (lf 134151559610406) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069845) (lf 9664036880) (lf 51129237069845) (lf 51129237069845)) (node (lf 7010609527555859234970) (lf 1135002771930906670) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832803997) (lf 76974940848136) (lf 14832803997) (lf 14832803997)) (node (lf 2056439) (lf 936857579513495600) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3522863) (lf 9002947960054632546364) (lf 4764803079)) (node (lf 100617059377319) (lf 11677319192) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047012361) (lf 119859250413626) (lf 7047012361) (lf 7047012361)) (node (lf 7584210991) (lf 76972793659404) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723147) (lf 3309923) (lf 5301723147) (lf 5301723147)) (node (lf 35737416622125) (lf 7822284264148849655836) (lf 35737416622125) (lf 35737416622125)) (node (lf 50033618231379) (lf 12818939916) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205973) (lf 828743702276407316) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 83418980840616371454885892) (lf 14228676692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 100059182432300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 103361073111100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 101166478721066) (lf 2072701) (lf 2072701))) (node (node (lf 88521223348365) (lf 9664102416) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221977645) (lf 8855392014166615818286) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876163) (lf 9002758780282980319240) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 134148204068912) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1677795333) (lf 3359035) (lf 129755660517446) (lf 1677795333)) (node (lf 57727649128487) (lf 954868679756480536) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893197963) (lf 138551351017536) (lf 13893197963) (lf 13893197963)) (node (lf 70926084186161) (lf 846753702739410956) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 26939175837705) (lf 3482023) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446953) (lf 92362466754600) (lf 62126769446953) (lf 62126769446953)) (node (lf 120410953375891) (lf 1004423673115541524) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 129752305074196) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 954842291477086224) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023605) (lf 12482723884) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354006221012) (lf 14764728412) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067049149) (lf 1062942977796407338) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270359) (lf 9150449830861283524624) (lf 270359) (lf 270359)) (node (lf 1135012671898730652) (lf 1116992771199516724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 103363220307976) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 11946229810) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5033517067) (lf 3490121) (lf 129756868477016) (lf 5033517067)) (node (lf 102816082649227) (lf 6420223628153316507676) (lf 102816082649227) (lf 102816082649227)) (node (lf 129756332376204) (lf 131955623329876) (lf 129756332376204) (lf 129756332376204)) (node (lf 140753663541456) (lf 1062926485121990668) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114909770817673) (lf 3391869) (lf 114909770817673) (lf 114909770817673)) (node (lf 133053122240658) (lf 11274715176) (lf 133053122240658) (lf 133053122240658)) (node (lf 64327403610133) (lf 778288) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445145505848) (lf 11140464678) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946378259) (lf 6420223621556246741008) (lf 1946378259) (lf 1946378259)) (node (lf 136352328261800) (lf 1135023662652096556) (lf 136352328261800) (lf 136352328261800)) (node (lf 9224371956382669815962) (lf 1099000918181838922) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872510601273245884) (lf 12616958000) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564827) (lf 9298239956233342550032) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288176160) (lf 1135023662652096564) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742795) (lf 7969930263337716285448) (lf 7315742795) (lf 7315742795)) (node (lf 3408153) (lf 118759604551736) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1089541) (lf 3375401) (lf 115461338054716) (lf 1089541)) (node (lf 352291) (lf 95660598984728) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 138550679928886) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788191944845590572) (lf 6936741460621285212172) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731940491) (lf 3539287) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943850287122137102) (lf 864776894657495068) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 105015709261880) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 1098959680723877908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 107214061076526) (lf 14161436819) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 9150666016837537234984) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215052822) (lf 972882535221231672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 828755793683021866) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 783705503489703952) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 9150404811357684154414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 8707493781512778776584) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 1062963868517138480) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 8707836083671761879100) (lf 11208302727)) (node (lf 127005875314855) (lf 105557411659800) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047159817) (lf 138550948364346) (lf 7047159817) (lf 7047159817)) (node (lf 16175194319) (lf 801717706465624076) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3260777) (lf 9731956871) (lf 9731956871)) (node (lf 26941189333009) (lf 9298023790048298139676) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438020456222141603906) (lf 1004417075508805644) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863572) (lf 7674692292762348781588) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 954848892909928580) (lf 14631329882) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558581) (lf 116553870114860) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882133) (lf 13288333382) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329366077) (lf 103365502009386) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719763613) (lf 100065222246416) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311917) (lf 119858445107246) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 9127198728) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 8707691962986127622194) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2751668233) (lf 3506491) (lf 129755928952906) (lf 2751668233)) (node (lf 57727649128457) (lf 1135012667535654936) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832771275) (lf 116562057658446) (lf 14832771275) (lf 14832771275)) (node (lf 111225898279995991999184976) (lf 115458116829196) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44533509398537) (lf 3309941) (lf 44533509398537) (lf 44533509398537)) (node (lf 91882494582086001678942224) (lf 11274649640) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8929188018558074372242) (lf 11140849702) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 936830093333495828) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 6198808649475800924176) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953443865) (lf 927847081589604396) (lf 35737953443865) (lf 35737953443865)) (node (lf 1794139) (lf 1826920) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 11945787440) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221199) (lf 8855391997673941401616) (lf 221199) (lf 221199)) (node (lf 532543) (lf 12482723892) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 8117414143935113560072) (lf 16577781959) (lf 16577781959)) (node (lf 3195149) (lf 972875383026942002) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13624254603) (lf 3244363) (lf 134155183489116) (lf 13624254603)) (node (lf 128654538793098) (lf 92369446043676) (lf 128654538793098) (lf 128654538793098)) (node (lf 100949364644900102929465358) (lf 9298239993616737894484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 747678908983590932) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233932) (lf 3359103) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339638579221) (lf 9150404808059149271080) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530389) (lf 6980100144) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775325369) (lf 801732000116785190) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590957988797898440714) (lf 7822176171160722800656) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665770) (lf 1135026961187029036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 1062972121699680338) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 103361072824368) (lf 1056863) (lf 1056863))) (node (node (lf 1826967) (lf 85765396856856) (lf 1826967) (lf 1826967)) (node (lf 141300197728417) (lf 16643981364) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040960235) (lf 9002983960264349253640) (lf 16040960235) (lf 16040960235)) (node (lf 3522841) (lf 134152767569976) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155659) (lf 3490077) (lf 972878681561825336) (lf 155659)) (node (lf 2214830105) (lf 1116978477548142616) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231119008) (lf 105565330604086) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 6789068428839538032652) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3490127) (lf 8707836089169320017990) (lf 13624500363)) (node (lf 59926672416811) (lf 954848888547016732) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405666967751) (lf 9150666042126304673878) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662515) (lf 7969759133148945661972) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286613) (lf 9150449844055423057960) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510599237781) (lf 14966734898) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153058410315284696) (lf 108862791794726) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627475) (lf 783705503087034384) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393267) (lf 1135039055815114796) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853205) (lf 129749620686943) (lf 14832853205) (lf 14832853205)) (node (lf 974943) (lf 13959299120) (lf 974943) (lf 974943)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 134153036005436) (lf 10000343173)) (node (lf 15302197380) (lf 360472) (lf 15302197380) (lf 15302197380)) (node (lf 1035945575395639430) (lf 8855301948771138011194) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 801717702841729036) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246853) (lf 3277149) (lf 10537246853) (lf 10537246853)) (node (lf 131403384938639) (lf 7084369465202851627036) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884099088) (lf 14966390792) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 112434528969722038816768052) (lf 8117369114535909539860) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29139004497941) (lf 548916) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669491) (lf 864786790262095916) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 12819333180) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 990885382684278826) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663780156267462668) (lf 7895990169053459496976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 7896071250339426730030) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 8117233999950018412552) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 118754235842608) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 1062952873401057340) (lf 13355901063)) (node (lf 1035927981531660455) (lf 136347495333912) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12175328519692063694914) (lf 9298113881832055013440) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911023) (lf 7969822179145682452492) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3309933) (lf 11745222791) (lf 11745222791)) (node (lf 35737416605737) (lf 117658213859356) (lf 35737416605737) (lf 35737416605737)) (node (lf 120410953392339) (lf 122605479002132) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 9002857866071852417044) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 702640708586242064) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 954863182198259756) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901717) (lf 13959422032) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 118758665027626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6936696433977169445004) (lf 102264245534736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570745373) (lf 9150666020136072118318) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 801715507442368520) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 8117414167024857743410) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79174032212100) (lf 3473729) (lf 118761349382226) (lf 79174032212100)) (node (lf 101716168335497) (lf 14630469656) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906463885) (lf 136353267253326) (lf 15906463885) (lf 15906463885)) (node (lf 111225898279994892218925104) (lf 134149814779916) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 92487031301390908245950482) (lf 7822203205952626606120) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610195) (lf 11409285162) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306077785) (lf 990873288862040084) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84626873552489231146975240) (lf 7084252365015470014480) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184567) (lf 1135012667535654956) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439179) (lf 16375513183) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 846777889042399280) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319067) (lf 119856431841296) (lf 1319067) (lf 1319067)) (node (lf 1564859) (lf 12885426228) (lf 1564859) (lf 1564859)) (node (lf 7584161895) (lf 114358336749576) (lf 7584161895) (lf 7584161895)) (node (lf 3440913) (lf 7969840217733447778360) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 9003002001051137835064) (lf 1204357)) (node (lf 4362346521) (lf 864783491727163416) (lf 4362346521) (lf 4362346521)) (node (lf 1630403) (lf 113261912113206) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 7969660049559096819724) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957921293) (lf 3162451) (lf 1098992666073170000) (lf 24740957921293)) (node (lf 33538393350157) (lf 1134992876326191132) (lf 33538393350157) (lf 33538393350157)) (node (lf 113813078204559) (lf 138553095848026) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 846758097833033748) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 878297595318222876) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172608782356) (lf 8855392010868080934952) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 990910679573217428) (lf 1098976173398679602) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153058410315055288) (lf 120957419880486) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698373275) (lf 864770297587662864) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 954858784151732270) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 6272523563778688778248) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 852016) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1220741) (lf 3408175) (lf 8117504244514963456060) (lf 1220741)) (node (lf 56628540203047) (lf 95661001654296) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436399625) (lf 116560715481146) (lf 5436399625) (lf 5436399625)) (node (lf 1957999) (lf 936825693676109836) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3195235) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664227982) (lf 102265050841116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948497) (lf 1004384090159480844) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 7674674278363839266836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801187861) (lf 13087801408) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 1080959575597105196) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 1004418178241675324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 6936777505910978658346) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 819734300642934800) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064438813) (lf 9298023799943902789678) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 6936723444023752441864) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 1062970465587003440) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13745036271623) (lf 3424567) (lf 118760544075846) (lf 13745036271623)) (node (lf 1384489) (lf 1080963973643681816) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 8855419045659984740416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084186217) (lf 9002839847275296391180) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 138548935098396) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410819158163) (lf 9932890132) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130803) (lf 118757188632596) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 79168327057424) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 1135007169977434156) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043093) (lf 14966997074) (lf 136903762043093) (lf 136903762043093)) (node (lf 139105067245757) (lf 134151828045866) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414155484147122316) (lf 7896071233846752313360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 954863182198259764) (lf 139101174472861) (lf 139101174472861)) (node (lf 2007269) (lf 7969822176946659196936) (lf 2007269) (lf 2007269)) (node (lf 3260675) (lf 111062620389426) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2885787659) (lf 3162439) (lf 134154512400466) (lf 2885787659)) (node (lf 32438747504683) (lf 1117024657037197336) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906611341) (lf 117661971955796) (lf 15906611341) (lf 15906611341)) (node (lf 140753663541484) (lf 8707836057283482812428) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 88520417976457) (lf 3219847) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213598867) (lf 864783491727261736) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 122608163455024) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943288) (lf 1098959680724336660) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252200188107210760) (lf 8855139796094808195088) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136352328261814) (lf 14227767340) (lf 136352328261814) (lf 136352328261814)) (node (lf 8191345281055680184474) (lf 1004418179181199434) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 101162049536048) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826977) (lf 136349106503696) (lf 1826977) (lf 1826977)) (node (lf 35738222010417) (lf 13825065012) (lf 35738222010417) (lf 35738222010417)) (node (lf 8121032745) (lf 9127657480) (lf 8121032745) (lf 8121032745)) (node (lf 3178773) (lf 108863999754296) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 108864268189756) (lf 1204363)) (node (lf 12953329809) (lf 1080956277062172696) (lf 12953329809) (lf 12953329809)) (node (lf 5839118407) (lf 119858981978166) (lf 5839118407) (lf 5839118407)) (node (lf 68726792429613) (lf 747674510937079820) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9887652997285959254020) (lf 3359063) (lf 1098999263142936668) (lf 9887652997285959254020)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 138555109113976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306159669) (lf 990873288056373268) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161207443) (lf 1597484) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 131952670539816) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716052) (lf 14966784056) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 8389615675) (lf 1062940778773151782) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025421) (lf 1080943082922672144) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029098) (lf 7084369475098456277038) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053717661) (lf 7969624018563054534664) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056431) (lf 972886377069330480) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3178801) (lf 8117513251714218213436) (lf 4765048839)) (node (lf 96218610196615) (lf 1080959575597105176) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047159889) (lf 9150566947541339553850) (lf 7047159889) (lf 7047159889)) (node (lf 7449731119) (lf 1062926485121531916) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 3342691) (lf 5301723143) (lf 5301723143)) (node (lf 26941189365777) (lf 105563585773596) (lf 26941189365777) (lf 26941189365777)) (node (lf 63228026200147) (lf 9396019212) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664461525) (lf 8707691946493453205524) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525670547) (lf 1080980466318344227) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 102258474123308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1062972120223285308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 7969822195638356869162) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914654638229) (lf 1080943082922737680) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977629) (lf 9150539919346505515054) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 6789167505832317108232) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 1099008059235991600) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 22541666230281) (lf 3391803) (lf 134153707094086) (lf 22541666230281)) (node (lf 57728185999399) (lf 12885426200) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772377291) (lf 9150666030031676768320) (lf 15772377291) (lf 15772377291)) (node (lf 62129722499121) (lf 8707709956493916209164) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44531361882121) (lf 3539313) (lf 44531361882121) (lf 44531361882121)) (node (lf 62125695639569) (lf 864783491727196200) (lf 62125695639569) (lf 62125695639569)) (node (lf 133605092909203) (lf 1062972117538930708) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 134150351650836) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 9663873040) (lf 14429905047) (lf 14429905047)) (node (lf 31339638497305) (lf 1080966172666970156) (lf 31339638497305) (lf 31339638497305)) (node (lf 136354006221012) (lf 14967079004) (lf 136354006221012) (lf 136354006221012)) (node (lf 141304224719085) (lf 1098971775352242218) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270351) (lf 9298023783451228373008) (lf 270351) (lf 270351)) (node (lf 1135012671898730652) (lf 1135007169977434164) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 7305757404690416893960) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 129754318340146) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597722763) (lf 3539273) (lf 134154915053656) (lf 9597722763)) (node (lf 129205167055019) (lf 756690502795198492) (lf 129205167055019) (lf 129205167055019)) (node (lf 129757137682572) (lf 136353669906516) (lf 129757137682572) (lf 129757137682572)) (node (lf 140753663525072) (lf 1098955282677825548) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 720655664502898824) (lf 3416479) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133053390676114) (lf 1080956277062271016) (lf 133053390676114) (lf 133053390676114)) (node (lf 64327672045589) (lf 1826864) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955257345633878072) (lf 891803990382477350) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959660571) (lf 756683905725431824) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 14362001452) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1004418179583852624) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 936852081955274800) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 9298275985030361579536) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268019740704) (lf 14362001460) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742763) (lf 936823496263729160) (lf 7315742763) (lf 7315742763)) (node (lf 3424537) (lf 120958627840056) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 872488965) (lf 3424553) (lf 118759872987196) (lf 872488965)) (node (lf 417827) (lf 3490021400) (lf 417827) (lf 417827)) (node (lf 127008023044231) (lf 9150666024534118629430) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091627) (lf 93467883945996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246859) (lf 3359067) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943849737030778894) (lf 954848888547082268) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583965263) (lf 122604673695752) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 6789203541226405904404) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 11677319203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 9298239969427482083368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1004421476508172344) (lf 119311441748167) (lf 119311441748167)) (node (lf 114248065300118170422165562) (lf 846770192460939306) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 51131384569869) (lf 6715398548333900709904) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 7084387489496965791790) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 666607514862911496) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 1098992666072973360) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3195187) (lf 9002983988851651575868) (lf 13355786375)) (node (lf 100617059360903) (lf 116553870114840) (lf 100617059360903) (lf 100617059360903)) (node (lf 1477229061658427400) (lf 113262583201856) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 16175194287) (lf 8707664920497642422284) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 3309929) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688745) (lf 113260167282716) (lf 62125695688745) (lf 62125695688745)) (node (lf 102157552558725185994768402) (lf 1004423672578670604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117027414004498644) (lf 7969840197942238478356) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558702747794) (lf 16107724912) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339772813353) (lf 426028) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603545) (lf 14966898758) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727329235005) (lf 8117414162626811232298) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386137229) (lf 8855256889685120040976) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311901) (lf 9298140893534214635566) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 972852292208689160) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 9002839868166017318962) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 118761215164496) (lf 79790579942186610048679940)) (node (lf 10920724719606218145800) (lf 13825064984) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15906513099) (lf 9298113889528636407886) (lf 15906513099) (lf 15906513099)) (node (lf 111225898279995991999184944) (lf 118756651761676) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 1080956277062205480) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 14966636582) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 8707800032884510294036) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 702640709660016656) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023593) (lf 954868679756480556) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398278219) (lf 15839256684) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653501) (lf 936846584397054000) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778267) (lf 9150539902853831098384) (lf 778267) (lf 778267)) (node (lf 516155) (lf 1080966172666970164) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 846751503716155400) (lf 16577781927) (lf 16577781927)) (node (lf 3260685) (lf 1062947375842918450) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11476787339) (lf 3260747) (lf 15838576744) (lf 11476787339)) (node (lf 128655344099466) (lf 8855193845887406506012) (lf 128655344099466) (lf 128655344099466)) (node (lf 100949364644900102929432590) (lf 119861129461846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 765693303735009300) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155233928) (lf 3383707) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325255864371) (lf 102265856147496) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206611) (lf 129749620613168) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283609) (lf 828753597881057318) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537361555) (lf 92368640737296) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 16107044908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 1099000918718709842) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 1062952873400696880) (lf 1007735) (lf 1007735))) (node (node (lf 1564815) (lf 819740897712504856) (lf 1564815) (lf 1564815)) (node (lf 869299194305118368) (lf 16912449588) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846266603) (lf 1062924286098735112) (lf 16846266603) (lf 16846266603)) (node (lf 3244315) (lf 7969930289725995352120) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p37421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x465e2099196a283173c8a0514f842a453a877c5a721dd43e61f490f8a38302948a851bf81fe010412451bd91b21a9a3fbc8e70fed46ee2dc86ba903f239c40f489b9156226a427c8e7109d46e631f866e9e173c2c78a51b7842a10128dac7f111b946ce2ef8708a363187c31285c0854f1e9c1538202a35f01242f08428a35b031c061801aa3573a5c7bd81991c6546a616482cb13a5469e8d384e709ea3b328d3d06709de3b3a26ec41309b93c2e78584ef1cf546961f580bf21b9468e2779068a34313bc835480990da20226d3cda712e60b3c4c04da7859a0b6456f4da18e4e0e5a29ec54b0a7a29926ccc63b0c721702472c8e711c9362e6c58d99141e0d245064d9986c20d3c57d4d8b86c60d341af8a4a989f310c62584b5189d30a66148d99033a067c6c54d999b4e06646cc4c299b42364c0cd8ddc89d33b5c83b84e920dd302e3c687950ed5137634884dc94b7302c52d4ab398522aec55983a31519137608e84dca33f104430685c0985330a45b283a516b146765358b1900ae27ba1ccc3e707310196014803d00c920ae42f882a9817302c1ae834715f9302e583834b1815296e5288a19068a296a8cdc11309bd466601e824aa32f16942d384d8a32b177c2ed87a685cf087c1735193858a2eb2614c3af077630a28c8c413022613728c7c727073144963dc9124a31b1eec201518b8826137214ec0b10539462610983cd0b3246121cdc3e70735461e1f38727073546160c181cca3071834043827e9caf1eac34f8744855f0fac1574e3787ca08541ff4e1d8b9e08aa06ec0dd22f9386670c8e251c3a0a1c72b4e25a13a0a0c7124e199c3238ac1458e36a3030aac8bfc6470c8617028bec21d00de09ca8bdd073086a413a8bccb8113de023c5665177a2ee05940b08e06a2ef391c0af8e0ea2eb098c19a824c9b6f116c241847881bb20943ed40d781ba36ec06b8e2881bb036406e8d9097d73a346dd81611ed92f566db8e8102c23cda523d0b5148e2fac5e6836117a92fae1a3834f17d5291e85a8a4714760d2451e5173805e04ea8b8c7950f161c3a70bc25d04a6385a8b7cdb31b8209546ff516d8f5a1d128b5cef504b23e3a8b4c3e70d061a1c1ce516787ce1a0c3438396a2cb087403a8272a2c7173c35d47f191521fc28b0c02d0445457e016822aa2bb172c3b286baa2b71d9c8acc5050d79455e2db85b90e6542ee2f090baa2ab04bc0d151538c6a0f8c16280b10535233e47a88f7119d454605f80fca29f0f3c8a6c7bb0809452e31a86150cc545263d783f2a28f085c20248bb8b9222ea8a2d1370f6e1e9a8a1c40f0b52169c214483d80ea09c2080c8ed107903ee08081eb01f54506017822881f3030407c513f823a138218fc3e1063d44f62078043019610a289dc02d044d44e62d390c1003605fc101482d91fe20b2401c8f7100544de39187210b8144d610b9133817e03fa203c3e50f7e0d9c203513187ca101a897c1dd01c5125e2d480cb092d44b639484cd0ae144ae01590d7003544a638e817b06fd449e1f3872f224b18e43d351238b4a0f9c39887a6a24300bc28b511f8d22047417a511d817e085c07b41d18d02170436886be839f073c0f381d0a21f16b4887861c8b77020c2dd85b70502061c00d511b805606fc09d47118e4e1e9a386c7110f1a1c3288cc7b90ed5445e44b88ff0fe5445639d861ca22716d42d78424a22316b4887c8c111da22b2886c6530c35442e0678066a21317d430d51078bee0a3430d51058052019a881c0a9035606d410151018712080a87fc8111181230e46f88c2a1fb06ec07780a8a1f71cf435450f98dbe055c19a50f78b660e0c17b50f58026003403350f380260034878c0f100cd04d62778109026943be36f81570a6521e643c88ed0fb543b60cd8098a1d7052c36390e982de439e37a90e58ff622ac47450e38a1204fa870c4a90ce718f433950df83d607a4157879d066d437631f82aea1b70f840a486c906421bd442588ff11c105163928570827f0514007813e80db01ec054406b80da002c03550d9865201141254677a1ae04ea338c6710f1e19da86bc10f021a080a86ac2630445434e41e88ed11b1125e3248496855b0fac15647758b52192424d47738ee61e2c3ba50d1a182080a867c5a9092d206e2e790808faf1f5c40d486f91da21e23e3c7c710dd2096476882491771cf430e48938152005c09d47d18fa2224a3e5c7cb117521c63e58870a19b21f446f88909027204c477883ea1971874864c87911da2302863c8ef102543162e6907e85530fac15450c3902623bc413481191da20423f4c8d50fd143060a88155003542fe0a9814f003510161f28404a17b1c940c28570a177012412550b98792085420243f587ba0fd285bc11105e91b0e030806300351af636185b30d7942d685a90b706b60d0c52550b7a16a302c1a08a5aa16b0d5419e835314a142ce85983b507422d52859cc2507522d82858c3a9184540d632d865720213f6e34382f49f8707a40f881cc9f773f0c7ed8fbb060640127edc30905f63f6a7e1cfc31fca0bfc81a50af83d607cc0e650ad86460dba855c5b905da0932854c7930f16060c1cc50a78222006c2df82f693430b0c16c89a0a14b429432b86511ef942967bf865b208d428e3c98791214301040228202a13f0b0c16c89aca13b0a54148828b1c31) (ReplayFast.packedGroup 6 0x2e02417c857105d23ee47d81a481bf05c490380dea5031fdc3ff527f80661754405527d858a2cc23a2c8090e8949ee01580a8a4f307cc2b95277a3c212c2939c23505560aa43ce9272a4eb08d4157927383f20cda938c37705c23d6c937c2f305e20464896526d898e43ba935c5e10092109a8a4c0cb229149a62f68260a4cf192425840f9814a03e2932c08704f9498e01390db003549860f980fea4bf1fdc43283f6a4bb1834867525b8bba109a8f4c72523d149660888140a4af16c42de86bea4ab16c413e5253805243f62e6822a91df18543d690fd11dd49462d8915ea49f165435e524d83d61012925c23f05d6006a8a3c7c1228d49260bf81810d85491e0509138a48b05fc0c0801aa48705240b7514d842e4532920c32d05e923364668662a24b17b402d9124a47f481c072523d8306461a91dc7850cc548e60bf8137039523263c687950ee1187630e87e3119148de36b87a6a46b18dc23e52338d161e9a918c215245f1f04202522d8c6e0a6a915c773245300bc70e5227805e08aa912d1c508ed488e01f8066a4431e5c1cd521f8c0609ea90ec26901f548663d79218a4371f0433a521987ea1d1c46d8862a42f08d419b81f921b9485644c851ca427016407246678156077433352118e4a483e0c291e8a41b029c09c81c8a4170cdc52351db8f6a476a904c2a9055e190c13f52078fee1f9a902c82d0fc9480e1f9918102dd480685f8336a3ff02e423f51fd8e6215d28fdc5b305e947e6395818705de0e728edd1db237a198a8fbc8050fee05aa47dc7471013202447d51f5807a09228f9c27d073944be89781a4a3e3052c0b751efa35205a28f6c5cd044947ae0c28572a3d311442b951e788aa02228f2c451092d45d638b88ef0c6a09bc466882d10aa45d414d51e3814a03f28f0c45123bf063c3988572a3bb04a40d1477b8f3a14d2333c38104da0ab2330c6670ef619828edc20b23b31ed41fa51d78fd621a28eac0bf0559474e0148228a3a3111423b51cf8c561adc3b550e18c5243828e6c0bf2295472e3158224a393234c33251c78e4a15ca8dec86b11ad46a640187f4a3031fec434517583ba0e022b2c4b50ac938d671a80e4a29718fc15651498c920ab2411c82311ad44960728e350cc944562e78224a207223c8de50fd919e1d1a876c0a5039120ae415880ca1d7141c09f50df842a44c286dc0390076080a405c7d310153ca60f288b49c6b1fb446b4e25919616b26dbc0290445362e71a8fb3051a3ca252dc63f0555241e08e869105ed241600580150285240e3fb816e854f0fac15349018056440a47fc4111b6d23f68ba824891ef0fac8c048f58a8a43aa274d1a709d123c61478e2491df1eb48a548ed804643b2473c34f21b5237e2e4911491ab0b1c8d448ab8e46449214ec3e3053922a66c58a5a87bb0f748a4483d8bf620f2443c1ed21bd21b601290fc87ef0f741fb429b87c60a6a139c21d04e509c610e8270889f102c227432187c20c82119c21b046508c610d82308897102c225431d87c20c721bec3df06f90a7e1f1829e85d3087c17443f387ba0fca1f8c3dd07e1130620684c08833102420c44bd881a12f2262c40d098912fe20684be88fb168c23e486b90da21aa429c86d10a520d64368834904721b441147fd90da1ff23f6c86d0fd9079645581e4900f22ac40348759156221a3f5c8ab0fd5217e45588748ff722ac3fd400990be00223f1c85f0fc5210e42f88428fa722a43e9488d915222323f0c8a90fc12256454889491a72354469484991ce212244cc8e7113121ce473887291b723dc47a485791ee215a423c8f7108d22c647f88b08fab23fc3ea489f91fe227a44bc8ff112d220e47f888290ab23fc42a484b91fe212a465c8cb11b5229e46588a68e3f237c38f417d91be05f2452c8df114921f646f887c9077237c41d488b91de222a41cc8ef1071203e476880e8f8b23b43e2488f91da223a3c4c9070f1122de4808788916b24143c448b392061e22458c8fd0f111c7e478871e8b5b22cc2d648af916216b2456c8af0b59203e45685ac901b22dc2d6480b916a16b20f2c80f03c91ffe40681e48fab202c0f2417d8ffe05f2004c7d500111f4e3e980088f9f1f3c00447cd8f9a00223e4c7c900111f163e28008a38b116c240847886f70f7c1bd437f87be0dfa1c0c3df070115962cf85648a37168428d451d8b42147223fc5a308fd11262058448889b102c22644478816111a261c40d098536861f38da0828b16940a2406584ca01928c6c3e52319463e1f3918ea31302948c4519b8826466a8b2c5fb22c9470e10b9150a27f1a4489f5113807e444a894c3df225144b62d2912ca1bb0fac86e50bd8b2242f286ac02f21a90aae1f582aa85630fac158449b8b52126a2b6c5a50ad9116e208845a892b16a424a44938b52124a24cc5a909310cce1f48332866f0fa419b433987d20ce226cc41309b10e761f3839c872f0f9c1cb439587ce0e52270c41309c1136e20984da884f103c21345378b4e14da29ac5a70a6914ce2d3853286630fa4198433587d20cd285cc3e7217110a62078428884b103c2124421881e1082211c40f0845137e20984de8a5f169c29745318b4e14c2200c3e50801100e1f2840287ff0f941ff45758b4a15d22b8c5a50ae115be2d2856e8ae716942b951af881e46ba89dc5cd2275)) (q (ReplayFast.packedGroup 6 0x4be62e2910ca5ef1a1c17952f58b9a457a979c06f012d4bc600b8140a5df1c0c1b752ed80f609e2172c2e5101d4bae28f9190a5d319fc08584c0a5cf044c0a052e58cfa1a9a971d2e3068a0d2c51e52e394160d1c57752e18052173c114424587d20fac01e8244a5bf0ee41ee52dd87be1c5c45848619096218226bc5b9084a135c29b52db8f7a19ba919c68f24654b6635786b722fd4b5e0f590cea46b02e491a45ad8fa216b296ac78d0f3a19ba969c0a504260732968c18f0e6215c2967c0bb017a006a966d1d707ed4b2e36e8338a593085c963c36b257d4b1615792090f1e42e2961c3c707662d5a42cc84f10b14b0642b88b6a57f1efc898512b80f644aa95ec57d0af631e295dc4ab08494ae61a781490d920c8295bd2b720221bac84d52b78dce1bb480a52b5a56629ac2a08a64a567150c2a68c82a5632e042a68a26a55f055c29b411b8d8e1bc208bc11b022e080a956c4c70a5d4aae10783b90f5e0d4c1f952a987ce060c101524383060e6a920c059248542ae8559240a54f1654906817f0035497613e864124b94a9624f8c66a547029407d52a1992627bc2518c66a53f19240658498a3cf060406291e6a4e30534938529d836e435a94dc07b2533180c13e523d879a48f2908c58d24214a5e0c1918ea52b1a1c35f523f8422454c3da882d10c20fda8aac1790af64552466c8b1119944be10487eb100e44ba400c5b10b9a003422d8476847f031c11f82ae81a708240938059247e05c2068c17707be082406981a101a203543ff87f702cd034e40288010fee1f540698166a527172c35d5291806608ca947c649251d4a360fc8338a51701640b752858b66457a941c60b04fd49de093820703451d1e38a8746a4df1fec4284889a3ee06a212fc88904be314a91dc02700cd46760a78330a30b0aa413a90bea2eb436c033512985d646b20bfc17f026e072212fc25f13dd23be170912884bf097c47783c90e6a1af45fe8c9318ee1a8c9418f809ecb05348c248ef84be23bc39a86bd17fa324c5c082d114d645d463b8c3b18361a8c09682e11eca30dc74e517597fa2e0453582d10e6a1af41b28c77233a1a8c0968dc31d3a009c1114c3782220bc2618c1570a6923be89883ff0e6a1af45fe8c9311de48ec9418a6b18ee306c35183411ee523be3c5926f17021854535927711de30c4351812d1f6e3e7c7d88e9d08be15e40d68573191930c66189175176d23be2bb858f186e23bc5e1527798ee30ec351812d0e2e3a740e1928ca4df0b141688b30a4774a2490a928514d5485616b82d115c146162d083df0d9a0b84851c31f1f3b214c3c4485b89c2145212fc25f13dd20be1578237047e0dc212fc5951926250412f83c9030642e48c29283241a072c3c5878f013e04dc1cd8b81003618548518f7f0c0609f4333d1ad055d097e93b833b0f5a30ec38b8b810c2a199c5c08b1905a230ec535919d041a4a540b981f3030220bc5e1928b04bd199e5c082d118760cec2ca83e517fa0d945358c1b05c2052442d8c8d24de3d8c7ce81850ccd3e765c08c3b178609bc90f8f1a8ccf16549068b8105a2250494586672521216e5c082d1187605ec894882f10b2216c5e1884f11a64a2c91d831e9043485426387950ae1207620984110add199e0c28595026e133c94981c91f3a15ba12fd209045a097c410881d103e1fac42a88d101ca198c3178666a52b16549068222a52706142ca8137099e0724230856ea52316948d6820325221e5c32191e5003609fc02282a8a5230ab41579183046e15bc2638158a4ef16541ff913107922e0461d82d10e2e4a348ba8bc324ee29aa947c0cb055d49de1ff83c9250a4a2493b528d98762e0424e84a32516319c5e18f29105e05ec646528597fa4a1458c527798762ff493b8c1aa5171274251920718cd20be1379153105e0e027cec4671f394a161ab80571b6e36ea93bc59506820b847ac82f105e6447c09b86870a2949c6366831ea42b131c2b7853308b24302903c49723064522444cacd13de324c4448c52a3cb11640c68572a3c3009c03391a9802a04ea794c4512515222639a8bfd11121af479451798d4604bc77551258d4615247724f2998ee15fc9424e2fa352068247dd2151109222644488fb0aee15f4646927711f615f4646857711121eb461d871709622ff41048c3b02ee4a0c24e84511c5e2f0c0588635224a2c648bc8f2907fe0d949388c1aa2f30824898833b06ca29ac60d812700b20524072920702cd3ca661d83df0f1a1e2c1fd85730ada07c40c484cd098e0bdc64183350b42306c0a686cd1e5138be228914901961924157849b0092178421384c70ada15bc396818d04fd23ee444928311f645e45c08e330c2a11b47d748fb8b0e32340bc871511f62e02444ce2f0afa15dc1048c8d23ca47849418731031e319c2b984a3016618cc222847d111245e43f680e2a3cb38bc2be8c8d04121cd45fe8c3b02ee1c5c25291e518ce02cc9478c1b251a0b5c1628b1925122f0a947c5a307be0b841bf885d03ca052453551e58e6a47945e182c5251b0f647bb528b8f161e3c2b98f9b83e6433a717c4a525063e6c8bc8b811c5e18542378f9c986f1c5c38a8c36a5130d9489892878f1a1e3c93a48fb8f5a082430a808f11f5069640481a4a50b4a0c63b86a31f6245e45c08e390c2a11bc7db528385a2) (q (ReplayFast.packedGroup 6 0x2efe0f78791226232543298d891a4a1ba45c482cf18b5251686a92270b664fa46ab82010f460abc2d28cf7128a3254329865b198627a42308d7893d335cc2af8d7c928b2df464882b9177d186e66a893719ae186c66c873b0f321e443b58cd71aba1e8c3c88cc70cde194c64a461b80064ed46574003926e000c66844b789fe465a001cd5d1ac6171400193c3096e4fb430d93c327da1e640fb8d4f0cf619fc6b48d07277e0e6c9f0461b99d24fac6a7821d051a17dc206861b08ba352225bd3c3096e33a225dc73b0d4912de25b8d5d275235b46a944b7851a08746ae85c527864f3c4a289e91a9e103425d88c1096e33da4f4cd5d0baa174c9148ce2928b17dc146821d0b8a353c9f58d57081a1cec33d910e901f1a8463e450b853220ea25dc5f7104a203c9bc867f0cf60ddc68393e11ad112e631483da896f358c67485f722190016088813a80074f7466884b9271235743d187910cde4fb46b18d4f0b8a001400080030b4e351467b93eb0bea194c149910d118221bc407844d0cf612ec25b8d690a1631c225cc4b91ac624de9c48cd0897333449ee8d5d0f461e44308866f128a12e42858d6889734fb44f48937097224ee3298cf6926f17d42e285a919f60a4c88688c70fc24df406780d9096235da25cc02f0972387468044b98bea01c420585c50b4e1694149910d1182231c461886f0fc211349be809701aa064c2cd8735097224dc63884bb27d6443a25cc5c50b4e12d425c84b712761f3488780310ba217542e9914319c632a46708265228127a69f6808b04021e442d381ef0b4a35bc67c8d750ca64efc8a084051a5a313c1f78d1b04d203dc65580d513d125169ee8cd1128a4fc46a293ed0bea01c420587a30f2218443378d5d0b8a169c6a793eb19ee19ec329910d118221bc407844d126e12d449d53f1928a33449ee8293052a33bc0e193f0928b4fd44a2829319ed4fd62fa8d44928b35143cf86950f224f7466885070e0e1e8c308866f1aba4fb420585c51a9e4fac6a98cf70cf61b9c88686531182251440753f38baa00cc12c823093d327744f484b513c94efe0e185a50a164efa9f8c13f19a14fbe301827ea7db14049c553dda7ba3342940d28102d14fae2d385a90baa174c9b1ccdf235e34fa3e7c40b26c6042c3e74d6d886234fa671c5a70b52338c8d78d6ca7d3169c2d2938ea7cf169c2ac53e58c0618b29b1c55f26c54f8e0078e1ca7bb4e249ee53e18d0e4f7e08882f6a7bb022c23b53db84d2474a9ecc5cf27af00a411547cf8fa21f3a9eac7cd10fa1fc29e9c3db258e15629e8c28d25e54f3e27e938aa79b16c413f53cb8b4e16a49c353c98b720bd246fc28d11bd4f1e00988fca78b1cf45a153c38b4a16a49e0c0870c1a116a9dfc7670b354ef634382f6816f004c05440b5816a02dc3e248cb91961a929ddd3b503914ee60f781f7276f4e2497a81c8a76b173c8af53b38c064ec613f93af801a08aa9d6c38307a54eae2d385a5227d4ea62d385a50b52108421185b70026116a9d3c38307a14e9619c836ea74748a43b553a18016108a9cfca0314ce15f4536539d8b9e4e7285ad13121694e7691481ef03ee457c0e4539b8e121562916c0b924594e6631484b0a72f18a433752c1895e19d28e4d1c907ed1c7638e92c111dd4e56630849f190147268e48866a72715042a68a64a72300f4034538f822613829c5c5a70b4a4e2a9c6c11122e5465e3429196a717044c26d513f882644fa9c4c5cd244d4e1e01f8422a70b1cc40c7839aa7071ef438747118f721c429c0c0f50961428e01b82308b571b2485144c38b56130a44ad2d108b5210644a88408c37444430d537f870609fa9bec07101254dee2ad88dd0f7a1e9a87dc1850ae923762ad86d30aa51fc603885f5089504d618690fb033223743f88134a6f317dc146917ca6ef0c8c12553758e4e1db29b9c5d525214dc686387c8a6df0c8c17a536d8dbe4aba865c0710bea432c225483b84620b7441d8814a6d7153456653698f660fcc9b3d3590de14d96381915aa6c7042c33f84c2a6c3172c3604007800e0ba29afc3a716714d7638186bea6b71c0c35e535990d623aa9abc8cb1189210e174884310194d562de86b8a6a72044118535187ce0fa497b50fb89de19ec87d534f86920d8451846a78dd21a9a46fc5f711bd4d36038855f08994d2e27d870e99b70adc1668baa848b35641228cda905320a43f092f2a6930b1416c8a32a68f1a148c55345868e262a69dc3471645328e2fd882b22c9091698d8d3b048a328a9a1c34f06c22d129a0c98916420b0459c533f87ce0fa41f5931784f64c5c13c4ca3886a328a122c26504894cf642787fe827b070c09e533b82161f1299cc0f124754cde0a5811b266b43940b5533385b20b145d253318b961d8c35c52e3a5c62bb2997c6e917f94cb62de86baa6571a14089850323154ca6005801502814c9e0378092a64b18340438280a64717dc40753218bf6112a4f1c54513c54c7e2d180b903c94c764a8834912a54c6e1f483eb26331784024824ca62f16dc98ac0130499186e328861aa627147c988c03f084d4c3e0388096a61b147c2a9530b8d0a1ae2984c11d0d220be2983cc57069e3022982c3e707d64bb2981cb65068e2d32980c3e707d6487a8dac133236a1a9a97fc4af01f94bf65f482c117254bee1f383e507a5) (ReplayFast.packedGroup 6 0x1cec2fa807b0c3209f4460829710224fca62cd427102a369c3cb878f0b9e1db4812828f15a239942358f1295a32b441e183bd078e2a8c8db8be895a330041e083b515a246dc62c4f13a04a0a0c3cb878f0b9e1db411085b1059e0b4483d90831e9a1cfc03d91f31e2626e45f680f308093c4e2da85b30f4a1e8c181830d1fae3b541c790b702220d94192801b02764fd44eb48c38c92500240acda7102a230c3298daf8f2e1e3c2e7876d286d230e4618daf10293c16255864a9b5f16c42d787970f1e173c13182690eda36bc22e8f131cca37c482e80d5003e01c404987db10224fcc14b84350c96121c82a4de3890e50026d7c5b10b5e11dc241864b1cca37c483d908301aa067c39f899b28862a3a461c8150f2e1e3c23587711186194c5c3873d0e82173c83e48c38f2e1e3c2358771102a16cc2e7802d286e11ac83d90830e7e2d0c18683031daa3f5c08890b706ca2d9c09d82d9014a266a40ac815204a194c127826304d23c042ea8dd50b6216bc0198e5101aa265c41d84ab052e192a40ac7970f1e11ac2308771204a194c5c3824f0b62173c13182691bc63c142ea803321fe36bc03d827d052e08c440a88c325f217d480c50ff8baa0a642fb823121fe4be26d3cda722c250d679f8f4185220a3c7324f3fa04a0a4c7284de18b6216bca1a4a7996120f1c53c4daf9e7e1cec7a04da7a2c2369c6f08daea86317a45704de18f2e1e3c2e7876d1bc2095412e8db30ca62e1c6dac73d1b6e36d26d9cdb71b6537863cb878f0b9e1db456f8ae30ca637846db8df0a6a700bc1114de195be194c2e785b10b5e378422e8e6501aa007c4b98f1320ba12ac2ea803300e2192c049829726a61f6a6f0d0830e7e41ea6d7cda71bc2095412e8db71b5d378656f86532049369e8b08de10b6216bc3cb878f0b9e36dc3b68da704ba37c432992c3286250b26d3c78f15be2b8ca1f8a73236e2b5c1618da715a6510e05f9441842603daa1fc3c515a937866f0865315be09746db8dd49bc32b7412e8db71bc150f60838d889e0b3c0c39d8f04a8770c8c6709376a8730b4c5b14de39bc61cec6ee5427a036509c1489062a86f2e1c9618b4107720f145b190b91515509e80d942720c6194c5c3873d0b9e4192961cb8716ae4b0c1d391b716c550d615182492867004c13e5431a6ee50be0058222a85b1e5c1cb83990546020c13e542b854609eaa14c405236e4b0c16b821712be26341d9899aa84f1e5c3c785cf0ed94b0e54592c3170d50962d985af06464ddc00a82f8a6fb02946d391b7160a25e41688ad68f9f087c3e74ca38816328a99bc545266d20be063882e91ff181447f46a78b8e1a9a25dc5c9097504d62e48134a15701148555241841a49028bcc57f22f114f629e937c8e230f9c388531f87c64c7a91fc2d9247d48362ca920ca39f164c8e74271851a09c2a11c7c122614fee0a993faa55f1b7c95740f9895603e29b9c25926e54bae27e92eaa3d316348f4520f8b1e483a41ec21d1079000e0908002a17b169485e542183ce07cc07e541f87a650761ed81830739506e0088d9884e301bc2fb8270827b00bc09e5419a1ae050aa0bc027028130c636f8c30a823162ca0854158d920c7aa09c07b00ee0ab2a08c4c7281f06142b8540d8f3a1e5c3498d98a80f1ca4a03540b808e108a217cdeb085e413aa04c1f103d20722a03c18509a6163c2b844d7802a054426b5405a80a12842528c64a80b276424f89eca807181422d54018bb210929ffc7a50f3a169c0aa853527fb010c10153fb84760cda9fccc790a9229b29fac213017a080a9f8d3f527f210d49f853f9a7ea379c2168deea7eb4fd46f253f784d201aa9fad3f10876412a9f8d3e920c14fb62ea8230a7d310ec2179052a7bb16a40608202a79f083c0b553bf881e178489b52afa55e055c27d8534a747229444853918b42320a52ad39127462f8c0938a54a74704bc0948a3ca723280454e812d15694df6535853f19054d8e97a8670a6bb19042e0534d8f2e433a997c6150f5a198a991c0b3094618cc23f51fb8d0e1ae28f9c07b04fd46663c787970ed5450e3db870681f3084c07c510f842a100a886c2cf05b22652878c26323d9362633e82e69b0b169c2d28d838d0a13826bec6870d7535e601290f09aef337c6808ce31adf10d46534d6d8236225c47044c38abe130c9a64d3784d201a2699c5cf26b9349638193e69a370f343b74d018b4e16a49b14ced86164cba671c26525c1338600a82f499b309a466bc0292721335635983da998f099c8cc4cc580f609f2661c32305e532be2d285a900fa116a30dccd10007186c00181c1027e32bc69f85a70b52108465fc5af244d32be30d85071aba32462188d528007000c65c4945838604fa49bc21d0b8a4c8a30dc7990f2224dc30d93a30c3624dc0018945195e32fc661802f0f2207bc70e8cc7080a3242661c7a30f3208040fb81bf22be458486a82af07b60f642d885b306ca45cc85b801723e532fe65f8cc30e7648a46624cc79b1236143a08d38995f48a4657879103de33146c48d850e8234e40df913107b532be3c881ef22623246657873b0e7e330c6488d36995f32fc6c1873d1a6632460df83da98e304448fd9226928b186c49b80031289313e0b58bbfa3020fca4a2c7a30f2219bc0178d5d0f3e38744a28709177e340467686e9192d)))) (q (q (ReplayFast.packedGroup 6 0x15cc28b84d9234e50c659e8b750d3e2dca9d3c65b073e515c2e79199289236be2f4825e912706fc4494889802e02a240ac2510bd609a413185cf0f3a222440a8daf288e384e6da80bf01ee0dbc0f48213274e0ce26d7c7970f1e420c6d782d91312266434f86a1286236ac4c94daf8f2e1e3c59c8b650d3e1a84a188b5f1b57164c3b548158bd609a419d85cf0b6216bc3cb878f0f3a0da438388151b56192c06080f704260f6c3b590eb28ce0b0c5b04dab8a7219641cf80bf01ee08141098b6107e621943fb8b3f1512289c5a4812702924f3a40ac5cf0f3a1e3c38385af0f2e517c3249083102a50c43b58dab221a263a6d5c2d91672288c2cc90eb150a049c6d580d51c25222612885eb0442098c32d85cf111236bca2c9447a8d20b0ca2354698bd22cc2a2dc3d307b6026ca2d54598b6a16c43cb87a30f1e36d405f91f300f6516ca2c83daa8b706ec95490bf06dd36be2e7839f28b61cd41ed81bb22de36bc4c4869f133136be16c8daf04bd45be2e790829113022c12885eb0676173c1cf85b10b5e1e5c3c7879d06d21c1c29c916f0c96517ca31876b0aee0714875946705862ce45a28a23150a052409382071111519e5408a1d164251960938ed4a8c716cc2d887a50f2e0f4c1ed818303764f7404d827d28c33c4c1ce545fa8be0b14161898ea8bf2c9c16c8986a2df173c128865b22de516ca2b85cf2332517605283daa8b7196c3cb878f286251663b5945788d6418aa18cb6705b2266a8b7c5cf0bd609a484186490f3a1e3c38385af0e6a0f6c052881498b3045c2704815902a153c258842127e1205640a82d913121a8c4c9481596721a8c5af45eb8b9e16bc9a991610446002c014881507f217ac1248c5922dd17aea2b85af0b9e4d4c8b08223001600a440a911d28620b5c2f58998a8af16bc2e793530446002c014881506ce092c62c8adca8a7049c068516f8b6216bc3258ad3058a25cc701c0c101ed316612e916e902b205416a8adc902b2b5c59c825d1c0636ac8b7830526ee3722128c81518b20942a28c235066d31662e78c58a87f04b4543542d85ae257aa14c5b10b5e1e9487f80f727ba02fc32540998e06156a04ac6c90de9000604c8001012950960c78574a6fb0b341648b049e2f3c5c4c782d512e53c5e16b82d915ad316662c8291204531663cb878f0eda408c40d873d17052ebe10980a501ed2b4678c82531c0129e657182d71335094640a90470b9e31643c784010f2e1db42da87a50f46426c808830907de094459c8ad117da0a3c14182d105720ec41e38e751eaa26c45d78bd9153a01ec1518213054a060c1358203073204543614251a0220fbc3c784010f2e1db4a12828f050639d47aa8de11e2e09449be8a78a84b40441f7879d0f1e1c245b28ad71b270d8c5114c59902a411c6c98c58a5871b2432e86f51fbf23944684fc988d603da6dac0bf055136be34f8b389b271e5c3c7876d0442426c6c9828f05062b4473a8f55059e0b446d78405236e085c0364daf9b5e2fb44eb83c1014a2af26d7c3c707862a7405289b09b2709a46ff822104c616cc3d287970f461e3c6d78db5287e364c16182d91f92509415292c31686266c1db830d06062a3c7768fdf0306084c85b832504054b0e1dc83bf13124b0c0528a82a84b0e6c0f982a89f932c841dc8b329b6b1e3c20291b7042e36d40368e7501aa266c4af83c5131136d60f581e71e2e1e5c3c782a91eaa0e6c14c8db5164a0eb45994d9396ce2ce418683030d3e3bb47ef8b6506d242da62cc815208e316414791611ce9316640a90470f2e1e3c3b6935321363bb41868b411b260b5462c8f1704a636dc6ff4c599b261e3c6f08c591eaa5094a148b5106f23f7a40ac5cf1f922054a16879d0f1e1c24329840128a2514ca2ad45506aa0d4c537545597fa0d84522545398ae2fa41ad8a58a8a30a447f1542d8b9e50b2a27c2c1165d50b6329878f08022d8c3cb879d0eda1c245c38b851b5e194c5a0869f06aa3fb27e4c5cf285a20543ce878f0e121e5c3b684011f922b441679443078617a462d4baf971a0f0c5d74fc98f3a1e3c38484010b6a16cc3cb90491fd61ba412d8b0704422ff417f830b1f923b1408893df05ea4fec00d818b073609d4a25944d98ae0ad45e3544b859e0ae45d64b07963a0b3c583542d902a1e743c785cf0e121e5c3b68401285a36bca219447077251262f48b88a88f17a45b254458546192aa21c5e917f950fe6da9437a86e0ee41d08b5aa86f2d441d68b66a85b41247f586e916ca2ff41a98a2aa84f1a8c3508b88a587447405f8b3901ee0efc1098a82a1ff079c0f980f6a0bb0c94789c11505e936d65a18b37074e0ecc59c91b71505369e10981c69b271e3c5718ad507720f1456b91b714e5205640a8d931b4e09a478982911b693c4e134865b1b5e36d621d8dd49b4f196c6d34db3807e10926d3c7970f1e173c3b6902515a236ba6c9c8151b4e196c3cb878f0b9e1db46c9829115be4b0c5c3825504ba31646da4d939b260a4c8b08e509b27196c56f825d22c236dc24e80fb1b2603644cb4da78cb61e5c3c785cf0eda409456887970f1e173c3b68adf2586095412e8db318b316cc2d887971bc250b41cd832302320bd240ad4271b4e205462c829305220a1c2e7826304d2394423586530b62170c2308f011baa409c81090191e7a) (q (ReplayFast.packedGroup 6 0x2e0434b873712960b1450e815b06865144510415b8f2e1e3c0ad90128d2f195c3ce8daf0c92206ca288696903712c480047398446458471f800f005e00a46e48a7915c625cc4a5895f06b2049c75a415d81b62dac0ae8739143e3fe41aa8a228e732cfc39bc35b1ff105762e7879d0f1e1c245c040db8916195c5b585cf04a216cc56882690442206c1fc836501b6246c0ae8e011bee03ac5ad8da904be371c32ac305167d097e3d287a305ea0bcc1c281150405057651383f915a209a41b2836b0442098c19d86550b9e097c39b92b11236173c2d885af02ba512239bcb350a9a1b241f0891b0b62239c37a88e10e6e19245908cc505323d2a39bc5b10b5e18bc3258b3b1b6a168c8f988b107962d0ca2c87370e72425a12fc3f91236173c2d885af17fa511c32580bf1b6a05745ad91f302c20f2c7779459234d05762da85b10f4a1e8c05f8db516b647cc03d83830712242c10190c10ab1036e56882691bde036c513415b8d421a7c51291cf1459036e19d83f915a20dac1b2825f0442093c32a85cf0b662cfc0ae80db0a9a41ca06dc39f120623a447088e30ff6212c423815b062a1a7c48480db040e257c1e7899a921314e487b816a82b7056c093890901aa262c4af8b6d282924260908e771c7a1a7c18282f3282a0f2c5a7415d8b9e16cc44985e502ba2424540854d12152a062d88cc50caa173c29c890311d223843fd884b15020b144c5814911ce50540b58299060a3d5a540c059130d24260ae85cf0c5e0a5c3248a811212242a0aec0db02ba081c4c58ea912be2db617083c913192a060b08ed29217425477083051fb924261f686550cae14e448188e90ff621d402c890b1212262c16d89910292239c41b816b006620440108123046202d42eb847e920714e437a86c900b2262a40dc25109162dac568822104d2098c32b85cf103637dc54089030dc650a45b682c31bc217e45964de18b6216bc3ce8e131e092db6700869f0d421e5c3c78b5f239e2d9a481c33b0caa0e7c3c7879d274e1c1c1b48b61144e14e410783f310ca43dc4814a818cae37dc933945e903709442458b6b15a2088413482630b9e1e7440d86e31bc22a0451182c3242a2872540cde104a2173c2458b6b15a2098c134822110361b8ca14833b0caa0e7c3ce8b610586083c1f98869100e2a047098b2c95030e7c2da85b10b5e1e5c3d1878f011617e432580c128b61dac2bb81c516da2a02a29c07b0551510e2ca8516a8531e745ac8b3905864854590481b95a2088413482630caa173c6f08b3f274e206c51353a78f3a2d941618b31242b17e4709481b8676173c1cf878f0f3a1c1c1b4853916c2083c1f988650fee213c87b881b02d543de0a48b489037173c3ce878f0e0e04b440d830516922dbc938854f16ed43161098a88a0ab105c28e4de19bc239f651182d91295378602c899495a3173c2d9935304464584005800f005237246f083f915a2246c73e8a799c0236a434f830514f2371c77ec3cb05ed39f68b082230052246c6e4800f0b9e16cc571894b0b66173c8b08223001e00a46e48ae3123601744b94ae385ae035473b8e3d0d3e0bdc1e58ae295a337242d983f9123638fc1b382f515a2371c70083051b5138fe90a899895a316cc2d7824b05ea38f406a897304a62b4473e83051df938f673b8e11060a38f26f0c2230052003c00591610f3a3c5c1b690ff123607a410983d1151a0ce487b8db51bc20b0c16a8ad29bc32b5c15f8b269b932b5416a82bf05ae2ce4590911d13112df62f78ade96d72dac2454b6d824e06a25b5c65316fd122e24590c48d2f2ff450f834f166917e62da85b10f2e1e8c3c7879d017e17e434b945a96b71e943d181bf0ced179617982f50792222212fc5e517fa192412f4b5993120b6459c4a8d8b5e1e5c6f093770739246ea14891983f203da40ad13501fe1c7e060864a8dcb10d482a448b89162dfa2fcc0bf1b6a03fc8f9838303d24e92245c48b0bf10a9e3cb878f046a0a9c34bc46b0ed5196610b91308bf3173c3ce878f0e1217ae2f48b808b870b644cc42a785461e5c3d1878f0f3a0f4c1ed818303765184153448b84a216c42d785eb04d220541fc93a70b86447407d80f70916192a2e1c5eb06ca0dac1fc826906762df42e185e90bcb49f44cc45c38b9e1924841944304be1b9437386a10d2e1a7c2e1899b0b26264a2e1c5e50cb2196c31785c30b262dba2e1c5b30b862dd448d891916da2d3c5168b5b0b2a168c05983e1029208341bb8a8f024e05ac3f988830faa22c423e81790bf21c7c457425f87da0e7c4cc8a2b169a2dac12f81490b460f3c1e58a8d28a62d625bec5eb06ca0dac1fc83ed04d20cec2e7839f2332097c5be8daf21061a7c59982c5133536be59082c513112df61cf83ed0b9e466412f865b0b661e5c3178649210636bc34f86e713362db45a78a2d0b4602cc1f08149041a2d6c1e48a8f024e05ac3f988830faa11f40b98179088a15cc5be4b5b969e0bcc5ad82e11b92035471f425f84be2e226d7cdaf16854e9e12885eb102a0dac1fc83ed04d216c42d793a728ae516432580c108d603faa2cc46b2269515e2f5836b07f2088413482630b9e16c42d7919922de469ca24c64b288f030425580fea34f0fe42e785b50b6616c43d287970f4636d405f913523e601ec1c48203079219dc86084610ab2) (ReplayFast.packedGroup 6 0x2c1470dcffb0526390a5e9c293050e386a2f2c2cf05962c0a153c5f901b60944153916104d61e3c32c9131042a079c2d985b10f2e1e742e7802d0e1244044498bd308d646641ec839d0bca08d481a8f051b8e480c8d382b706b627ca81ac2d1057226a25e9c78f2262085432c802d0152005c00988930f3a173c384826b03d216cc2d787a517a623f417b83cb206a3c146e39203056e27d44f991f712dd480e5e38bc9153247de1ad869f024e3ae281ac2d105722cec709c961129a049c4ce4bd38f1e44c410a8659005a02a400985af0c92384a516c9cb17fa2f4c1a78a449397272c1ad8343149d272e60f834114dd0a9e2fc80db04a20a9c8b049a3945a0b3c16882b913450a9e3ce878f0b9e1c2413585b30b6216bc81a82a70c96272c2558a2c939716c42d7864b059e0b4415c84ab13953bfe77f92031db93bfe16782b91dfd40d63ce878f0b9e1c2413585b1206a47dc11a8cc51dba469c901d203056a0d545e3520394b20d6c62b51f78f3a1e3c38485b1148e47dc66291a6a3ef1e743c78709148e0a8c8d35035859e0ae46e88a47046a3bfea258a3306b62e326e8d0352006194c8004b05960a0b1c1b18a58960b285c1b08b049b5b3bfc6e882551b593bfe12e82531dfd2c1e58382c70596315a8d3cffb050e3cd22fcd0e70bf1461648591f28e3f1c7c07e5179841e480a8bad0c104ea0f4a8aacbc9056e27d2894c7a50f461924039938121b5261e03c8986a20347cc1e4806ca1ef43d4012898721ea1e943d1802510da45d2700c18103160f624d5c03b0a6d25e64d582d105720b2c4ba48d59c02235416782d112f1439e1348db6975716343b54ae597560b3c15c82cb15c9425e0c7839ca11b01241244fdd8d92439c920480f8f2e1e3c350869f13ba473c4fa47cd8186514a39cc7b3041e1ce223ec6a1025a152c772417d94d2152c63a415d8d3e203a095cef1020b0a4c70a407383e60574154404f8d3e1eac05985a3041a1bc447488e10ff621d40f292dd116205ac0b7847d020a01cc38a81270256013c0be87cc95d7063c0c283d893572bac4c082b313552bae15b82c915d53c164ac82b7146d371e4db82b717252a360238527084d29e61c282f69217242c0fc918492171e943d1879d040644a419c490997d2205616689b68bf3242c12885cf01b616c42d78a8d04c6088448485f9102a0fe41b58f05123603ac5ad85b50b621e943d18db51b8e47cc03d945907960e241018a790a2e2fec5658c7522f2325240ac5f904a2036c4858a8d04c624242d885af102a3c1275ac39d169f1dac0e283d0902b173c546826312120cec1cf87970f1e1e746e38b4f07b60da4383876b17f614e4875857708d6246c1028eb505262b2ca328a688bf3094406d890b151a098c48485f907f220522fcc25101b6173c4858a8d04c6242411085f91dbf314415a8bc09dbb2fa415a8b928bf303ec045833b073e1e5c3c7879d017e17e46e380ff06d21c1c1ed82050a721dac2bb8eb594d22fec6288acb1832049c0d48149100a1fdc9e74909921212c43248cdb93da0adc5e04a2d99b6274c15a89aa921316bc75483f913da0adc5e093f11207240c4848a2c9d5327b45b6c2cd18a12a362d7879d044645840058b6d123643fc0f481eb042e084c1b683d1151a0ce41c182a917572c5c16382b317552db6754898105662db44d54ea9856e0b245b68aea9c2710949f84e01a6fa23544c04dfb8b0e131c2864de18fee213c4728de0945b19243d287a3085244f40098a2c9bc350540b583050de137268e789cc967737846e4490b84a2036c59d822104c6173c7008e1307f20d9475485b3102a246c075825f0b6216bc7828815123603ac5ad85b50b6216bc3d287a31b6a51648f9838904ea080c53c90c11206145c6fd890b0a7b14f49c98c769217242c8bd86531be137ee5fe85e9272637ea754c5af1d5137ee8bd8dfa9d530ae416889a90c9212c49f884211212240a71ed08b0ca64232481c6491205242632487a50f46149ca008013018e2422709ce0104a2036c59d82b905a20b3c2e789cb17522d3e11082630b9e1e7490a49cb9362268c4ea86490bd22d3c4eb89d512a615344e5849f0bd21e5c3c784b12116473c2ad4e0184a2036c59d822104c60b3c2e7833b06d60da452b825101b60b3c16882b913a22ea43ce878f0e0e14e41cf85b50f4a1e5c3d180bf1b6a371c1ed83d10ed60e2413a91cf0aa64304101820517ce29542c68c07156e3104626814923ee45526f0c65b0cae3bb26e4cedf0ca63b726e3c213014a246a59dc2cb05720b441678b3a9b5304b435083149677088c00591610b5e2cec1fc891b12ea2db6324842516d712c49f84b4f8c2a1a7c84d4b3b8446003c00591610b9e16cc2d787970f1e1e744bc8ae5123619240f48213084a0dd41ed87070ed6473c2c6855309be14da571c7ab0d3e1bc205bc00b016d2b4e0a782f695a30d6c56a4a818a8a2dda4c3c1b10151218643082bf05ae261a449c02b112529e62ac80a3218120562d885af102928b60238909a41244041544903a802108400980c727fe48241c482a890c325cc1628ad29037121c02484248e734ae443083f28e6f0d24510469785862cc2245c7b1258505761c480832411056e1c4827e81b72dfc5b5848b0b9e09442d9878f0f3a036c384815d226219640f482150e72))) (q (ReplayFast.packedGroup 6 0x51c2a3bc54d0dc601643cb878f1512049ca3b8b83239e04fc2ad8ecea8ef0d6c093816d0fea211c1e294758d3e0c52a39c5cf289151c65c1946f8f562da45aa8b490b461c5c17085ab829216aaa35c0db0c7e2cb2a34c0db28d251ac16482b30c7e26a2a36c157067151ae06d946912fe18fc15b8ae8a8d3036c31f82bd857a2b7258fc62701b50af64ca82bd16592a2e3e6920894ff2a2c53f49f5963e0b244fa4ac3a8d22b0c5515469824e04a45f94ac3825a2b0aa1fd469287e2a0aa34c12702522cf2a33cb81069e2d22a32c6c907c21e3c31790b9229e30e464a946385c21c5c3d58f9d9f3a5052479c78f0c5e42e48a789c713e21c5c96e869f11e5235636487b1073e05e438e89c7079627c42be88d503451c761f0871ca8c3371c5a04cdb99b62dfaa2fc2b905a2267256cc3670e112a2e54582c912dd25ee4bd82d115b1260671f82cb1301516e0389370a8b31a7c3d587f50ff6236c47494578e861dfc3784b1d963a0b244f9490382fa240a461c8c310c151564b782b71531514e34f8eb8a89f19747ef86f6a8972cfc34f8b82a8931e3c3ce836b0e1126b615c82d11359511e15c82d1133d50e6a1c82d1058a2cb2a1cc9a9057226528f1c21323c550b6a168a5891f723ec23f542d859a256225ac4b50a3550ae2a68c92983f0d841a38c1ea853319464093c78296499c88bd11702dd4e9e0a884de8917301c1a7848aa4cf15340a59266a72707c419c5381829250529bec2df28294b0e2b9856d0312462a950d181279d499e20b92158d8e1472905c14902d538be1038e2f02d5480e71286a8a2f745ec6f548e78bd2153447351af9346517c4cb944f16c546161e08ab881b7173406d5175944628741618a28946745d415c82cf146545d652c82b5146d454686b81588917314c2458c06a27b127c61f5129814642fa5dfc20f024e0edc5df816ca203046410150f7893e2da2874c6c9029243a2851d0e502dd403e1a9834716693c5e3a0873d201d3bfe2ad84c70ab139a65b08e4d85862cb220cc5d7083139160c7818709bd38860b790e50de136760ab83369b1f363c71084351c452f4e6f28a731b612cbe283894491cf1ec44734adf9cea367421a8e68809f1b240a4804e95031004898821507b129e63cb878f079a1dc2539c5d7214525765408b8092a3046453c48f982f206943a341a9824e059a0d3c1a703a606a246ac69f0f5a201440388e511f2395c3a4877f11a905c637b88e90ff605b60b881d502d9246e0ed81a290c3218457b48f391e61d0a485c84f2829235632986ee91872d0416489b690c32b541688976901f203c165942c901f25741688a728e3f25e44308adf132e0af459745f991aa3c5c56f9439132d0a9e8d7913d0551094621280c7055105f684680491185036e12880db0bf20a9c726817d0f1e44c40f486590b621e742e782650e120cdc38f890917a6203c87a890b0961203e5e985b11ba239148808b050f3a1e3c384864925422fec40780d91c85242e324827c921325441688a2c8e3f1e3c32c90f682fb393415385f901b609440be878f0f3a173c01482650e122424030871f1236291c77f80731215246e07680f512363b7e76f8b6d859e0ae45d4491b97a61e743c787090f4a1e8c039820316da3fd448d8c53059e324a5b6c5b50f2e1e3c2ad8559239e45d238fc79d0f1e1c2438f81e924162db238fc5b10b5e454438f4b6d97a61e743c787090b621e5c0f4821307b61dac5b68649220309f4043847496db37442d7842515a63fd429a891b23092b4e2ad855909f214da484c79d0f1e173c38482650052268c039890b1b9224248948066921716d42d9879d110e0cdc4858ad3066524266e88e450f3a1e3c3848b051212268c3248b6d101e4a82722ce450526400a6e4d101121251546e45101859e0b4412f89bb068626c20bece4d054e17e40be82509d6b0b3c16889cc84bf0b3c16889d482fb00942da85b10b5e173c13290f700c203c407480ef02fa192c12f81b100f20f445adc1870d85097e2da85af0f4a1e8c101825f02ae42fc213807d0929097e2d88cc50b661e5c3c7946304be3ad20bec0e901de00945ad80f10f3a1e3c38485b50b5e1e943d1864900e636d44818203220201ec52386c32182374408b91850ab23fd4289817ca3ef07141ed518598d6321c20b8feea20316d42d8918524e539366db82a692372c1495b86e70526392a2f2c7b322f10a9e2fc80db04a21e3c15385e5226219640f4891b04d61e3c3ce85cf0e1239345e99101145a08d47828dc706b6469e5e382b713e5440616882b912a208d44d6899d06b625324a8d101234e253c1a18950a34f0d3c1ad89aea20327045fe834112b539362d885af0f4a1e7415191012855246e48d85e49303260c1688b1c92371e3c32c879d0b9e1c2448d898113da0b2458b49819ff60a4c3298e4a9237246c4c082c9142e2c741ad8af6930326044f98b0786c6256248dc2d10596260c4a4835b12ed17962f2826b0b6216bc3d2878f0f3a173c3848b07123607a410983d11c9a3bfc5e9910187064f1c13e4e4d846a0a8c5238bd2960f268c11a82a3160e24245e98dc9059a0cf44df4dc998ae0d0c6044bd397a639341428f38960f1e5c3c782cf05a226ec4d889d506862c1434f86a11b92275a582ce4f052640522f2c78f0f3a173c3848b070bca) (q (ReplayFast.packedGroup 6 0x2dbc5448129167e0d6c09f855b1d6143165128b3f170252ec1b2833b00aa1e5c4ca8b2d144e2a245a4820d01620f8c09390c502921df43d5816b17061fcc42587d5282a05cc0bb82df16aa0f2c1cc54bb80aa0af2734c6290ce106860d08a2696532ca45ae41a180aa068473454a1884a4db2868c7a50f4603dc05081b1013643420d0c0550342528496494b0834301540d08e689a1f084ca5941a19702528402a8d0f0b7219342de864b042e0684a59c0c1014a12ac07e4e03840e049c0ee4d0f80aa39a43c794b3009e380c8a790b90d760bcc5c0878f294242e48a78659067601543178d0e9c072e040d0c78f2942085c202839f0cb20ceca598055165a2a245a48b3f040e052409394bb07962d540bb82e1282a214440387fb263e06840b38b690116013470154bba9661e3ca50865915122cfc0938b490d92052410387b10676512ca5cd2b103b9524e015813a9f3b17f43164d0f8f622cb45aa8b49167e2e0ca2583e305c21c5c0a486c91a1e3e72862cb6f15122d2459f949321892ca61618b28a9670154a598e68a96f181c66254b58f2e1e3c2c9876e9237246c0b554b3a94201543c794ab29632b7415f8b2ca95f2ce41618b20a95b156c23e54ab86ca19629aec64526b952a61768334a9430154a1c549b858a2632a33c79d29354a063d5869d0de1015602a863f16fd313e1a98c4e950b0f145424ee39dc6194c77044cd899a503a886c6490f3a45fc26b86c2944b2894515854916e528962a68a24a18b0524364820711e928962a38a24829b053482a4c4f841e313a47ac12d0d420772171c23502ae43bc348833880ab50fc32186470c92013c3ce805516c2527488688f5144e0b8c2a1854916ee526c5b742e391ea1ed43238643293a43145bb82e310a7018c11542e38296083c3248b6905c62d241a386cd20aa2274429886b0ffa49c41f994a9279d43163da89170c8e19243ce93032936135c5a48149068e4a0402680630d8645e41cf8b3f02822efc54490c529414a065b7820f017e2ebc544812902d61fdc43283f3076e2cfa47ad2b1144e2e042f486470f6a1924321949d0f3a083c1b0946726864a045bb804d11e9519e1b0820f0f6a2d240a4946711d2238447587fb109621ac9e7941507e652a61808b3ea943026c0c081c685c702fc11a8369110e0b8aa4dc54f10bd0046008822aa8cf17a4a4d5343846a4a040ab8db3067202d49b65303846a0da46ce4c4f824e0edc627451b8d9a05243cb879d0fe61fdc425889710ca0c7c28d92ab05be12cc5c186ab0d254a0605f823522be08ac07b800d03d248241768338922b08d41b4826a92270d0459c485f899220de299852f02aa109223fc413081e14ba220d34326050b8e8af80f685b7457c07d40b588261a442e04055a87e093c32186470c92013c317879d2512289c5b48b49293a168c24f83e10292015496492c7132a08140f4821500b202cca508a89016a2ddc2a188fa816b14dc29a84c909a614e45b78b7b025205e49404055944e2d240a4849f122624541f6829725622e04a3385e90f62239c04a88e911c21fec42f887510964904a0a82db106e204459f8a7305c611fc22080550169529e8af911ca94b0bc4349528986ca4a24a51c235110d5286212949f801608aaa4ec9170b81526e1a480948a832e042a08b76a9334db420984c922fd525e264855a96fb17a45be543f809e08924fdd43f143e289409789faa92b430429a54938a96289a37bc6850d7d1bce37b87790de54b6696c85932331524626490ee9c7f38fc5c24b3193320b045984e2f9c5e2652a47c00b04993cce7999468a91b189ca41548b819a080aa44c58d0ae5521e3bf8e56a74f14d49d3852ea90b01fc13e5483895e19c2a40c54d191951fe2ba947d83e214da53dc12d14f52ede05c88fb829a23ea5c7cb8f176e51ee3518bfca8f31a8c7784b8f8d3e1a745c7546ba8f20acca35547997520b1c5745477877a0d841ee547391ca236ca2bc69f28ad51ae15a8b0291f7105c36688fa8e271c4c1178842963f0e645aa40dba10210b482b404f963e036c338804f095e036a8dfd1f5237d4cd61cf886507e5013e99a804f01b6265431f946993a2518e15a89a8a8a706142c785728b2316448f55335809e036c31f8e2f059a3cce15b8ba89c5f2d841608b2c809f036ca3b804e924309bc1708f3283bb4cd437841a7870609ea027c04f136a013c4ab80db28d2013c0ee8995034e013ca3989ee834f0f8c31e878f0c5e0d6c0d390b9229e0854898836513b226f44e389f10b4605243649462834f0d6c37187970f1e1e740d3836527f650044b6854d024e3fd42ac855b26da473c95784fd28a627c20d3c35b07c61e5c4ec896d137a15342d180b9040e0f04093814902d61fcc3fa884b11061f544019415246a05cc0bc817705be11144f389c7073215cc1e5857713e2069c149945883bb036c31f89a9009f036ca3b804e81bf037c1e0812703ba0784717491f97320b845d0404fa8d60adc06d863f146a036ca34946b056e18f431f878f0c5e2e4448f892117620164a3980b3178615341ad80df152e42e48a7821517422f1489883df06ca013c5cc40df841a023c09380dea8e751cca345477893a189c338546b944e51aca348b3f28ee51cc5c0547787c6036c31e878f0c5e51dc85c914f042a44c41b2947186b6) (ReplayFast.packedGroup 6 0x2c644a08c9718764a243d6871718363d94641826921a1211e02a82d113dd1fd63c787f5042e10141cf86590676037c5fe80550596191c324804f0f3a2c644a08acd251245fc60d884711aa0f2c61d82e108fa14e442f92b2920744d4236911c91ab037c3fa804f12821924633805505962c643c78217080a18fc3238c971f3a0f6430a88d51906156421092b3082e421a46ad2890f1e196432394a7198e25ec886484781be01541658b192512306c3fa8bfd159a049c3c78217080a0e7c32c833b0c7e013c09f8c77108e0f2c61d82e10a9211f2423cc7717fa325c7ce86bd0c2a51e23fac05505a2037c4f7447d824e0524103816b0fea0c3e423830e81bf235406f863f0c9231942d1810515e23062082c78f17f60854898833b0292519206fc8d50c7e2fec31f88d51596081ca15864918ca24fc02780550f1e0d6c09380df0cb2041423e8c1906e21b240a4816b0fe6212c44b831f2572499c170822d190230e46da94a704ea443223ec78f042e101431f86470c9252ac58b890300ba5264a1441058f1e0154324863f11aa2b2ca15835b01be085c20281270c86191c0278c750ab604fca1f810508fa4a241e594bd183230e41708ea481bf50144f68059011e037a479c7ab27d104160278f9d00aa2b0c09f815d0d7a3bc48af810491ab1e3c46a865911e60dc4027937ca89f152c47a53e9840e152c094869d0ffd25ee13a8db491e71e3ca4b88d580aa0b44324878f11aa08548a79131067625ec94488f292f71ec402a82cb0c7e1924317897b10c206842a6849f0bd2185434f944e91ab2bc402a82d10c92013c48689bd22fe0d3c46a4af1809e4a2411249e382522bc2479c78f236e0e7c8a787b113b226f44da89f10b461b2430a88f291ab1ec402a82d10f1e18bc3ce89d9137a26d44b685a3040e049c9f485390a96278c4ed84c90a6607c40f4840511aa279c896c58722594fa60a486c911ea05ac3ff89db0fe61a5434f884b13e20c7ca5a83cb05c2271a9bec78f0cb209a4a534de1a8e214da6d4c34f06c2302258ec14926f929fe34286af0ab620da443c02d00d9162e151888688df1e5c3c7876d08de1dba266c58b099927d60a486c91bc12606008917e9187013c115486190c20b2c461480f901e29fa28dc98116390af615e936d081e45fa15ec41322fd06864fa82cb05a2261202ac2bd034250fc31d863d0c720154027878f0c5e1e74a638da9144e2da4596949d16c2083c05c86ad28ce2cfc383870908422ddc1a9853906d2052c5a4851b11f64fa40b74da9809e015415e81a1287e531c3c7879d299a533c3878a270aa618ec31e8639299636a48078b60a99f289ca63833b06d236a65b08b3f16de2d24107812d0a9205240b587f710ca4aac6d48b82a837506c11554cd809e015415e81a1287e531c71750658942016483254cb8f3a4fec87c8157280202d429b54c986822d12a63c63b0c7a18e4a2494c70d5a5272a63c36b0f1e10043ce870f258e08540f481e72892154ca4e879d0d561a141ec853722d250cc21254bd8d0e1b042e080191df9419620b854923fe2214439843e9037176440d41a183422dfa06dc0db20c952e609687fe9caf16e42de864a9b5736ac6cc491b96be2cac16089928e2704a410783bf0afe0f7443288690fee201c48d41758d9205241f187ab040e212c3ea88b1257250540ba87129013068c4048e568fff052436481dc857b289c5c082bd03421ffc6d48b7ea8af16248964da9895e39a248bc687231d242e2cc862923311ffe3ff82bd0342013c5bf8b610f662e0c59f890b16921b2495890c492172e0c5b08b3f2556218c46d886511ca0ee448b8d9906c21ecc6d4890b28ad36a65c18b61167e4aac432884907720d846d48b6ea9230bb46cc546f866a0ccc0a98248a897062c13e47ff8ffe289a6d5c6af0f2e1e3c6d547ff8ffe2e024aec4af02fd242e29c949112b91ffe3c782bd042e101432c833b034201545bf8b2d0c7a0f8c5b485a3017252f45a481492896453c1e58b3f15122d54103817705c2242c3ff544b965a0f8c3c78659067618f45c187ab16921b240a4862f167e512ca3790b91512081c09394b8a98b07e407f54c3a95608920bfc0a50b2a03ec07e942102fe072401392cea98307e407e4dab8c5236aaa5fc78f292d52f63c782bd292f52aca1f5457a8ae1844a415471a92e14d29b3c4af01f50af602a82bd1c5d43161b092ab0d3e4d9a598cb3116c90af615e8b80963f0eac06842bda18a01544ca8a27057a2c7c59f878f226208545448401073e07a40d08b7f0c7a2da42d1804f122e3664106879d06b6049ca388b4902921b240688b5507962e0ca2587ab266e07745bb8539297951c60d08b7f0c7a2da42d1804f122e366431d86390f3a4fec19a80b505da2d54068814b29422dda58fc055165a0f8c0d08b7f0c7a289c3c7862f06ca2cfc58f914f217251c258fc36516921b245138149167e0cec0d08b7f0c7a2da42d1804f122e366402a8b2d01620f8c1068a89024e2c7c1cf80d116aa0f2c5c1944b0f5652e258fca2702921e5c3c7879d080a079c0f48b1f0fe605ac29c94bd12b92c7e42587d5063e05dc16f8b1ea97b132429954bb83ce1012862cb810f1e431410a9131067642e48a781a100aa18bc5bf8b2d144e0af45c18b3f0c7a0f8c1b2946ea18b2e048628a25144e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eac6cc826f0e2e1b242a688b71166215c4728381250205ec5f884cd17f105d631e80550f2e05d46348c1d187a1b240a4826f05c24e04428884d1136215c933837d11de0dec6428777191e074ca08944f18f105d606f831f00aa013c34f854d1132257400c85bf125624b417c86bb124105be19d863d0c720f8c3cb83d902de2b3c5ff894318d230742a68207024e36642d180b9029205ac3f9884b112e1f549c0926702e605e416f8c85191e0e7426992650ae905be1bb839f067618f41f1862f0f5616ac5508bef124e24944948bd10a9a081c2d180b91b321b240a4867902de1ffc37888e911c2238c98f817511b6065430b874882df23cc5f889291b3219e40a4863d17de02e42d182070a9a249449387ab0c5e1a5434d81750fe623840b78095087610d447d91ff17ee2214264884f163a50322d5c7ab073e0cec31d863d0c5e1e7434f85ab1552244455f86c91b32168c9b586f111d2238444d884b1162499c9c08715158e0b7c56484d325a250349b288368b571e5c1038127101216ac2098411284a24f22d5c7ab024e1a7c1038d990b5622743ff885f2901227642f8c1690131c542be8179101116ae3d581270d3e081c35e813f113a52b460841dd80aa0adc159897f0c7a27642d1804f121a36644f887ab00aa1e3c31789b506b60f0c34f85ab137a1b240ee90b9138e0b8496e88d1908a0c420eec9b50d3e0d6c3d5896d040e077244ec54d0ffd16ae3c783650b562a02082c05501a20acc17180df0f1e336c58b82170cb252ac19d8c1917f6227408285a32966319244ec2e3192a1a7c3d58acb040e049ca1587fe9133015402786bd0ab63d4c142915f1ce1217e0c7912c8e3f161c96845ab8f1e1e741b282ed061f44c40f4833481a316ac8a782e301be01540278bc112462a5c5c886390c7a18ec2e0835b0782049c5d885a301a22e640a4871f135245341e5891f282a0c3c426471fa29e2a5c5c8812700aa0f043cb878f011e2c7c5d083cb080a079c8c7839b05de09f403d800d02763822068c0df05c62f0431e85ab17220154027863b0c721e3c3ce80d1298626a2068cbb10b46453c54b812707820d6c1648ae906ca4fec898840103d20f2c19a8ba1016a03440a594a117711c761a78b8a88fb0b8423e45ab81be0b8c38e871f178218f43c78659067618bc5e28a9717622e443d590b90b462e841ef871710be2e6448f85aa90bf52fc38e471f8f1e1c7432c82e301be2f0438f82070676037c44c471f8c76081c0c9878f042e101432c833b009e1e74a5583d912462f145c88d990f56049c34f82ed266e2ee42578157237e0ce238ec2e301be1c7419d835b069e1e3c2009131042a07a402a804f1b8e2e2c3ce8335123a52441ec471d85c6037c02787970f1e18bc42f871f113a2f0431e8923178a2a5c5d88b991b321eac85c91b70b461b242668ba117220e7c38e8bbc913b1c7c1038899978a2e645c887ab0d3e07763648149024e15340ee471f80aa1e3c468871f1132085489883651139226602a804f0f1e1e7448788991b320d94898840103d252a41ec48d180aa013c1038bc10c7218f431d89a9178a2e4416487ab0d3e049c574933706ca532c5dc485f81be217c5d9854b13522f145cc8b91041a1eac34e94b890bf037c02a878f10be22741b29131042a2a5a44ecae9059226a244cc961059229d238fca990e3e08541b2913090bf037c0c98bb30252037c09f86bd287e0d9475c8b8f0d422e5232ecfdf0de5122e1438e2285c7015416782b901be2ea406f805505722f0c17180df2872122c2a6914f00aa0ae454b805505722e443c794ab00aa0ae48a6839f0796196419d8b99123e11f2245c0df00aa0b2c15c8ae885c7037c02a82b905c62f0a18fc60704f50b8e06f805516da15343c794390cb20cec3d8805505720b2c5748bc529562e645c886c902921a7c37888e110960c7c48f90b91c062a5a06fc63f05c629a417180df00aa0b3c52b42e390be02fc32e82e301be18fc323864900aa013c3ce8c93127e31448bf82c7041e1ecc1b08b172856227453f8899296a122c99a489d86c21ecc1078c65190250a4933804d113a2ebc4358acb07760fca44cc63f192631d4a1583610f66083c49f917f0c86191c324879d26863064364814911ea2fea42fc2e301be18fc754805490a7004c06392088feb152c1ad88f48cbb0b8c06f863f00aa013c6498c9518a21eac1de82cd058e0d8410789ed162e0fcc432848b913218fc49f917f0c92319464986430c8e1e74a15926719024d0c60c89f517f50b8e1718055059e037c497848b25b2015416780df18a631042a5848b009e156c42f85e90526457c736448b809e1fd402a82cf01be24bc8bf8c530f62192461f82cb1606190c323862f0f3a18442a685e9093e1974468889924ce31249a1848a85c7015416782cb01be013c17187f5017e2c0c10980a510a603da42fcc530ab617a484942e380aa0b3c16580df009e18fc7ce879d18a62adc4978b0318aa1ec41e3917f0c2a2adc1038c5518a62f9c1ed835b024e1a7c76293371fd64124624836f21c60b8a423c69d17c51fd602a82d1059e274406fc04f01be1e3c423865881bf037c31f8a6901be0154168895681bf18fc06f87f51925211e8af90e722391fd606f80550fea211c05f878f236e2ff410a9131067642e48a782cb0c5e) (q (ReplayFast.packedGroup 6 0x1e742ec883711652f0689e8c508a8f0774530854714d52ef63da83f68cc71ed43314bbb885a3e0a5dccc19068e29a25d3cf6d1f4e1ba47d543a5874a2abc1d18a88974305847554b9988a212521d2c3bb074a2d525cbc09d22512e566d0944b231d2e3ea158a6e9717083c1058a0296db2db41d383bf155d2db661e83a5159d2aae2ad84cb0ab1281e5558347140d2ac69528c9286ff14e455841dba82a076c1bf4b5b8b121daa379c69f0de64aaa58fc53d22f51bce9ac86f2963b15349204af1920e4db2119c0370465046e0a590a3023527fe2bf91dc933f27fc4cf49f594ae27d44ab4ae9816602c45d84ab188fe4ad2404c3c510112a06a438ae294ff0b145d94a75a666310c1608bb4934b27344ee82c3134928065f68343181927fe50082d913fd249e493801a94bb0444a49496185862582527c11d09bd28065008c08946f0b8c29b4a35858a2a4a20cc037083127560128066933f26ec4cf89be9383270498e8361069e26ea4e0c9d512b60d1c4e04a01858a2e5a4f0c69f0d4227824ffc2c11735267e161899e939f273c4ce49e5a5fa0b641628b8c939f26dc16189b0934f27944e789a693cb279416282c1189527965d382d91775273e4e782c313c927d61608a34938f271c4fa8c5705822f1a4fad09f2325271e4e389f293df27bc9a48953058625324f7ca5912b20b0451b49c7a13e27520eec54d03b926a6089850c92f7241c9f0850e92bb164c35f4943a26207a419b4941839a141c0e3493f8f2e1e74a3f492fa00a3abc1868fe4925b28041a489fe92570cec32c8a469253127c52f49278f4a1e8c08a9100924b1654a04492383162d6a490c7b507e5247e1348265066d17962f28c5090af2adc61283b318a90c760a4831c8d370b0c5d945ab8d36215c2a285aa923b40cc32990308c2f185c5f349199232196c3298df8923337dc32b8dfe8e331c645f48c2707562ae2488c7b318a1243e527834914b1243660f930691f7132c29948f59c7a196c32b909291e7314439c8c1891df0cd406f48e1a04610f46ea48d58a6a226a217c42f1bea422c21a90848e931d2455b48b798624ad245ac01705ed22ce2ec8420916307a448c47778b5e1dda44ec013001608ec85f804a91374ad48bd489986023efa442cfed1d560c147dc485d947a28041e28a5c90b31e7442c485794d2215c52b48598a6e3784209935c90af0b0c51a447f88fe5252426c1e92989211e52b8207156d079634381e48b5716ac5dc471b82221c6a3a4c74915951dde2d8864a8e930b0c54b471b8e364b3a2dfc6b7233113463cb879d0b7e1a4c268801a8e3716fc17a47198e322a8c1d28bde8e330edc1d08ab081bf1e943cb87a30f1e037a34dcc9318a60b0c5e1461797f60b0c5c845ab99020b0c62444cd91fe11da23ec68722c50e0603c807704050df673882851ea50dee005800d01990b8e02184248567181c13e429f8106080a06fd19504990346a4f824c812b034402a809501be28d415c8a6881a30344a1f4195940604bc521414d83ce498204ac19500aa053415a82e318a206541718095192509be28785170d0a1aea0cac19500aa053415980d1163108be28681130275079605a8512803300648fc8d9883bb152463b4195812a015406f946b01a30344257819483a73a2474586e91d010656068804f0456457c03180fa82f713242ac416f8d3e211a0a6c2e301be2f040a6809502de18a4a4180d082df037c0b78bc282e707a4a60416f82de0344257863b0c7a037c3ce8ba9152e2ec4491820f06c2084c052817f01fa03ec2a6855b1b6607e402693c70a6a2ee20b7c0df040e01545d48bc506c20eeca3b886510922e44093947481a305bc0688055056e255a0b7c0df01a228d20a6c0df1785034606f805501a205341668f32829b015406f80d128d10416009842481a3037c04a8bc3012a015415b89ee8173049c10387ab0d3e1ffa04ac0550f1e18bc06883e30566041439a914f02de18f40bd8659229a0cec1cf83cb029a2a845f78927124a2bd45ee82070b4602e4a55826f02ee2f442a68149263e1f5442e87f3070205ac3bb81290129053606f810502f645341e5831f073e1e3c32c833b02de18ec31e914f01a2015402787970f3a52fc2a681731552244455f8aaf0d920b846cc938110a2213444d8857029a23bc5638ac909ae29fc26994a482e71534093817304de049c0ca847d125636aa0b9c2070c7a0f8c601892d185a05246cc85a3017215340b587f310961f5495c817302f20a6461a9457032b04fc2ad8e8682f705bc31e8639020a015406882b701be27642d180b9136a453c02a82b712da081c159897f07c60d6c09383c102f60f2c18f89c704de05dc0ca8365137a052417081e510ba0dea0cac04f244e3a020bdd14f12da0f0409383e30f2e1e3c200840506ca079c4de817b063e271c13782e11d0630dc797417b937a05241ad82070736463c13e808705be447c2ba938113ce21440bc81e482eb4ebc13e416f820a453c02a80d105660b8c06f878f19b619648a6833b073e0f2c58b8acb17f630e4a55826f02ee3064170938110b20dea04ac6c907c602e498f883311d222d414f80950de21c6438d822f0b8e480a082c10501be03440ee9147073e1e3c32c833b042e18f41f18055009e1e5c31794bf02de42e40ba8bef17fe24a45ee8bd10b46) (ReplayFast.packedGroup 6 0x168c21d8ca5007e34dc0348d150dd2096c2f880d9117d096e12d8cf481b3223406c84a68c33488c8c58d67097a19442e38d550b021cec6a686191a8610ec9758ca4897b35846b3849d231612f4233842d087634f46528025007e22e46a6851f26264e1c2ec90cf0182019a45cc43b194a10b469e90c91171229601680a8897b462c6b384bd09c610ec652842d117234f225ec49d114a11cc8c58d67196e350ca12887f0fa212f46a684f9261a488e2168d3c914b359c8c59223196e10b469e88a528d310ec65248a588c635542cf92eb1a9a12f444888a50b06066ca3552eb8b3e168428f938708a231fa911c4631aaa13dc2758ccf1a9a10b421d8d3d194a4bac2dc9312a323009c911518b886e35426c4c19b10fe229c2c145fb83e214ca227c6010b8101d62d1859f00ea17ec22748b9807e171c67a865b1a6e3454374825b28d201a42f888b90202223ca388d4d2626147c2dc85e109ba46448c58cdd1a0a333c08183051b1151c62cf85a10cf613bc2628ccf0206505a034c029007e175466e826500d151a601f8d371a2a51a46a6867b097a223c46c86a728d74e2466754698b42147c6374d37805234da864c4e3007e19ec25e888f11b200a49c48ccf0d4e34dc68a46a786161a9a30cc5f5088e432430c53e1888e4f849d154678b46168463093910c7a1ef433654658f7a1b4c383544f88ca350a52ec1bf14b950962d1859f28495116280919a9b130c646c453a38b3e511225ec59f0b4219ec25e40d981b233d22c0c59f0b4219ec2758581274612f22c0c59f0e7613ac2c0544b870203bc4ea54458e761602a14c07700fa433a223c5a30b3e17d4223542580e21122a0ac19b0b0550362cf85a1021212fa9f4c44927c321bc45053a78226006a173c67f05cd47d63dd8400a3a7474c2d791f4a703128c5f7482b843a20aa9bec6ab0d624d729afc3e90daa1e9a7eec54d1fb94b6616692d8a6ab18fc849534380924d0a850c6d30e113d0e850824c9b733d0c7a584351b714d264bb805914154d0e2f08424a66b017402d894ea6671b6c29a53218826132c8d6528387164a0a983c63f21ba4c1c155469d8d3a51ea98fc68d0d121e9a98ec6d70f4e1a3429b5307818609fa981c6830d021e9a97ec5cf0d81130633e810b1b12210426052dd8e4e0e7296cc211077a0fd268fc137027246b268ecd1f1a3a080a966c6d10d9e1702959c3f703c221943fb9264a54b1ef48d886cf0d561c22945c21125154a5e369854f0e0d4a2e96680e4a5030b645de52158296151490a52678f7e1962932c20d251546068c08bbc8f0b1edc3b546658f0a1992930c2131b4e48d63b481c8a4071aac8a151ff8a5a011c21351f98da614d25dfc353177d47762db85bd23b920de2d785b3106e4e9c8eec4df002a109253ad1bf1f15269653a89a4a37f3e3c21e8dbca37b180422d5193884222cc4f2c5dd0f4d273e4f289cea2df49ac15786491165451e00d91ad007a0aba643c5e915ed19762f4865d178d31ae643841718d5360e28b8d830a1d308e1d683b918452f1e3d88bc6a27b4b340714b5996b22d02896c5b90d7d3ad62e593550c591c5638a87429327264c75a82d9059a2dc24c9c993139927ce4f982cd170942c6858912d167a0e845a9512d876a0e8c5ed50b196be42c45f1499393ba0b3c4c94eb596be3ad4621512996ca097c62b4815902a2fa416889b0902b0b3c40a510d8b720b8a5dacbb51f1944062d785b70c592cdea1b8b3726be2d0a588cb110bd22c3a47cc209078e023c47c50d18bfe18b2855c5970ee5428e3cb878b0cdd427e2c98772a13b42947bb4875a45a48d443a88329aef35dc6ae50938f7a19d2846d42303d643727f9c19b033e3a3a5b6c40f1fe5215e5b68856a10f322c64a857d1595281e5038ff8826b008c09a5085822a42aa779c6071de524463d88910a0931b549815033869e4e02818c5cd22dd135e36b84d68b231c942c84d9d8dbe3672802c5e12119210e1e692969043087c421481d903a20824d5c03f135505f62ed817c9ffb14dc2ac4ff38bb21702375cba70dd61bb47da4fe5a09610c48304823807e5002130c82304c13f7e8c083f09f7f17642468db29ecb1e5c3ce853703e215c272ec4ef1cb9388e7118e90844f17341134bb59d2213dc7c942bb85760b545da4f5386be29aa41ec0bf01ed091e2ed8246905717ec415883c8cc7198c5de4b138a7e2c4a779c5db288936ee6dd8f6f04b23bca56bcad714120d845704f2f9ffe373c21d90069e57145c2a34f1f8bb2121c3254c0d874a3032778c4690edd3b16470901e9d5f198c8ec4e8b8bde17b463d4663a37a198a741c07526412b9e5738b0105862c3a738cffd09de3fca736cda31be613bc6f44e3d9f263e2c27a8e909c473e4c2778f889c133e5c6df84351f4d380e9b685589bff3e1c6fccf8f087636f26fbc84d029a03fc9ee82e29beb36f47c78de1886a3e0a6d5ca150a9a2c6266dcdb91e8a10ec7a54c4b9baa408c21d901a987b0a8c1594c3ba8022f1400a84de949f1a445274c358956395a30ec5f7051a01bc30e8092981b303455b4c2d9f163e3c2188f8297773e1c5dd8f8e983f3c7c1468f7e97170a2484e8f2a908f2e2c42344418882288a606cc25075e2d8239bc4410e6e28aa503cff1085a3fba3ffc34f0ffd24b6503836112592f1e2f48664978b))) (q (ReplayFast.packedGroup 6 0x76e425885503b5111e02c816888270f2c8c7441183d244c2207c6b50d5a170212dc3eb0c8e1e9a0c6cd990ce906262c691e480eb06348fe4069962a16842d1807518c201a434a878703b2078c3be934324f214e40c4854f14be319c248804d1c420cec1a78d9d181d062693c806903121bfc2ad418980ea2c542d184911b6616e441185a118c249e4292851f0312167c63180690b3a096c35c87250b1a1e9c0fa814484b72c5403a85a324f24d0c2d08c6100d21c0c6ce8d1514be303c1a08bee831316bc03a8b151b66124203ad279031201d4034849d0dfe3ca40d2c75922b106262cf8189034a096c53341fb842e0ffa0d2c18900ea167c0fd840f191e1eec3dc8c4d034a322a207c1fb0312104c475886b0b3e0764208840f1899104603a859f0f82322c30a8b7a83f7062420988e311b601d403486950f06167c0ec877d0822322c25281fb13ce1eec6478b7b1a1e1d0c1e38ac888231ee43e08c8f08223132209c0690d2a1e1c3be86f1086e1bba208c8eb10d6103e96f8bf883f70624371807500d219342f487c30eae361a0d2c0690d2a1e1c0ec877d0ca2195c227418980ea01a42cf8c8d0dfe49e203ac0690f06076424e8075034a124c2bb81890b661a0c342868103f6125c49a849521f6222c8858fdd0a66433c28284d30c7a2b046178c750766129422389db0bd2196c32885ed18ee486458692c9188107ee03481890d0a124c0d280750f0e167c2ce877d093a1144639850503f612347cd4189834a12742b4840f24f206249ae84510c31062603a8069092649e42828569093a172c3398c7508a201a42e585770d2a1e0c0ef81d9093a163c2c68475158231e40458189078a2fc2207c4130822103c3944569892601d424ac0690b3e31cc2829278892749e403481a50b3e124c3be878700ea31cc34a81d903c614e42a78a67191a12445fc804d06b638820fdc6af0d5a4c0c0fd8bf9191e323453383e50a7243146264493834a1274228888d1172147c93c41a5834a01d42d08c6f0b3e168463f84510b3e168463f8069093a223427d9278834b168403a8c6f0b3e161c63f4189834a45b203ac1890dc6138c03486bd0b3e168403a8c7f00d212742c6859f0b4231fc39284e308a24b0c342888c831f063c3988398831301d42d08a6500ea4e442cf85a118fe01a40c48ac717ee04b424a8c85217a4cac64d8492892b1cd42d0807500d24e440c48ac70b3e31fc27184950d821a0c907449580d2168424e85cb28ce32046b086570ca233f20c4c5a117ee16840c48c4907ca04a40c984e30d2a1e0c0ef81d90efa04fc2498c85078a1252249c5a11272167c63f859d0e4a4df49af87a7182a1bec1a08cc8831304a40c985a11272167c63f84e30f0616740ef81d90efa0fb40c48c850e4a4df45fb813f06a6326c66486fb0f4d062634a8495078a0efc5f2407580ea07fc0608189092601a42cf859d093a24f44f38c8d0da61294645863d26061e9c33685cb0bfe170420d8b148927167c0c480750182279c2718069093a1294645863d0926172c336449383fe1674034859f0182279c2528c8b0c7a4c0c37190e10d711246a348d5a889f0fdc9ac86ee8313138c0c485470ab635420c4c189093a1144249807503e647a40ff859d00d24c0c06480c103f207ac36991230f4e1cb422785330ad211cc4ea918a889f106c20784510a3e1c0c446858f0b82172c23a89d5089e312c89883d4889f0e7c2018856831301d42488b1480eb113c24e90c924f2113c3a2851f00d2127403a848d111a16348ac4075889e1e5c93c87450a3e12342ba8189031a079c324863d0c821074207801b00d21c0c24e8d15193a11d42e5913116da1a1c03a90f919d72ee46284c9d804a32745b69469088d32760278df88e8b12745cc44958afe1d144ff444f893a138c64e844f219e1254207863d0c8201a42cf849d19162db425285cb13ce11d423880a516f62b242cd937d0ece2fe464683c10bd234d2227d279089e147c58a4cc18c8a106c24c4b15a446356a227c4e324f232742ad80690b3e12743818a671982126420d844f0cda322c25289e717f234541a0835706a6305c58a94ab18993306246936d140e305c1a08bf8993b49e4034859f0b3a1a1c6608ceb0e062fe487c8a67182e0d0464e8d21260610b42468d1899d7138c2ad4cc1893a125c867863d0b3e01d4645444780d21a143438679088d01d603486850d0e19e422386510cb6341403a88918b3e16846a18d4d196e042c26290cd284901d62cf85a11122350c6a68ce702161314866807491234a6c67f44478b3e16846b88d0d1af6042c262889110fa111c03a94251b0e33ac94d8cc0889f10442e5844e83f74c0c342868103f614ca93ccd51086e356a8fec1890035462e6a884391949442e0f881f9269a15d2864c451219d3f760f9848f0ae93e6e298852f03f21e7424c493f869e3f7249ac493092a1e740fc8536917f16845fb48b9892612543cb9278911b15b42b787971f35222e0c791fc89a7127449a8c790c321c949ae84d30b1a15b230cc493219e147c20d81f30c3215d2394c93f09251866394872d0b8112f631e90ce894f030424c406980d2356a12dc35b17f103662d1859f18c501a630c9223097a01a465b944f0ca2168c223887b0876222c65284a7007e00948854069a446359c25e86510b8e) (q (ReplayFast.packedGroup 6 0x44c2a52d2dd07a14b663d792d8a93b02cc94554998c66198a198c33306621e3420847438f5a18543a152e1872a079c9708396a92f0dac035549585d60e72a49c51f24d55246522861514914ce637c86ff0f4d142e143850aa1e74ce407890f3007600e4480548b8cd219ac9814e979d2a267c74b51ab8f3a1e3c38350698da2178a825c42f209637942158de6a09710cc21c904a9d7b139c83444e589e213948374e538af615fc6474495892a46aa580ce53205e066c75e49dd82ae1b7c5698c30939b277458089cd12f9521e0af81631b7d47263da91c8a903375421a9022a303083c8c093ce9283084c4a0547f8f7a46e2783cf11086a3c1a7f7cfef1ff210d46e6547b88d6071aa3cc49b096151de3de8708a8eb1b5448f51658f2e1dba861d0c322c9470610991c0a8e71b5419b46f18d920d2437854718f2a1dbaa36c5e91ff124fe3d885e9127d51a62779026a8cf1e7429b544f8b2e14529d3c7bb0cb14e462c98470a6f30d5c1b18bfca6eb02fc67253719dfa46329acc43720a54d460fb87a6a69b1b54199483f86320b9c41f90c7046520ae14c882aa67b060c1ca532d8b2a14322ebc7bf080108ce2eb8232a6571c24989c7950ed94c2623680fea60b154c46e8536a36f0f248db52ff8656092a975c215258d4afe10a92be879f08541e7918ca5c31e2c20245b58f760f2ca5d918e802316d400852c383e207a40e55279a0f237b421a9050a4bf032c3ba51b7a15246da91bd2f5039d48d61b38400a4470d9c36a833503d2101a90cc5af0b721c5a90ac7c1245e3e6c898520f89524d0a902c5930a2947f69479401055d1d463ae87510f4d47a62a68a42a3cb172c87051d789564d0a8dad31f09bd0e36575838d22ad462e28f8514a2ff177436f9310a2db12bc90d515196aa076c5a444ad818212b407e51298f6e1c2438786b30aa5448e2ee86d326210a06305838b05012bee1a9834115f5445e9de8338903b161c40e510b8bfa17fc3d350fb8702522a356c63f0d5938fe2ca84728a37146c71f4971877625c24e6c2d5139943868bf85c10c060ab2502cac3140a04bc52250cd8f161a4a862d2450426080c07e809b217d407e3db870e9fe717f430191d49fbb16c49964f9ba5060fec3d3496f92de0b0454c4f2999fa047487742bf82a20afa47dc6d311f52c3e3ce878f0e1d27ce35586b10b8122360f582ac8b871efc446425fa25227cc12f85c293bb27747948b0e9e5b407c75d84f5204d3ca61698c4296030b5c16c8b00923b429448e4e718f764dd2715ced709e23b426ccc27d04f2361e30583989af709a49704491892227ba6b8c4290b6e116a6b2c5930a2d0afe369853285770aec5d282bf1885357e3de818c9ab30abc86e8d4b809e3e72693c6031a4d35060fc82ae9a6b19f417446ad8f7219d21bcc28f0d5909ce3c6879d0ce9001e1bc800704e5349e9f7827b00fe0aba690c90721f134662a2814b222e4852686c0bf055d340e30191f2971718a4467c7b92371197e467865e91e30e7c70c88f1171533fe02a866e92e733fc4b9805d129533fe02d8059141133f636f946c905320a49bc48399f6e38e41468f2c904f1cbc1ce42dd904e20e416e4cf389024d0a672c235055d33368eb80e09993052499e903295e32bc487c4cb58b6216f43604c9d87ce07b40fa83e507a248d41e94c9b85324fca645cd77260531fe2d39236989b084c05292fe8e3f131c38f4c15a4660be25f2c4e3027e2ed25dbc1570dbe43e419c823506e92d8e33d810923692c8e86b814096433c747ac83791ecd2c564868a6e83af172c11540e7804e4e9a070c0e103ae039a563c7b110ca219c47288d30ccb199437a499f89e613c474e493d856e02c407146738c5219ca49cc7c1080124d69a18c3091c7458488e48d18b5e089245cc5af0b721b020edc3ad03b50a7e13c807f053d03960588635053a4814072488d86ce1b54387486b9ce23ab242aca4f26d91e1e0b6820f24bd0b9e08582e68f071e5419a4759a046406c21690168e8b4544101465b88e646f423c44418cb6110239bcc31200a3672189c35507721a7c18947298daa0cd238bcd990cdd08c69b882308127035404946ad8046066404b466d96960d1c51442e58e2e33cc39482c307ce0fac336827b0b7a0fa413c801705f2340c3568d5f260a32d414991831a82102c2f9824504361e943c98d590cde175497c85c516962d5c17288c08e5333cc3568d5f0e52194c6ac472987ca33cc3568d5f0cda4c1465a82930f4a1e4c3378b628e2f0fac67986ad1abe19b49828cb505260fa459183e704f616f413c801705f2340c39b8b248cdb1ab46af8cf307ce0fa41f58ce50cda0a1c5928b230e2e2c8461b82e11a051c5e38b8d2707d20fac59183e7164a33343948d030e6f0b8459047298f360f9c3c983e907d60f9498493511a9635941e983d109de1dac2cb8b2a8e2f0fac1f38b2507ca2c9c3cd8793073e0e9c1bc8b331a064d443b646ad99e60f9c1f583e50d5a4c04672866d05062c9c59283a116411bbe00b800d02751ab669383e703da07d41f2938907a60f4497a92348cdb091414c8ce48cb70fb439b4619a1ae505a2b4c20f0422255a269c637176d12567f98e05033a38aa249c5150aa512461a0899e87bb1ebc1aa83dd10ca51cc43141db86860b8438b869f03b62342227c7c10cdd) (ReplayFast.packedGroup 6 0x3244654c3df1a2d3246873861b0262355c64893651aba329c21e8d5299230c146b44c89801646a2124c00b04910f7e30d830b07be35dc6b443df99121e7c19d87910e1207f4116833707bd322630d82fd045a0cec6448d0689a70bd4259c00f04550f7e0f790b48263000c1ef85770262145c3cf84d30f2204c438493e6826312cc098861b02be173c9eb8ca68a23108c65444b389a6345a098c4b3194e32bc6bb8d5d09a6186c65d819b1a2e095c1ef84e30f3e07f41168337004604c43f788112796324469f85111a0d32ee65793b5197132be30d8d5d09a61e443cf87091a2e33b46b44c9189a632263cf81fd066e284e34385a5a7c60bd2098c1310206041c0848d851fb6342a288c319046512ce30d84d307be1e443cf84b31a9e14449a587088267041c17e81328a23169c2ac92b51aa512ce0f7804d09a604846ae85770b4e07dc3cf85a5096614446bb82591426157c6a28c8922524eec9cf4c899aba169c2ac93a9256a10d46b54a1389a635dc11685a504d6284a288c4d307be15dc3c885a70f3e1c242ac851098fb4ad468e4c6d814a46ba603c341180d3086013813a89a7134c66c84d3045a35746b78d00979310f46ae49e99922169c2d48d531a7e10f49c38ca6927724ec6b1499d8c061d943164801a8c216a49c0898905722672269c20103de200413489e9194e134c07b8d690c36000c1ef85770a2a4eac0fb81ef039232e40cd8cf71a0e0354182896289a7200413489e9000608043d182af0f3e07f41ef85770a2a4eac19c85170a7235743cc879118fa1274236876b0cde358c67b865309a61cec6b444d38b4e16a46448c6d1792134c6104c7d80060f7c2bb851525ea15dc2d385a50b5211c4657807d0b7a138400a8d7127e127a6400861b000609a40f78201276a03dc653857703ee07bc0e48cf71972066c06a896c919b12c423c48018aee16942d482250446458440043df87be2fc44f488cd0d9a186a617c6cd17e123361ef8a608d9b049c56043df87be13b430d43df87be465c6a743df8d9a15dc3cc87910b4e16942d4876b07be46f400b84db119a35a42758d4e919b27a43c887990aee1b343b5862907be16a4233845f158208040f78c5d16de30bc88188cc985f08040f78cbd011e233607e89da8d9b27a43668cbb18f11b362d28e530d9a15e456746cd8b4a16767298ac88ac315e42bd8acf0c522b2a1efc3df0ac2353c9c58cd08ac313ac6b443df93d231f456085a70b5231746378417197631e43148c7516de169463985611a0208b43668cd30b52317465d8c790c5231d431987990f2215dc3b7839f0c22476c62083cb0b3a0f7c61746cd8f46080415c82af1765167636685a918ba18cc30887910b3a1e7c46687b118ee1c246b9c36b23d91b362d38c6f0f221e7c36386cd18ee2b646084cd38b52127c62e4cbb93d22b042d2857d18e531f64f492f519762b040cd813f19a527a64f4939d250a35d4a6385770f461e643c893b90ed635cc6ae8cf90cde1cec3298c7ca50b15dc0fb81ef000607240538caf1aff16c411549e9a99e11142bb81f703de000c0e487990f221694639855f273a4a146bf93b9299627a2942c5a70b4a4a1426c54cf8aee07dc0f7800303924ed4a63539d8aee4e72a66c41717ed532e3b5873b18f1531e0018cd199a213dc6b454c586a6289aa61c2c31d5d530601980351a0152fe6a793ab1a0d1c8626f86850e421dba379c35b0de552f631086270b8152ee311862b2599440e2518c748f67083c3d990e88d530f943e0931e800f19f42e4873d0bee1aa446c88250202001a5b1c30b02be2d8a298c2ff22064ba216ec2dd02a214c2a5ccaa10afa2fe25d5c725175552d667e836ea1db163c0c290eca7fb011c9fe48f98afa23e2a59d1b1039152b610980a50b2a52a692281c8a6fb021c306827ca1db084c876535d8192006a36bc7670d0a39148c742dd8a5e30c436b82f484e30a1416e8270a5434b44232888a95e32bc49a18d9c9c6b1e743c787089abf04b41a9853f02964a841f84bc7841a016471a8bc693cb17644f240118022357a870c01121c1431600890c4a3cb00448f249f3802227ca90cc0112431199e008866681cf0044073440f8022103a38bc0110e2d01d60088074831b00440c651478022451a68fc0111a3d491e0089246a48b004492252a580224a92966c011259948060089200a6af00449be49278022249a5cbc011172d248e0088922a4930044924489d80222272967c01126b905fe008817ea54f0044967526380224a9a895c0112255492e008924aa363004493151a7802246c247bc01111ed45160089144a273004489c41d18022074289bc011226d42fe00890bea183004486046c380221b0a00dc0110035170600885c0935b26b48d344bb8cf6237c9ab84ba9043041c33e8820a9431e5c33a535183ea4d420f2c5b303c93af62788ebc993b4bd464e4c8b848a322a5adc72516b5525626494a0a913061ca4a48fb8a9e23ea91ac7bf2469339631f8ce4a5031c94a44520384224a028e9c26523a546b636792029a8f01a46a34da9802246b2479cda911e507962dc81e4a78f150c9e346eb86761baa496c3ed125927fe10389fe81730d0c05c54a18b725282651c21d19452c761a78b1c8e730d1c39c42a7a2920a9a3a3c0c1219d197e32f8746a49b1e3c92654a783d6)))) (q (q (ReplayFast.packedGroup 6 0x275a766c79d0f1e013c04a85fd1f3a27cc3844d8580f618348c192a108b536066ac82af0f1e1e5c04a864713e63bc26bbc03f268647f2353c3eb0b9647946b5862c808b01ec35381b5008a1e7a6bac159040535c639c89be9a9318943dc8bc90e9635226b7d2cd0b5535ae3ab884a9ad304440e54d63864e34026aec84b0b81355e29384229aa7085c07e4d4f807e275262bc63b25492eb65d682b918ad352630d85c09a8b4e0c38685cb259934fe088801a92d712bc313801092c71cec3a08f80928f25ac4b1894f025e251a4b1c129025a258a4b5c9551366049c4b540dd81ba4c9a69cc21303060722698d4af168128be87a80a88e3b2ff438e8a2e9a2f345c4ca465f8cbe4e7ca5c834f17ad197e32f8a41869e2f4232fca2f2922292452082b90c6a197a697d1e917f934b686085369a5702141014d2580ea15c25f4c2cd05a22fa268ec2af0072275258ad19d148d243e08a8158921b24344878b1499d3086c6744d1789422da2689c09d0d85344604e801a9a17005c3334d0780ce00543334417882e3e5a67dd32525a24f02634ccfb18d134063e282f499f7127c64a4cf9893e2afa67bcbef093e2fea642c543190933be304845a99d317d420585c90cf644448844cdf920e477c89f43d58a961dac1f383d48127007c0494cd39fca417a411cbbb104637fa668d41d072d332e1b2826a9987084c3d14cbd86d651dca2486d10d9e52f496d4cbba33e180c23a418b84ea062c91082ac99730e0c4834cb38cd605ca020c0450082080a656c1ab040532ae01385a699533b4476684eb1dad329e39383cb0edd3286802931906d243e224bc63d0952433c24b948486530f941958329136e2b66041820284171b5456c41a984160d4c0d44c9f842a060c1e481c6992303cc3cf46a9840649142d3400380061aa263ec00327f9279600189e498b3000ca594c15800643ca5e4c00329152e4e00193389647000c87d4b138006442a4f4c00323691d460018750936f000c7cd49a7800648524cbc00321891d16001874492bf000c591429f80060a7a49dc0031829096e001825a926f000ca25461980061862480c00326390e0600183809157000c98f484b80064c0a422c003232520ae0018f429033000c9af4801800650623e9c00327e91c4600187108f93000c9bd47c5800648ca3d3c00325391e8e00192a88f3f000c89541178006045a3ccc00323611e4600190da8d4f000c4804677800622aa30dc003232916ae00191448b53000c89345a7800619da2cbc00321ad152e00187a68407000c101417f842605fa1bcc1290a961ffa174c003263e3162118ca1516262c32100c003035619da0fec00327fa10920fbc0030e961d5c31191950b8107be301827b26fa477a001c0030b4e16a49c382311a7d04c633f82e880070de409880030f22169c3cf939b040207f43c885a703de07dc3cf870b18f912de33e8319287a434c353400382620de43c8879f0e1204c40018bfd1aba1ba46b441319aba04c46ab84b70a0a27a225bc5a70aa627a21bcc4b719ee08043d18263055e337c6ae80030f220de497a866f12762e4c14c8ce90a2349446624379896e33dc10087a304c60abc00181311aae1e440f780f706f211a46a48675100112de8b091ed06f3329c65c8d5d00061e8c100879103de03dc67b866f127603544db42b18cf624da118c0030b4e16a4a668bee800708c45e480031aa508c665490e7194d000e1588ca9000643c410087a3055e1734115800d253235749f581311aae0de40e28cb919be118c1188c911ad233dca5f8d4519d2171c33d840d050a20aa1efd3a104550de615880030262355c2d381ef06f10ac61588d0119ee1e443d18ca90cde3574873820103de329c49d8d6307be03dc65c829301aa265a1efc2311ad23244a5f867b081a35742e393eb0262355c65e846519d23514143882a86f31da49e991ec85630ac420a8ca90623439c9f842b1862232a43d187910cde439c1584311826211a46ab42b18262355c10081ef0b523f242584231800604c46ab8ca926ca27a46ae40378b962672001cc910262355c65d8003096e4eac68840039922341c3cc81f700060e6c1188cbb006e439c65440379ad2357465481311aae1e8c10087910b4e1a1c2e793bd19860bcc00782b104520d941b4929522c614142cb876314ea19bc2d587190ca63602001c2311976000c0f781f7197a071c6b485cf044a32e46bb8201195207bc6bd8cbd01ee093c10d861b2786169c2d48023062232b46558c9f081a042403883790fb61f1401880370a210c466bb8d5d27d6186c9e194c107be0c4467c43df8c36066414780d512bd0c46038840b0046086c3438cfb02121f248639291062e1692118c0031a5e332c206810919a232f465993c31a5a01c46548003199632ec69c8d7b1942008464883df0622211442586870f4608043c885a703de35746bb93eb2982096410d82310fa60a5c40c9291062e49c417a8017253219bc677840501ee269a668ccbb1a72173c3438ca90262355c3d1879904021e442d381f707364ef466182f3001e0ac4114836506d233bc94a91630a0a1d8c698866f0b5532f60168ca90f46080411591610b62098c1578cc49977186c1868d2a995f005c13f4c9199220c0430d4c9187be186c1828c911a2634e46bd8ca11aba349421e8d309923) (q (ReplayFast.packedGroup 6 0x1092204c26321e60a0c2e6822b001a4fbc1e683830e6a267400e800b22be494c9c4824f052e02fc07d8d0d23fa117c04a89810dc619e475484e31ca21a946f78f070066086c73190531faa416c2048a73020e516a352c8cb1be6171c35288d910222f4a465cf07086a4fcc82b88170b8e232a728ce511da53aa67a08f3f1d523b4a7a0c86b18813cfe7288ea994aa0b3c5024e519b4610d47644e1f87a20f6c3af8d0125b9380636e86d90b81377603a857285f316f417c4dd98f6e1bec12d89f29b9718242a54c7b9d520b3c63d4dc985060e7c16788f29b1f151c26592b49b0311ac2874d078b6247ca5f9c6fb0e02152a479ca6911e6324a4e9c4f720f514c633e853090a3097c4a98dc910a126ee6868d0690a315345f989bb11ce4ae40a489d310a21fec9324d719a4e0aaa64cc6030b81302600b8158937726ec1688c0899171da41ed4c7b85a22742614c3eb0c060a8c6e54bf385060e7c16682cf1ae12786645915c8e8b080c2ab874502b2045c28a49df8a960e743e286e0936730a40ae89df05a231ea0aec9b305a205745f949b393c226ca614c69d185227dc1688c989ad30fac13f90c1121d358e1fc8e0104ea07241ec4c298d421a7460082d113712fa63d381b7035a35d25c6c38901064fba487c389040522361f5875f0c4618ac45585c090d70b3c63a485d928e0b443e7cac3140a29821f7c7530ebe152a148c6fd0e0a152a141c3ef05220a0c8b08f3e8d4f013c15743ef85220a0c8b08f4085230a0c8f6428f85722e32141c28310d650d2141c2910b9a08ac006929910d646c414885cd0456003494c886b05060a3c70f4291852221ac79f83ef0b9a08ac014800b052209ac11c86a7202e312c388c4a908491a9e1f785cd045600a4135823900164e2414883eb224e1c4476290171896524c212926b203a452406585250c0643cc3a886a70956465a1f7c5cd045600a400e800b27120a441f5886b04c64a3c1f7863f14b6437469390fb1d8a405c62584250846117c2ee866b08d2147c8ef854b203a0e4472887cf1bba30a46ec855f15911f3e78090191d7640847e0803300e213b43e743ef84c64a3c2e6822b00520a4443583ef0962312a148c86b05223d021f7c0bf01f63fcc6c042918b9a08ac0148291051e0a0c435826b07de21748a493431b1d21762e6822b0052390c31f893904d608d411c800d07d6180c9f785c10e562174335854b259a291a42ec5cd045600a41358e43127208d49aa8a4687df0a442e6822b005209ac11c828f10d6449c388885d22122fa472183ef12ce0f044d8485d846a08e42e683eb1fe6372c5238e428e2347d44464291851e0a444358e6510d60a44147826304d235a41f585cd0456003c7f2863f14b6437469381f303d643ec9178711121e0b341f5863f21ba07cc38881eb245e217402c8d948e231ee46b187109fcb21ac148828f04c609a46b4928f0962501472d4d699a1a02fc07d86431b02399268ed0f90ab121ae8af85b110d6331497a914505060a447a6486ba2be013c2d892f5005a504c7f280a923ca21ac338866f095211ac68e82652686405a68ec2af0cce4c1c0f981eb1ad242a2435d15f009e3f9468e8fe522be013ca09802d01524bd42d791e523d238dc1f593b504d6451462590171d8a08d4150804508d6524c28a8a5910d6264a8f4c26304d24a3c15782e3202d47968af804f1fca16bc97a829123d219c425491e51a3a09ac9a186e4a3cb098c13491e4a3d30a448af804f1fca47a468ec2651a3947a67f2915f009e504c01680a923d238dc97a826b046a29647fd51e9a2be013c2d792f504c609a494791e5855e0b8c3724fe5a2be013ca0983eb0b6216bc0168d0d23aa02fc132823723e6006c0c38fe51896405c76280f3151a080a8edc149189d3f96016915f009e504c68682370036098c11a82650522457c2d8804f23aa47cc0c381fb017e504c1f593b525ea00b4372916f2182080c0798213232a11943b991db0e1a23eca49813f12e242d47f28ca8a3b7291c7fd51bd8a4a1b82260c319098107b60f681ff01fd46d607f81ff1bed2e760f88923053d16ee2118db30a4e16ec1014a398d864a9c04442b5856a4d3c5ce834714712a6615a8a98a36339441428f3c8f4b1e4c3d2866ea31711ac2ac918b0ab537c6491839a8dcb41fc3728df09ffb2aac7fe51a9a59a1c22446c3ff21e6223280bd481202d465e28a899328d232a28cad0cf1569374e75b8dd302c240228c9d0ff1b4d46162d885bd09a5451679e82872049358e6b1918e97d30b345f4407980f202a2895c0a9002e0e042938158a24f191c76651119c6a4b6a885ca5925b6291a884d0fb1d9a0ab4879859922074e240e750fb83e607ac9c481c6a1e717349f24ef18b5e092a2efc5df25fd2fa6168918517d1243e4878ef09b9735bc3164a5999d6254c16782d113760d044d8495392a60b3ca16495392a60b4452c4ba19b962e847f350db845a09143e2832f1626170286bc35b06a62eb2869c22d048a080c85f882aa18f1edc3b650c5809e457a85ad015201a13dc75b4fe587de29527e4c015228d3e6e2a7926a9e8707cc0f581ca958b1e543c58708956b4d0c9f84971956a0ef41dd8ac4921f0ef44b840a1817e0fac050818310861e8c92580412182243a55acc47078e2ad2022c07b008a49ea778c967078e) (ReplayFast.packedGroup 6 0xfcc28b85150a4215621f9c8dd0d4d035e1538b8b01ad05ee21a904d20ae13ac82840d7854e0a0c06b863f07d64b6c3de85cd0c064b342a5838b07a5035e153828301ae46e41e9838304ee1d14135928702f50f5e2ac83d682f7291c150828307a609d41ed91b90f161e34338863f07d612a49a183dd276a05ec1eb43dd948e386a1ebc02d06fe3fd20bdc7c90ab21654a0893c108ee06fc1eb40d7854e18fc1f58283073e18442e693890c062e341ed83d325ea08ac1c182750716002c3a2826b045a08e411a82a121c2313406b866b08d212a45e488ab0a9631fc9a1851511ba2c7a06bca470c7e0fac33a87a90f1a05ec34a86bd0d0a1654931885f0a1e081429c8ff101ae1ce44e883f310ca218c47288db07ba27dc38a89ea87bb0f7437889c282f71a4c0bd94430a8e3cba0bdc17b0f911ce64d88bfd135e1ce44a7474584c60dbc86e891503f2173419c878d23711a9e2a3917a87af07141eb81bb0a2a148c101440991561452153c28308121a9c46187451d5220549448f0725d60f248a7826b047235a404a82ad03f207cc141802d276a457c0df8da90b660bcc484811f10a226cc99082a71a15214679d82872029205635388c30e8a3aa420482831c7649cc135822d0472214440a82ad0f2e013c71a898111961a1ca0f481591e607e4428881522920a0c01693b5038a06fc6d4895314b23a044c988fb09620a9c9f84e81825a42d41438e809d53230c05f91d5218a510271dc6a711864524204826305560aa406394011a1736e414386e4918700a413288c305551d16353840905061d149448f0704d608e468592c703ce07ac156804f1c6a2604465916907b1342e63d8095055a030c4528d6898f747543c786588e8b1a9c204828307b61d14939826b0472232c8ea82ad01862294479ca591c3516968b485a491970254321885393e638d23a2c6a704c636d463d472f8e5e1702353c28311e61a9c1e4874500520994685474591e61a9c9758283079232449448409223a1d146b447758b9e3f749d8474591e60a0c35383c919224474975914f042a1024131928f00e6342c429800d005e09fc0e485b71fba109437282930b2a26cc73346a791961d1413586a7017e031c882474591e6232c94484090506099411c82370e8a221c71d85cf0456003494182a305420fac70d89090f7e152c42592cd0da6467c9358775096232ea71dc8f32512232c13282370e8a221c15084091c3624243df90a10e1249ac3ca8f350ed6363c56f8e671cc21cec64a82d113e135a64848e1a8e8b0a8c15083eb0506499c89a911d042e00b49da915f282632442d8846b09560e246b487452686226a6e4c02f22e6169c00b83fd2506152a465c8f305060fac1b5809504c60abc06192831a1a20bc94783fb21ce232a6c8ce1105263bb2699c4fb1a65342e11585b1009e342c13f48f391e631ea2b3c5672781363e14986e49a8304b48924d079a0e2c1248ac9151c0202546a083389a0f3adc1828fbd052638ea479c283017e1a9c7a088f3079a5104648cd0722bd23ce7a080bf0d4e10241f5828307a20e0c13b838b11e6002c017802d044203ec6c7826b045a08e411a82a30b8235bc5238eb705060f441c48dc914aa515c6484d8f817e102413182af0f3a02544c091ad1bb21a4c8cc84f9017e1a9c8fe8ea891e70a0c1e882751e8202fc35384090456173c0278d0d045a098c11a8237003623cc07d8d8f1fca1c345238d909fcb0a0c1e8838911620e0c07d8d8f023e3f942678c909fcb0a0c1e8838911620e0c07d8d8f023e2aac744c5530f6e42826c7c13f0226363c2c9850c9b1f04fc14183d1071243ac0a28c9189564f046e948f385060f4413a801b07160e241c180bf07d60e7c64888f30e1a291c7fa8d8f023e144c860853c91e7013c2d9828307a20e2c1c48275070602fc1f5839f1fca045c07988f307160e2413a838307d63a243b0858d0a96148426c4e89817e1dac74487b70aa93f9608f884d218211ac2494c91992204fc479d1cf0f6e291c6e888f29e8302fc7a086a780520994353822a9e8302fc1418f3f975e0f6a79bc7610a95374e2c984769b23240c5358d910526374a6c8d1771b21240e5828f370526240a79bce470dce392a75bce0705263ada79ad3f1096211743ba4e8987d64304101811f01e6147c26a8471253e4f021ebc38903620f5a481d2b72011102614185cd24a6102479a8f07224e240c15681eb22621d7c8af8e889e6b17349d78bd49e0f098c1b5809505553a2614185cd045600345ea800f00164a247ce862d21a20aac15685bd21e207cc0f582f5258e24241ce86bb07b2498c4d98e4e97ab43cc1e593ee83a7074c744416191b22dac5ea8161050a3642744ce89050a3842743ce0b050a3a1270ace43050a3cd20e9c1d30dd20a1470a4e4f9c9e0a1479d4e0f89ee41c25e9ce87050a383a279c4f509e641f25b5cf37050a391a46cce07050a3a02204d25305064e242e683eb22be08ac007840922922364893826b24e60ab49a181f303d64fc470f84690391236620491490b9a08ac005925304c636d4155940116d510262e6822b001a0a0c929938907d6180c879899d27de4a0c3af8769079a1024893826b047217044468c7f0a2a49ac7544409850643cc3af85cd04560034941800b24a60fac131928f0812232e5b586a593ca))) (q (ReplayFast.packedGroup 6 0x11a49c483db03db084c0e4415383da0a0c9da858b00e6268c0a981f1029a06c423684ab08d6302c1e88389070a342c9a1833882a707b41f4802d00e6268c143828f02a6055c85f807b08da342c21385af04550a1e0f683e9005a162c03989a305064fc40d0822b25ea16bc2d88df7198a084c66d83d114660a1c96e938d0eea3b520f6c283276a00b42c5807313462b94428826b04564bd402781ed029a06c41e8846b0e4e302c1ea87b706dd07b6141858b276a01cc4d1802d25ea1e6c11585b1198a342c2d7885f03d91e6e3c983e70f362d3a42fc0f3095607f20f6c28300e62b944d1858b005a214413592f5045616c46628d0b0b5e07b466d8df7050e084c1e8836f0e4e4b743db938d239e191c76a485180e60a0c1169319048a4fc4079846d1a1601ec66282790b6e0e24415458b80e6162c141480f865e0c9c13547458f2a0e1c19c40d781ae1d1238dc02f0e351f16a44801a8eeb049c3ba8a9915711dd616782b915251d164358c428c8f28cc52a82cf1585162e63683da8a3722c4a208213079a07fc14f43dd8eaa3cda0bed33f03d605f2194ce4705264022147c0f301d6080a0d0cedd059e0a3a0bed4850b6e20aa06bc2cf05722e92039c0d700e605f40d091cd00d5068606b817d00e60ca40d0806a8653035c0be80730bf2335c6da41a1a3aa36d410b8c7b012a191c2038cc682fb01cc06b817d07ba50fc155417d81ae01cc0be851b0652068228dc51b02fa01cc06b85f923aa36d442890f107b905f60be851b80e6452452d934301ae0f7489d83719b720a140f2417d80e6035c0be837107ba0aac154809503d6101c0d043dd80e645249a18d0a86e3035c8f6417d80e6035c2fc91d51b6a352c0be8d0a86531eec03983eb05061d4c3b2820b012a0aac156854b03d60cac89842cb8c3e1ee43128753059338042a542a78f2a0e1c19a424b87a60bb466841a1844a088c2d7804f0016092c155412b80261d12039c0d71b6e0a9c1ee828300e6068404a844f05060a9c03981a1116e44741ee80d70256146a0d0c7bf2446082c2038329070608543a783d882571f143ba81a1101e0dc416482cb025625621b8c80f0342217c095d35310c2089434f81270b9e04aa039c2a7116e44741ee80d707d60a0c1b888a92176162c9478073042a0894465c5af03f922a66c781e48b171f143df83eb21764a3c1ec838b0446002c352437398fa108a1b8c095089e146c1b88e1b11520dcc2c548a985920b2c583477587921dd23e2c3cb0eeb088c112800d27990dce8a783728b17217c1b8880f10c224241118127005e3ada1b9c1a10a360a0c1e4886112120dc43ba869f16090ca63df840706ce162c40c42c787f20ca2153c0d7054e232c03542a78f8a18fc1b9823f01ae0f748dc87b911960a9c45b8671050612a41639343084a108c15785b719fa030c9bf42c78c7e46e43de878b07d6363c3458adf22f61f242ac92af13ba399c39d8e60854f0a9c16382c913ad0dce06b83dd0f8a46e43de88b706e622a470d48cb8f8a0f74a4147c58f8a035c2fc83dd0506232c1e680a50b32460c23b48cb85060f4406b85f90f8a02fc14183830716232c45b8949095650fc15788f326862edc34585591b6e45ea4a4c0d70bf224566db80fa91e71edc40c48cb81ae1f142fc80bf06da214415788c3844608940058ef0916f035c8b048518c8e232a3e2c0d70bf202fc3e280a51b6e51023e2c3db0505177e28f88b287bb0f7406b91ca87bb43cc3e2863f243612a4236846905061f045c680d707d60f7410a83c90392508c9f78d27001a004c00b80c32686050435485df06522fa486c854b06e2153c956915687bb0a0c87986270f8a1f0406b885100d618fc90d84a908d2180c1f583d90716202c2a58e0106e2508c0f58d59045a0f749a189e119120fca42fc94905a2285a428c7c5017e3564151916d21e51f1614183d304ea0f6c5c680d70f8a20be3138224901718fc1f587bd259a152a3e2c3eb220217e405f8213014a356407e80f70082080c1258469029e3162345c539116d0f7630d824a854f2c24166898483cb396473184351b29035e15381e501ae296c8a581eb04c6508a01ac0350ba6202a0f2c2a7050607941ee91b90f720f4a2d2c9d321310f760f282a7050618a41e943d783d607cc9db41e5854e035c52d8239229607cc31f83eb03ca1ee496e91b90f8a469a0f2c1e5054e035c52d8235229607cc8dc878b073a447c3c6863f25b6030c0fc91cd2292442c1b7934307ba14dc1eb41e581ae230c0f242dd97ce301c52b41e5854e035c52d82350472452c0f9914926861a2c2e6938904c608ac2ff800f073a0bd488f85a505ba16f40f2870d163d1a2e06b9149054e296c9a182350472452c0fc81eb03e618fc1f5828307b617349c492f5045617fc0e4800f073a0bd4680868b0f7a2b4a2ffc5ff102b1cac2e0474580163f2239ccc7f0db6170238aca411485035e06b82a70c7e00a41328667234a1bc600a91048d4f16f413f45218a4214522a8c55b2142154a287ca0118b5035e153863f0506035c22785cd0a1e0f2c9d9450f8c7e486c22793890b9a1f041f584690952143ca11908d03d207ac11c934321c2000c5e489010a2a32f42a88b1e8a1f18fc90d844f095211a423687c127120fac1b583f91ac620bc4d392830d4a0fcc5e4915c87e7) (q (ReplayFast.packedGroup 6 0x4bac4d68783229e054c1f2854d0b9a4e2487983710c5a3a1c0c88fdd025a0df4a21815c83a701cc0be897902a6035c1f2828303a61eec1e58411065e0d941359131047a07a426986471d6e1e0c168835b135a488c1058837a7c64ef2168cf0505a20ae44a64783a8be371a3bacd2121dd191e913938d027e1e0c8e744d3850618ac31187531d9a0b22197c07302fa035c14181d312f20f2c19784d304d614a698c93171a15134e0a9807302fa25e406b81d3065e134c1b58411096222a42408dd3027e156c2a38ece89a7074c0a9807302fa0cbc208847508f24df42c9813f1d0d10462088528865f0a0c06b817d00e625e40e987bb0eca18ac311832f012a0f2c13d87530ed2054c1f2938906e23a1c4f2885d08121702197c36b2351074e039817d12f2054c06b828307b2134c1b281d304d6191c96387bf0b86488c10581e707060bb42e786c10a0a0cbc96788cc8c8f05f403989ad01ae25e4269836503a6054c70d90351b8e0d6c782410f805e489c9c6813b0b62005c086810f04fa0a9c1ce45299b8e3c14093945489a701cc0be897902a6035c269836b04d64c64454851ba2020342269c17d00e626b481a91551b8e3c142a68acb017230620e9c0d700e625e41b281531a9617349c490f30c5a43440e987bf1031074e03989ad1fba074c20891551b8e1a7c782835b1c9d074e0e988d8891f26fc15b8b9a88230b4415c8e1281a309ac2e680d0850f212c8b141918b9a440431685bd237a2c4a0bec15301ae085c07d90ff0956064406b83e5042e01cc0a988b1050605f41e4829f01f612ac1438ccb26860dc2143c0d7259202541f2821700e6054c458828302fa0f2414f914f01f612ac07b837126320b8c13585af0b6e16e42ee83fb244e152c876873282fb054c06b821701f612ac87f817d050e06460a980d707ca0642143c0d702a622c414183652956332c3c687bb26860cd41ec838306e105f60a980fb0956035c10b90ff07ca05f40c8c191044905f60a980fb0956035c10b80f7017602f445883e500e60a0c0be87bb07960a7c1b882e30d4a16dc3aa87250ea648920bec15301ae085c07b80bd21fe01cc14183d9050e1964135878b049a05f42d785b909a60e72143c28307b2054c07d84ab01ae4b2404a821701ee02ec05e90ff07ca01cc1fd82870456489c0078d01082222a4352838b0916123c5fd8e8714d2049c565448f857217a45e1448b891e122c73a448f850a0a4c7aa441197aa43441ce428782a6035c1f281918b5e17340fe88a882a7054c03980d7050e0a0c4bc802d130e0d94135823b047a0f9420882150792027c97a8c91217e434c59181910912342a0c8c0d7050e01cc0a9897906ca0a0c20883c9276a4bd410581c5037e0854898878d04d608ec11e83e5005a027c85f88fd120e14544c384710ab60644825441181ae0a1c141807302a625e49da820b012a00b44c3836504d608ec11e83e500da229428d801708da11ac8af85b3091e0f6417b87bb1816104447e448f87ca0cbc3c583fd091d0cbe1f2913103d20a9c2a5832f0739082e3df820a8a37054c03980d7050e25e4452807700fa457c0278365232a09aa247c381210a0e721eac2eb254d0a1e06b83e500e60a0c01693b502a625e414383cb229e457c97a8c91114a16bc0278013002e0934135836b07f20e040ac83d508d6342c141889307ca44ac8ff851709d221742a38ee318e90f561f2838100fa0a0c449914f08e250a41ee8593280a14a442e85471db10a1e039815312f2035c8af85af07aa0dac975828704d50f56039828322be16c466285af25ea00b40a9898701ae0f942478215013e071468583d518fa07f4860913903221224238448f80e60a0c8af85b1198a16bc0a9889325ea25e49da802d01ae0f944528013049a09ac1fc83811a1647fc8958513136621742a38ee4850f4c54452419198fa080c2478b2282a70a0c06b815322be16bc8b092c9079632443dd92f5229e085c9da802d07ca2eac14380eb095611ac2d38c0b0322145c41b84211a150f5663e842682a70f5407580730506457c2d88cc50b6616bc06b9161259202941ec92f5042e4ed401683e50b4e342c23584ab231607f428b8e4509d2054a1ead15f0b5e0a1e06b821707ca37dc9f8419188d6029404e855b0ab2145486084cb1dfe05120a9cc7505722eca0a2c28f0702064206bc3d500e6268c0a980fb15ca0a1c45480d7028a475c1354145934643fc07d8283095621444d184ab15ca0da404a83e905061c9c1e6851b25ba4e3419383dd08ee191c0058013045616bc2d881450841191e14183cd25ba4e3421284230b5e16dc115800d028b116c0a2871f1dfe191c2a38bd28a374df43ba428780e6054c4d183d507d203ec14185cd050e08ac3a9875f0016003494c84ab0d4a0dc21eac0731346054c87f80fb0506035c1ea88a90a3643fc07d84ab0f364b74428c3d1288216641718cbf03d91e6e3cd822b0016003c9e484248f3716bc2d98ce10849146e14189a301f643fc1ea937d0a360f441f387270eeb162c23b84ab0ec21a922c5c00b0026495411543d58b9a4e2464e822b24c2003400783d125324b7470f8c3505e9035e0a9807313460a0c1ed83d307ce0a1c45490ff01f65104244821303fa16bc91380bb0b6e09f445887d30342498c06b8e87025a28ca143d0ff01f6) (ReplayFast.packedGroup 6 0x14b61a7835b17a1102642584088a530854a11450f810609fa269c7b10de912b63d58c94891703a42cb86c286fb0e74395872e86634e9c1ec432995762a741a18aa685a3180c9f2899d259a1d7c38542cd8176498a15acd0d0f3a1e3c385429387ce152c142c5a910290a0e42092e883431cac1ce41538f2a183a087caab023d01ce487829e803300640398db681cf4b34383407389a60064073810f04d200a470e9111012a113c03982cc81cf0a0c00c810f01ce054c04a833081cf043c0a9809501ce05be3dc939681cf043ca41810f0506039c16881a081cf043c14981530032018c0308073042612b40d0878d0f8219ac65980fd01764a6414285350a664d0c6d980e7254e16e41948f2909964cc42a3837d04d22dac15a8c5302de143a142c073042603f405d92990526054c00c8063256a09a470e891f16d60df415a8e5f18a60a143748f4a866303c433a921b0f725172149c153012a0064087828305261ee433785590ab61da43b2826527121454257851f0992178c8d34293821e520c0a98095021e0a0c14992c105a31f041ed429382a6043c0d0866b02fe156a0d0c10f02a602549604153821e006403182691c3a4444a3b86cf12d5043e0878073066246bc96381e90032525c16881a104ca4414a39829302a60d043c14331821e4b242944329a4920722167cb130c590ae68d987090daa09320d0c80900e6043c39992c91466006407480f101de018414193b51c6a4f5c0d085af05724c442538a0701b60d4c17f830b17823b2c52e81bf1a1232aa15cd0a10f6e0f6c97d81478136491a087c073021e26b416880190a5a20248828147052701cc2c58e14828f0d6c3c1410f9012006403180610a5a134c0398283028e19643c6826527ae16c42d985cf05260ae41678a2d1b3a0cc448f92b5034e0454245837d05ee1ba41e4810f17fa0c2c5e942cf8652240c5c742b980e60a0c15c82cf1b3a0cc495a81a70916194c73782851ea10b3e0398bc300e6240c38e835b068628c2149c01927ae16bc132880909a614b40308063028e19643c685591b3a0a4c167801927ae173c51680ed0b6219643c680731c2a28b41f28095050605740d383c91b92341c5fd42cf80e60ae45e1852d09a60b3c2f4848a859f006429680631012134c03081470cb21e349eb85af052603b413285591b3a173c2d8878b0f524e9c10b83e5012a01cc141839f26fa05745ce81a70792080c6e485230bd215d46c888510cbe0bf41858fe08527156410b83e5284205cc6a993dd254e36cc5558536828f025400c804d00e60a0c1cf8a330342435c407885127ae0b3c2d785b30b9e513414980f501da17940a382030d5225446834293803201cc7218a07050a0a4c6d98f3926fa1d1a428ce4b05264042417caab254d203e65882931a4517962a685e48717182c1c542cf859e17a45d6452d8e6614b440493a70a51183e3078e009013439c00c47c587960dba399c019004a01cc14191af130e43d44ea83e510da1e42296c019004a134c141806101de03c407482690a5a0f9439983d90136265c92392b50ab23fd447a8a2c8e670064134852d0cb21e2c1f2873301d203bc030802512460e7410181151a2114b600c826901d203c4077802500e60a0c51993d725f606841ed83d30b5e435c04d8a070a5a4c42399c0730a21191e04e90c08a5b248c86082028a5301cc76f45218e62425a28dcb130e65134e92980188973018469b44af8ab214842ad448f8f7219ba208c5cb17921b021f9c2a710310e362e58fdd0c59061e31586231c01035e0c38203022a0e72068c84b2525013e04e87c48033035c06880190f7a4864337804f0c7a457c115800b084a22a200cc01900e6035c0688095089e0b320c8c1b703210dee0098c0881a3034441780d686e3049c40442b7a1f249aa068c0d7091e01cc31380d108da0adc208826a856f035c039848f01a212a423486290cd2189c3e083e506d64e24115828700160adc2a586a507e50ade039828301ae189c115800d2532006424780d109520dec00583e506d61f043348629050e098c9c483f908d211b43ca83710bc60e3421181c90406149c296851709d2151c5e989471cbe0adc0478a9486e301cc06b86270456003494c800b091e0344254846d084a0dc21c5c38b04f5034631387c1031a19d42dc809506d632f406886872445123e03980190599104606b86690cd608b4122807305061884254934306e24a6413d80130716186c2a58e0104990b3679982cd28c5074e4078d008033035c9b380a501ae520c06b936701ae18a406b81d300e64a6c14183d9042e12bca46809d0146486c07f8019017a006a0e9c2830972035a0bec4af291a0b6a0b0c78b2941057613c827b001a35fa0a9d447091d035e0a980d700e605f44bc81d325d61e0c4d6815d06ca0584168835b1c350cbe91385b327bd058610a897906ca44c43c692eb135a0a0c3c1914f079217349c490f30c5a08ac2de800f05a20bdc1ad816121f20cd4492855482bb05f4039897901ae074c141914f07920574135851b0a51064691381ad119505760be807312f2035c0e992eb135a0b44141914f0a9a054c0ae88a907ca02541fd82870f06064425890350902455423b81c30b2a156c6a08c74832311d423c937d0b2a26cc2ad837c82bb01cc0be80d712f20b4414183fb03a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc2d785cd0a2e11e42a384ab13ad344608a82f6857f0bd488f82be9a17085c3df84029a134ad46d58d2f0e6e332e9bc83591995324e5de83f71222324a5c7c5bd171d2a1e2c9847892e32f041db8b9a870b0c941c28202877f25c45ba8b5f077e2a1a277c7570e960b220dec1f109dd06ce0de81b30405341e02a8d0c8f271e843c9870699ff06ec0d8820299534f941f7918e95db1bac5fe41538f3a054a572c5af23750d365fe834d17fa2bb41a78a0a95771e342004a4195ca3ea41458f24822b045452049dd93ba32a427b8aba941f283419e8a0e86c72404207434d86c60d3257dc35715f533e62e58b130e9618b2670c65320e9336e3a6872519de11da66bc35d147d17be2f78d2f1f4d321e7ed86871207046408a890305e517be5fe85ef190d334e23b860508b5332e19f8a5095fb4de41a08afc9993502419a4ad18f6a5272525c35706a20cfc5254a0995c22b445044cc78f6e1c225b3cb671da5330e20789f30b3532f65e08cf706a624a24c2c7bb1309307e1f28055183d32ee72b884a8c0b18146e54cb38182354a494c92914d132c6093816c8c1318143048290994f38b47c88f21193b17dc06e4c598e06456262bc187189b01543a84c4391e60db238ecf8b0e3a3e1a61ac6b10b55307e1f7914c92871efc36a89429203182c3038bf28e030d5c530434d869a28ea37dc7010df51dee3bd890098371edc8d44c098f6e1dba164c3e90591301e8178e6b03323b6a5f4d1492306497a561c5b70b622b0a38fd3c10e3e4c92573c01925610a062a58d0d05010aee15d8ae697ab00fc6f14bd38f2a1e2c3834ba5974a4c925e1c4c90b812eb69538d52974f1e743cb8693259d2e960c793c0973b3de414a8e308acf11d42b38478973733e456549ad8f6e26b24cfc99f1d2e13d47d84b8f8b6618b2375c6eb174e3dbc3738f72971b26041574b6b9c5a008c7484b67a10213dc83c4b6389561d1a487c4e3121d1bee37d8b13081d025e979809700e23c8a4a1c367128513be0f481c6808b4cfc0224379840e0de20fbc62b03ed12de18584b6804313bc01047b386c21eca003c303000d18de31b906492d700646c5485190a225aa5a7c4f51c1d1b5e27f86d69647006467f4b0780324cba582c01925f112b63d884ac8317030c0c54b038f76329a47dc15111f522d61c185b30b6222d413f461b845a186a4dbc3e5136d0f861f08cc8926f004c49b483b803220ea502c4e3140920a6146882880ab006402a4ad785de0e621afc35f15ad13ce58184f31c552c0e838907709ee3b3a572cfa91ec23eac0038f2488af115c6c14adfa70a44fa561c5bd19752a5623a845b0b0e11e21b8c20706e105de0bb927695272a4c54a83b9077e2a8254cd0bf066922de45b8a98957b00bc8534abb89da41ba553c24121b92a665818b1906c2285254acbe7078a2ada549cacf18aa0edc5ff4a8f8ab252542ad4a858ab22aac9b64a639c020cda52ec35b188929361aa835314c5203e5218a6b14a6203c53642dd85ba2974521833d149929761a3835317a129661a38c1094830464101450b806617542854a339b5a36ea138c29904e128c617884d705e528065018549158127ae860853293d31ee490c866f0c7227cc8d549e19b460c146e249dda0fa468c65449d7884a45ea025d0c10a3e012a4e9c11713d1270e369901e8f4b275c3d289c313611e963dc87a513a5275e3dc867518ae19c24e9d2d52432444433b89f2938708b412287b90c4a187c6a491a8937f289c5c0836116c126ce07a80ed040526c6929826a90731ee4116824510711ce639c854a935f1ef490c496b92d62a145b349ada59a039c3a5854a934f15642ad84fd26d9146e0c2851a93470f6c66183d2828f05540a3499d87b63d9a4c1c983144d265e5b78549144d2616392854a9307150c5bb49798f2e1dc228dc1f526a2060c28d496b87720edc54749599bbe10c46eb4953a94a0f6a1afc35f16ca0d74515435f86be364a26ed2d109ba148230dc2450c35253669c83d29293083c6af49478af22dea49ac1cd039e009c9224085802e02142ce4925875e2a72487c4dd09d11ae62e586b8859b1f4c16640118f7a09cc00885cb0e1116763c88d748ac3243c2b0859c921f31e4639857d0ac22b02484c84b0d7110ae669842b209e10b4839442b88564d62480c9012666170245bd379116d1b6e36d85e292070f9c10148f593e61db2478cff11b9a10ec7fc48d98b2e045c28948cd93ba1562124c225044616bc124402180422d8a465c951067109ee305827a916f3d4c52b486b8f7a1c1c3d0886a915331f46ab820290d71ef4383946510d5226e2ac889a912707946dc828d0dc921ae3ca884490c34d0c210940b25950e2649a8cfc820b0e2c08283e713ca04141c481fc90bf23c400c8c1f1c3120e611e8838820b09ec13c85b70209217692992f501f521461da83c107862af241cc61f0c4a44dc164417d907205f2420c5150ab520e69299482902b05fc1ed480f83b62932404cf211c5a0a347c847838b8a3e42399d2a72881174e2e885d50ba6109477b472f803220e2395cf1d1ee20a34714471d886e3e3a385ca570a9a314a245c0ef09151bd6106896c8d531804867465f9c020cd2001c3e50006212c28a415b8106056a307c0591305179694690dc84ef09dc1c185a99c020ce22bac3411835) (ReplayFast.packedGroup 6 0x186ca474a3585b228d26b6c2591cf1267e4cf8e971f5613dc7d2451d8a8a1b1c0a58d6d0a392c067068b009c97003c9b785b926ed380e27e8e029c8f06dc0d687909c8b0c9c1c3854a9c431b240a48e209c872fec25289b49c770f9c1784d4b8f1a352c92d4e31a0d216aa30cc619038d0dce9ee83729c570fec3e149a984a24c622b7c5591dfe15ba47bc50d13521382128d14904a1031e8b780c70196108a128c8f7268616bc1284957836a255a714c2a9249a0aaa706c19d033e38324d4c9a90a2d386e70082ed2726463a70cc19b033e3b0a70acda9055128ee51d8c969c2741dc709830d060a3f12709cea506063afa707cea706063baa705c3051f8d381648385149bfb145c2868df7822645ca6f4c4e3027e3cb26f2cf891f2613ac7c64ddf9f1a13b47c44733a1fe1ccc6d34dd784720a8c6b74dcf819209326e5ccbb0d7d372693590ef263123de8a4934311ee44341544dc7805e49626dfd4b50aa936ee9c69173021a0ce26d6cfdd0b520dba6d5c1f303d6071a399c13702721cca6d2cbd3073936566d482ac91f335d40a090bf02220ce20dcc8f90372365421e8de69b2b06e4830464b8c96152a062c0c526b9364e5898f1f0a9510e696784389b231e3c8b24d5997f635645c84d8f8f1a51c26c5c51f0ab110e620d86da837310e421b8dee835f06e40d782029b070d9c2ad4d7f99fa35248774d75801a4bc2325c61b0c9535a689b876e8d1f30dc85b868f24850e4e10183931a21357e85f833889b3147c26c4c8d833239ca2b7d47d0add13962728d5e988f41ac2759080986737a42758df29847308c62383a1186513962728c8d09ca41da6b1c78d1a951a369c28a4f0d19357e8388ebd20f91a361cb83950d1a39126acc6350cc515e656785791591355e22f94789a971e543ce87389a93293c9c289068f431e543ce87a10e71240e48182f4991b13ac8334bdf954630041d98bde969b32341a0835b169932be84091a11da531166f99057086a4202609cac1011e276a49dc60b072232bc49d43558386302a1a4c59903910d0e1a1834906aa0cf46094bcf979e382a1a1c349180a0d0c6224bcf9cba399a1a4cbfd17c60d245e74d419a820c2c17f8ea09a833b1c17e8fca9a7312240fe42339dea08cc7c14ad980fe2b62444c00f1111256e23c895b08e934dea42807280431ba42e380209a4f10846fa48b3916619ba684c5530d4a14da496c26b23da09ac49687bd25aa44543844ce98e9e2e4a0e5d47b0395263e4c7894a99973c5c80a873f2019263e9a2898e979b4df423b4b7d9f023dfc39d8f7a90b700645be44098a9e102442d492d925a09ac5e64c8d944228ac1a18a1e97d70a347904bcd867e15646ce834c96fb3a6c73f828d1c0928ce00c8994925b09ac5198f6900322b72194c08f125a0ca2584c51f0db652f257ec5d519d12bee0f58d1f0391292e6b5874b13ca469a1aec35d16120ed457c4a3d94962bec51e8a5695f70d6c1a98c5295df1c9c1e84a71a456073a535c5e305252946181830d1d3d292e5fe8be706c2290a51ec35514d5255e09b81ab18fa006a1aec3c3077a2bba104c20912ad0d361ae8ccb069928ee2be8c8c943309ac19f4a178d5e1adc2e048ab8a7a3fd226cc8ab09b10d761ae834c869718fc3334345868a0d2a4adc4510b350d2e1a592e282cb2fac0b2895a942b006453a4421a6861082507c11505e9283621e8de49413109c8b7943292e70bfc5fe495b9eda521c74a44219b3a1084a0585dd066d253e700829291f3417c6f5843b20e51c460be80b70e211eb60f4918c847f08fc00d478180323e447ba82951c5905960b281631b3d1cde30a8a708d9f18543d688f88c1f219c46986608bdf061c1f7435d86ba28641a18a0c86bb0d6c57e43598da21b3a1a5cafb141d0d16525834b147a0d1451d434b86ba0d2c5e6433f867e28244a7433f8032282419f8dab06b2282c5be85ee86b3282419f8dab222a0d646a0860f02fa2852307ca0906b20cfc6d591150c1e286450b85e9212a0c2c9a98ee08c1f282488a833f1b560d646a088b706b6183c57e8223044a238c8bd800b0b5e1cdc2134359941225cc19fca0900320cfc6978d270bdd0cfe88a8a09067e256c7fa433fa22a28243c092b50a8e2b8445b937906b20cfc6848a5121de49b4264944512720d6453788e10bda0c241838eee9a4f05f469c4b7d82fa34dc4bb4a09a22a1c324a7d2b114123fd23a1c3c30e862c1a330c0190c2a19823c0d115129d1d0e3c08742929f253c7fa870d0a8e44841114ae19b9a10f47fc49739b56373c693897315c205f45be90069a734cd46df495b941234e44ad4d3780b236fa4ebca190bd2285a4a7c70d141200644eb8d091a6e35249bc895b129e016c6df495ba6f20d646a0805b12b5352657a870d141234dc4eb8d091a82285650a860f86b6183a6a0cdfd06164d4c6d24a0994124de45158359143d34de386817d13ae342400c8d370bde34e69bc801902fa0d6453785ed1f4d34de00c870d02fa17bc50a835b1631342695a8dab1a5e34249bc833f06b2294434590f921de36749a18cb92291349e00c8f6c8d9f1b3ca5e4d23817e52124ebc70d13ae088c0178f2b1fe9275e38689d7116e088c8b08225005e173428b847708f2151c69189390961348e240917a9a4304641cd49d78e1a088c8b082250016)) (q (ReplayFast.packedGroup 6 0xc9c10b92c706ca44748a6840501ee1ea43c58713290a46146c34713a1fe217c1cd8b83144a0de40ed86a320ed0c9e1ee827b04c605f41938bd32356431c6868a931bd21a6c7ba46e190ae3b12193c3dd04f6098c0be8327152637a47ba8533803201545af8b711a1a0b0c59543278eda34343b9836f01f622c487f84ab0b1a151c76286e102ba162c8c78327149e14cc27484231cf230b2370d1870dc2384c49246e190be35fc4878b6e87bb09ec1ee8bd325920f6c3db91430da603ec2558845185a45ec00c898287bb05f407d83dd0b9a08ac007800b08d209ec87f8713223a0fec58186e10c5a0b3c7ce83d903a6209a370c2170a8e43fc45893dd0ea61b82389c3db0ebe1d4c25585470dc10f7613d88b121fe098c2a383dd042e0fec07b93dd01761c4c23b90770e4229d400c8ee51cf11c865d58cef0ed51c4e10b80f7017a43fc45893dd0a8e1c4c1ec859b0e621b82389c21701ee02f487f88b127ba1d54370c6a522f50f762a383dd20ee29d400c8e791dde2d3c77143dd86de22c41e8874507b603ec0be876109561634370833907ba0bb402a8c3b1be91b8636f8845163d1a2629585dd0d121b8213dc0fb21fe05f42ad92c90dfa1c1413d85cd162608ac316800b001e12ac234845f238e1c4c3b787210e4e27745b790b114ab00647ba47138ea60fbc352861d80aa37d213dc55b0dfa0da4131833b1ada03ec2a984ab259214e4745879b0a3e09ec52a8a931eea00645b78a2715121c4c5c1427ba1fe1cd43b690c7231e343413d885f0c3a2dba745c8b10a6e447c77490ff0e6a1db48c78d0d02ba3a2a6b6c55b06d24b2429c817d0aa60f6c1e88727052201546fa851f1c462fc463a8c410f6a304453091db158118760678e23179e39b400f8e7b1ada3b5430e8e849adb05f46b64e8b819e3a2a777c17d16fd3bb613191608edb1e3c3cb876c9be737cc8414d87a90a361c14f491d923a427275ec70d203e1b02758c9e5084d39de67e92cb08511d863b08e2a9adb1d2434d812f0c2d2a7674c8d6d1b3d2a4642b90168e3337d47289017188a07940cc8719061a2a441618a9c826b3af409a8e768d3731d434d8c409d1739440f280231d612c467458b1090ab215487c4eeb876e2cf2774ca93202d3b9634e942716853b86024801a8aff2e0c2bf8a889dbf116c2de93de95df1dac57787729dbb16bc89645a58b4a3ba276dcedb202d17ae2f58b7e9db736e414481e49db3020c1c786a71a213b3e3d085369d9b3bcc2a54e7b9cf642042e4907e9cf7171473d4ec79d8e409273dc5c72105338667090728a1739ec2858ed29be73c548408df30a163d3a763d0231baa3c042858f3c9d871acc84f4ec19bc637d24b8c97119ed37ae8398f471bd641d42858f0c972b2e549f244598b0e116423b4ebf96b60ba209aced320d604d48404ebda08e3bb4186909a9cef38441868e769d6f079472880231d6d3ac63728c450b923ac275bc8931b72079464e86e49d631b940f2861d1b7133e687f8952982f079406e8db88afb1e543c58cf8874b0e94492433186620f4217ccc1d155215f460b41a787060be40d3472da5a2460c13f872d0ad93aae60c8ea9893e303a563c5e9158d3a9e1ed83d10b262a0e3938784941f283ca428a829d4b00647d3495992b210f4219902a9d3f15a474f820d13a1001e7c98f211eba001c7c84209840e0822750d0271f820c1475d4e9f8ad2295a1d9ca8917060ecc5aa49eb971e4d82265c017099627aa598c01916613a7604f8c069c7708d494749999c76266274bc6230e7138ee00c927d170934068a88b8094ab0f6c5498a551d752d4e71d8d00923700649a046dd8032246a0edcb4716e62dd459e81db16a5096e36e825a9213172c4844c618b42168c6304e8d93e64b3412d4e8780560502705cec11c164112740d039205210c48204e6782824b9c7334c47988e41e2285c2530a1508060fa8200800f0a2c0034c2b985650da738c09f23cd26161f28984978f0f2c73842a58c0e0a922ddc03f0b75277e1f389de83a71e340e9404b8016012a0a2c0f30289028604d80a09473018c51c450b8ca6142a008c0110ce1000e3e080028403079c1004545894a2f1a08dc54502352086182882091eb1edc47a45798af22b0273fcb8316f615f45444e7980322dba581d21f16064f9251dca3b15992b3e1e083c3159d39d620083ff0f1e4b5a739c6331761128e5bf899509462da21f0c17907c12cce1628b7e93370064599899b058a2e1a737cd911f39381e720819f033a381a735c2af1ae207cc8c74d21a2022e3c87043c7967a2a7c1e38bf4955b023c55043a587820e941d48aac98570ed41d483c31855301e09c813700352a0e17a8d2105e50de65fe8b43143e2a0c59e8b350d3a0de2580cb01180d36be00c8daf168139067558fe903363902733c10d0a6d398602a8d71235d2e563018b95243d397e4ca8e5796fe0b645b04b39932a0b645bf411985ea0bcc08c9186924b0e945ec892516712d6600c8b58854b0a94a424d59846a36724e2c2c5138935066ac8be68f431e343d045ff8bfe0e6a4f7c9ef1cad30ce6198dec910b35044424e5d9ece3dcc1818f589cb3402c7f3830d1d610cde11e833693df27bc74e83071f0127be184830b1d1d271e4e3835b13dd395e7b38f73061a3a32727c11505e106060c080889c1b) (q (ReplayFast.packedGroup 6 0x2ac06ec55b037102ae10b84050f1e34343c5802d045616c42d98cc5141e11ac05292e1042e10143d4914d01562ed47ba81db159e0f1a055c0191cf20de42bf8e0b02fa2d9c4ee85a50d1a352432987cf1c1e2f7a04dc0ab0096000413180dd014a2a4c04d40dd8156012c000802d04c61db4686822b0b6233140a69187014a303404dc17d0136406c8528a051d7502ae025800104c602ac3b980a51526026c5f29021003215fa04dc1051ee9012e000802d01360374025811f0a2e145440a8217258e20bc07f411f809621340a680dd013600048af85b1005a517410b913501fe34dc9ee92a7014a0e041ec847108b6137426a92d08097037404d8001005a098c07580f3023e145c28a811728ba4b1c075809d0095047e00080f301365174963855b14ea00645128b8320ee1a7473c410582fa14ca06ec09b0002457c2d885af005a05f40e291f7042e4b1c1b283fb08d60534426913501fe34dc9ee92a70eee03740dc884d029a0f6427c810481bb00048fb8217005a03fc95381c5258e11940dc80dd07b1041608f83870a96277c29293f081bb166c2aa84d51115026e000915f0b6616c4016826301ba302c8cc8d0d198a041428b8515013605344268327014a02741e889530e4e04743c292a70097006c0258558813703ac07981170522026c8a783fb079626140a2852305d10a462a787051d7d041606e8001020a05344268327052206e2193c21707f60e049ee872108e10416000915f0b62098c06e91991a1a331460585b3005a03ac07981052286026c1fd898513a613a473c8a7481370dbc04d81f11195026e1478325217e026c4a94105800203740798105052302941e88a830ab503762c980ab037202ac06e4105a58e156a06ec7550ab60a4402a8dfe815711ac000c0ab0b9a000408280fb02fa0c9c31693e5095611a42f985170a2a0dcc115801d1db6033c59f8b83202e36e40f283ad01b90c9e0558001020a0c9c28b85151b1e05f42e68e6f01f6098c255862306e638c42f18bc30ab10dce28f83de84f71cfc4b18fb684f33ebc39e8fb0826b40f481f903b0ca61cec64a40d9803241048228f03208640b41b99036815702ac53a810501b2085c202878d223a0d94963800109c602ac07d84ab0ab204d41ee8514826b03dc7ba88b121fe2b4c3cd8d87000d036600081050156427c3998a931ee902ae07d84ab020a000484f8263019e006426c8217258e0d9488e84050f1a1e2c05585170a2a11dc2ac86890a3e2cfc5c19017075a3ada055c0f7017603ec255909f21fe161c22e80ab0a26447c1cc82790ec102ae07b80ab00321ccc45890ff09f22b4c06c81fd0ba204d416f8d8717062cfc25783ad04f504d625783e10dfa04d455046fd82fa2b2c2f48acc87c31bf41e28bfd14862f441f08bf88dfb29b460e8c8f192e0f8610383e089b303ec25581050002427c26c85170a2a11dc39982630d122a4c37e468984c6341c34446fd819e3b1a344d3c1174a3bfc1b4911e89b30004082909f0e66136439845ef87321e545e993a489b303ec22e81050002427c399826309f22a4c257c019204a407481390231e0240641b9c65315f90b3e00c817d22e9041600080fb21fe04142e68469045607b428b851500160b3c2558373042e4b1c26c437387b61d7c3a986a51be90b3e2e6822b001e00340be846904c60154686929906e6085c96383fb095e307c167437387b617bc70f4105800243fc082859503d90a062e485c51f690416000826306e60d941fd8105042e4b1c28980f7017a02ec07d86fd0d12378c1408a750ec3033c00c92b11bd51bf610b92c7142a1956958917a820b0dcc10b83fb06ca4b1c0008263020a145407b80bb21fe22c49ee8eff095e334a082c2170dfa03dc05e90ff11624f7488e80fb019e11741ec83770caa1094082879b0b5e1744115801d04f638b47c88beb194d09ee067801917062cfc00c8e7b04f637cc18286991e62328c7e7465586ee033c32a83831d6d195632a8df48e3337846de4655988a394400c865513c22cfa32ac0190caa3f3421a8fd48dfb085c07b80bb21fe22c49ee86a18b26142e3908dd286e700041b98d6507b50dce1b983da89b315641eec51f1be909ee13d8da286e70004458826307a20ddc39385930f0a302c28a836f06720e0c2ac851f019e3ada193c593000109ee742850b1da9000687f80fb04f607b4234827b0002453c64f92eb06ca156c50a81db144a2e0c34e90768003000487f827b03da369c458821327ba20f4131859907a629d48768019132e2dbc274917b149e47741b98cfd1a6e36941b74001a1fe09ec6d394410176084c0c98263049e0c9c1e983770ab61b8c37e870521da00041528280800343fc45893dd000220245b78b3f17061a8c7c94001819e006402a8b6f1d6e13640fe8bcf1e1639b465785d1000200cc3ed87dd1cf620443e585f127da194c14c8f4c864f43fc2cc81ec84f722c487f817d04f60f7419385cd0456002c3508217258e453420293dd22021e3421288d48d430c9c2e6822b001a002c1ee827b21fe098c3508bd32356343494c839b0e6205f48a186d30da2109c38c46a1864e1734115800d07ba09ec131836f0d421cc65498ec48d431a84389d2990c064fbc6868e1b13011a8687f91871afe14f483b8ec51566249435090b0864f0f7413d88b121fe) (ReplayFast.packedGroup 6 0x278c53d8a7693c7049c4f1437b86f62b62526c42b1b6606e2297cd630a5d28c686d8334941f2cbc23b4a0583322a224f0c7650719277e2e590d11f3a2fcc1c649d38daa331a4c5c98912960d044c5499f80024a624c2c26901f125e60dd8d3919fd258e39c8eb092b31eec3dc85f8924b0b6466692029133294444c8eb886c329841b08a4d14b90d865fe836117c524463b6848e8ad315a41fb490f8f1a4c4a46ac6ab0e2d232e76e85cf1ab9056e8f9815a912b0dbc44e837482b7056c0e4488b958a1daa0a3c1471f8520be210936c854b4a0c152854a904f1c0c94a434f8f8246e217cc34f05f12056220801918591f769248db68f4b16cc2d7943a8563103415845658ee64a0c3c2417982f215923cdc05525b646ba122c22d048a30d23bbc6eb133e31da3b7c38707b11d861b587a48ea3052c2a192648e6736dc19f4545816218d416285448e634acc945471380321c4c38dc365167e4ac4274471384ce1b8237ec17d064d1b860be80550db7343419346a780322eea350c17d178224a45588b9b19ee24445df469d80c236da1f2c4fd25cd08060758201051d0bce27e813e800b0f9496486bd00090bc617882f3002e1a9a199c3330d0e1702344c17d19d519b65fd835314d1195632a82c31a75134626885528cab05f4336457f82fa2f040be8929068e3aa45dc45618aa61b4c6964555969a2cfa24bc78f12f1124694091df07b10e4624889ce808b0a84022437387224c041b9814507de125c3019299290a004c6a5849a892f031c92f43918c924ebc15943738c06125c9f24001800247b2087c527021d00069c485cd04d2098c97a928f06e64f94115800d001e4fbc32a800107221694947857f280a00647c3439180aa208a1b9c26321ba07ac91792f5271236ac0f98603260e18fc13485cd07d608ac00783730aaa19ac1c88e6b152603443818ec48aab058435693551afa0e621b9d2f504d24e241b9855518950dce2e6822b001e098c30193070c7e4bd413483eb0cd60dcc1c8c39103a6152a1b9c66b04c643740f5922f271236ac0f993070c7e193494782690b9a39ac1cc818f15261e542348a6b14aa2cfc70585611d8a0dcc28a46558b9a4f9413185ff00031c9c0c592f504c609a49c486030b9a0fac000911d0e2637641b745ffa51e12c22d2c599039d15fe94783eb1cd6074c3a8940516022a222aac2630d5a18fc90d90dd1b562a4a290cb1d24de40ca289c51f0db50ece67e9343255d05ee619817b188d0cae2938558826b0cac76640f98766012e29081350a66144c109883d01f200141b492c9009600bc87f944101761c6c1158d990b5e217c1ca81fd166e405a299c5990ee504d628980fb000a012c09f8521213e144c9648263271a43fc458813521d617bc370413589560014025813f191245cc47d84230226144c9c682630a42427c37792c9026a37f4304845b25a22a4209ac8b121fe04fc84f817d09b217bc42b8e8112b204d47044521800a012c29081c301f2144c29987b718161c1c0178191059a399c2a94533809614840e180f90a26001496483d3005e08ac16692e708ee16c46ba88948a430014964804b1d4e04fa289c0052592012c05284d5027e3a9c84f8a931895134605f8d0d09a22e32274c0b9170513763c690cc89ab00ac05284d487bf290c1078be687674e2402542cd916243fc10982cd288100160259389009600141ef821701ee03041d9855b0a8e13a48bd43b3800a0f7c10b911d01ee02f405d90ff0096498c26e83b3271a36621d9c217080a03dc06084e90f16453487f839b10be0ecc80b44e9997e0b8a26ec00507be085c07b80bd21fe02ec88e9263009613744588d370b62489a26ec3df000a085c07b80c121fe012c26e802f045616bc0fe889289bb0f7c1fd8005042e03dc06080bb0096137435083d889bb0d9410b80f7018202ec87f802f0e3608ac290839d0b5e33bc0fe865509b3141c23b43df800a012c07d88b10956098c017836f07be156c9949259071239dc58f43df80960dbc1318005116243fc1ef80fb095622c49c68c8919fa39dc44d4005809600ac0528005042e169c075822b0b5e46d49f84005814a012c015817d09b22134002813f06de098c11583390f1a1e543ce91cf1a1a0f6c54983271ee91366052804b0056135607580f30b4d12be31a865c87c3182c13e43df8fa6510405d8c06878f2dc42f48b7286f305f43a48127059d02e65448a27170202e45a4432780322d847268b7e85d342fc1b7429180f649720acd10127ca17fa0a2c75f0ea63a5a087c04702b102ae191890281370c9476c82028097000497a804b000200b4131809b0156085c9638365229a10143c5878f1a1a08ac2d885b3198a283c9708145029a213407f93dd021e4a9a0a2c4e3028a0a4400c8006852302941d9414588d6145c28a8d8b202d043e0dc810f14621562055c09b0096000413180ab1bfe00b411585b1029a05f402a8d0d198a312c0bf80191a622a4c3a4918707560edc5a8411f8a2e145428f8cde8157012c000802d04c603ac07980ab045616c42d9811f198a47cc03d8d0d0f2e01547ba8a9303061e8c1cc90bf1e25047e6da811f1eea0294549411f8b66006408f8a93166e4cf482e87a2823f05f400c8d31059e3aec09380a50e9102ae04d804b213d026e025800104c6026c10b92c706ca)))) (q (q (ReplayFast.packedGroup 6 0x2fc5c6451d8b961edc301874b1d1a05d2250c7bb294d11fe3db8e8d18350eb687b8b7e82ff439c24e817f075a499c2bf8a071b6e018429643ad9b6e0eb40bf81570da6247a0bfc3ad093a013423f842118621a2c542855b1b6e05fc03184a10d4111fe0be804d08fe2f042bf8575009a05f423f8bc10a3a006424e871c8a3b24a4958851c8aeb05f449485390a3a12b600c8f6888ff12741d68db700c612b4030865909421e3429680171ffa11fa296c4250b5e4f5a28ecab11d5617ac3d944ad8c8e05ca250cd1317590eb61d68db702fa12b467b43ad809a05f44949395075a2f0429684a10a3914b6107854323e21fdc43287f3112e052c8bc89210ef24154632451d82fa0eb44b844a1894233da1d6c17d19ee12840be89291736081c0be8929009a36dc964939515624ad41d686c71a324f1c3fd842d11d2134c63244ad82fa24a41a9835b17824b2455844a182fa12746db91c100c224a49ca8543095a4b2425044ad82fa24a42a180a5042601345e0820f23e21fdc43292df18d2166449a839f064e0fc2250c17d12522ac41ad8559229e31a434f939502fa12b424e851d085a42540bf86bc8353083c1db8fdf03510f0e0be8cbc875b150c8f84399a20a09aa1cad28f0bc24a7a1c9c4811b650d0e1328db685f318f43e4427b8cea18f4411427994760be49cf41c1936a12845f741ab83e607ac0e4418fa1f2436c6ce417b8b9601242f084270a4a109498d86ff16261704341868718fe192465041558a120262088c797281e500a086c21f267501165be827b04f1001e914802b25ea458491385b1000e221c66281c1008a0554134928f021a0f946c2847102220d2c2584111a5ea001c44381c1244e16c4662804522c2055494782e5245209a4086802b07ca06d40df91f30b5e044409b8597215246dc8dc82e31bea05ec4c9410d836a06fc0d591f300f60b94015818f022204348db85ee831f36a400d8667258a31f48d5889482ab001c91385b1198a011444381b5037e06ac0e091f300f616cc8b092f524520b94015839306861e646d48e870036080c9968957113a055427090b7031d0d0e3868111022604dc8ce90a90732139488790a313260d0c72e8bf08727489c2d88007110e06fc0d591f324520e4c088813707322b142ad4393800e221c03d92270b62331402281b5035645841bfc2e50f3209aa003d161163e06fc1c9800704d238da087c80f0a5a15d2003c37f0056458458f81bf072648a497a92270b664bac55d90b70ab6138c08780071ee9043e58f81bf00560e4c8b08abb072a0f0c918922925ea07043b98019133636bc08783ad164a526c5ab410f963e07040df81b506fe45841c992eb0ab648e40158abb03560b944a38203021e405a4a3cb1f037e00ac172807712ae405a1e1ce2904c638da1c9c37f24524bd458f81c1037e1dcc8b0839304c60f0c0888137267a0e8c7ba805505561e6c6df43c386fe00ac1c9916104c60f0c91492f5163e07040df8773036a06ac91385af05ca38544a38203148246bc7ba83a3267a0c941ca4a418ee6428c9218a8d0746405a4a3c37f07263a1c8b08263005638541f2922925ea2c7c0e081bf0ee60b940fc807712ae251c85192d5248614dc5808558928f0b941c98e8700562c7c03b895722c2098c70a83c311ef46bc6fa4393a4524bd491385b3163e07040df83c322c209ac1c9894727be0b940d581b500820dfc3b9802b07ca23dc8888a41180e2ae400c8b59166e2a4255ccde521623dd2520c09f163d0e4e17281ab036a01040df802b267a0e549218d3f065a01dc1c94947928e1dcc9ef8ab900322cdc7f148f785ca06ac0da8041038226fc00c8de51d3a0d821e1cb1f013e4bd48b0837f05ca3054338802b07ca2c7c0d581b50f22099413481bf038248a43cc8c071a7e467499e83c3148e33ac71a891d055642c48d78de4878719c43b98947157200646e88b8686ff2c7c0da81bf03560dfc8b0922905ca00ac1e1826904ca1e4471b870d1fea027c3cc8d3f16290f0e9148b1f038206fc1bf802b16420f0c3868ff525ce139471b8360878745841318b21163e027c91492f5038206fc3b9837f244e16cc01588f724b24b9c58184e5078623e4858879d25aa3dd415589a487870d940ed801918f23de41e18a4096432c7c04f837f05ca00ac4ab917a86ff0dfc58fc88922e50dfe29c92270b66458497a9229038206fc3b9809f11ee0dfc581d1ab0e1a098c1b582ab16031e6c57ec3a31ee90dfe04f802b15fa0dfa47bc1bf03820b94015933d270a0e5492c88f712ae30c257ed0c125690dfe04f81b5037e06ac0e08539244e16c497a922905ca00ac10185472472301c4ab80c5256a0dfc9ff8dfb0f1a116c238866f09612b3e7ad8f8105fe3d9a55dc3651c6e1bbc9c6836515762a6253fca7f18e92b360e08772957339745908be09567397417d83091fb123e61b7837504c623e24b3cab9146a259a548cfe31f820bfc813494799963fb47f4873b1fd51a3e4a38b828a1f2fec0be89b4876347cc28781c6874730ac1d88bed16860e8c5f043b18e6a2cdc1d883bd17b10a967ae8e91060a3e4a03fc07f054906868cd8a4f03410e560c1868f07292a0e9638b0c83eb07c40fa80728097012c1ba4a7b8f76100a117c22f1ac9100e10b840294bb01d426f4a51822a0cb4695801a93c7) (q (ReplayFast.packedGroup 6 0xb9468848d985ca236208ac2e5022906ce17281b28c130b94304457d85ca15f2480c2e51201292e1728c4c94830b9467f460585ca181251bc2e519750fbe17283ee8df70b9437d49b385ca26ca208c2e508211ce61728738935b0b944d6407385ca01ca2cec2e50b3922a617288a881a30b94068428785ca0a1a0e9c2e503a506461728190851f0b9414746a585ca1a92505c2e517e527f61728d6e80830b9402045bb85ca16ea4fcc2e5195507f617281fc93cb0b9463e49df85ca27924c9c2e51791260e1728b9292e30b94589495f85ca257a14fc2e5053d0e06172838090970b94425484585ca21124abc2e527b9200617288008fa70b943e947a785ca1e9a08bc2e5022d1e6617287988f230b943c848fd85ca23f22d5c2e50b55169e17291388b2f0b942d3454b85ca165a2a1c2e50a95080e17282028a7714ec2a4854318dd14ee532853b14c119de17291190cee285a2bcc579257a394c6394947a5da2f32272d16104460034272493b80d637d249bcdb71be924a61d58eba924307e451b4303841a484a08cc1191b4107de17281f686030c047ec830d1d450c0618083031dad0a163ca8284922f07fc6db44d38d9223ec87284d291f7081c90548558a9e215245dc61b04d5223622e849a84ab0c5c88f4253849e36dc446825504ba094c7884255911a37bc12a8db0913b227412788bb22c2366a45dc89d111a093c12a91611b192276446824f22c2385a446d16b1b7921763428d3290570a5445d48278d0e1aec3d2d41b25b508a613187a50451203e93588fb1dc107be17281ee88530b944ef433185ca03a49da833101f24582198c2e5276a00b495380bd01d2030405f80eb03d607cc8af880f0b5e20ac19890f908524fc2411cab3159d0cc617580a5066100866e08fb31f6e3e840108e9a901f03a48b087c985ca261413547b3842a0db23cfca6113f204bc505479380e217d493f4785a6d6280a3bdc40b00e24f523bcc51f268d1c4e05d86c31b6d1b866108d7503861432366c095089d1b1e35f8b6d17e51a2e186868a8d43430c64d46938a0a209a345c73f154917be2f7819d033639522f7cc8d208115ee6ed81991b2d15d67088e991dce006470c8a8889df3b4c765843b1b4513963908476862b4ac43698982835306a41988a5317ba06a427280191a1630941a98f6683532f745298aaf09de3094103833b02fa30e400c8bbd10ca21242ba8aff06d2300c0a481a9009a049c8c0853906760c5434a879301f115d627783d114a62abc09384e5049e00649a98e8e89df2abc529836725922f7457f81271b6e00649a988c31539139655783c117b90c5609383b70629136e271930d1c4513566db8d9e8917170489b8b130ee107fe172848a8143084c050410d881a043203fc1ff00fd07d60f981f487cf0b9426a41798af605e206bc3e701ad132e00784ca85a31e2c16844d785ca24da268c2e50f3d00de0be8036836b06d41728cac88df237468444099afa36b21f5c4090a2d0fa609686cc83a71e740e9435f8056255a19fc74b19b50bbe3dc8a4a85a31e5c49d42a387d2315a13bc5cb09dd08fe0f5920d018908be4f9878483df2b6413e4175a1461ee43b586af0e2d00de929803680f70154616403782ea180c691807b06be4c0401b82ef03d2084c4d18c8b0c561d4c3af823f253609f40f780fb001a004c00b84ab045e1a943bd84db09ca1a6c53a423f80f6180c691835f05de07a44d1862b04260f44168823f054609da168c6031a4605d41af9301006e090419f826b02ea180c691807b06be0bbc0f489a30c5600dc980824105a2291c19f821319160a8c11c888d1bfa3da42728e7886bf085c177407ba1e64534879862b0afe180c691807b260205d401b8241067e0bbc109826b1bae291c19f826b045a4bd487e802f01f6359423485471cb217ba120c0f906d901ee879914d0c5600dc30182ef03ce01ec07d84691cde15d411fc175055e090411a8c2906ea0cfa03dc1870c564c0401b929b1a0601ec051846f19520bac11f42efa61203da0bac85d21e6494c0ba857f017e0fac01b860300aa0abc268911d116218ac255840305de4d0c1f780010032306c1af8fee89a311b442e4175a4a605d21cac2dd1ed10bbe1f586030472375c9a190e10ab615642648ece82eb0bbc0ba84ab268637d20bac57f1a1a43cc1ca911d05de05d401b84d108d20f446c844d18afe34343cb879d21e60bbc01b862b08d214b46c883831bea1a4c28f80c6872b11b4177d2f50afe05d48e180fb05de09d4903817f181a0f447bb42ef8afe43cc01b862b122a03ec36193ef00c2018c0b99421017e0fac3018403072a35dc7fe8dd70a5a0bbc26b84d0872b1c9c1f58649072a0fbc56b90e08c8f099c38992c90dc117be5fe8a470bde27f454d88e7154517be7038e411c920664759457f8c0615d613e851d801a43f2201c7a1259a15620bad0f302ea462490f4175a1e600dc0ba82130806494c41e44038426340c05083cd1b2234320bac59921e500de01b8db700c6387201bc403006e172c301800102e9100e2e593e5006e1474201846d2536340c0a68917130114762e593e5260235ac0fb860309de00dc6868b9504fa005c17a440381f612ac01b85cb27ca1d5c201851d0e964c0430185751ad6152c39c8c990bba226a2bac0551de63da413588b68a5b) (ReplayFast.packedGroup 6 0x5ae2e587570c461d2c4b140eb9a8e03ac65b85a3033e350c3f885f510de23040b5419f88ba351a0b5cd5b160a33d20a3c8911a0903ae2348d6080cb167c0cf87410b0900ae0328d6702d600ac0758cb71aaa13dc0038cce81d705ac6a380650642359c65b8d611aaa4f842308d428057068c0b58d4700ca0c846b385a1196e35846aa8ccf01e603ac39d802b19ea152c00c81410b2e446c10090ab028e2de20d1c1a30586057c6b3830b02fa0c846b08cf51ab6194c52242c3834601340be83211ac2345407c8cf51ab6194c12e8b168347351c0328cb701e232920b5cd4700ca11ac65b406580ca351a09ec113027901960d18d670c26350c16181a31a8605ac309808b1ace0e9c6aa93a31142229c3e388c511be339c03284510b4631842638c5c80cb021c30683210b3e4f048e284ab1a7a279c0ef8cdd14ce019402c8ca4874f068c20c42c39a9a160421941a382d6359c30985a30fe221fc45393a31aaa111404583210b3e068c6e985950b0e323c5648c63095212ac30c8b7a8347168c2cf8c5d18e612a42c68c7518f218545b7416b874e35540b586131ace068c161811307ea106622e8d4287eb138c2d185f50fe221bc460813d105634a2161cd5109ea333a0d1cd5109ce35320b5cd670c2617240b581a30b4611746a190cb003233d20efc5a30b4210620d1c3a71aa905ae1d38d551ace184c39e8539074e138c2d1859f03be07640f1877d09d6156c2788a5f18c6163c55f81290346201440187f710c605a40b5805900ba0cec4ec8b0b02fa4b246328c3f068e0fd460782c31ab22ec2278cd670c261a8c2cf84ab09e2163c5fc44f18d461cf429c84f08c33185404789ec89e3077c0ec81e3148626d455089ff00b204a48f744eb8d4622fa1d3c4e31ace13ac27b84f1074e3532278c4f11aa10e9e2bb808b074e0c8469e860f08ed0e9e6678113074d184e1908d608aaf01c42d1859f27d2155a307c51f09023182219c45d1aa90fb63298cf487d3117ca128d42874f356c21a83a6864351ac1f48d431ace0c846a38433196e0fb46a345578b3e5052219c4f708d235521f6c59f08d250946c48d5487d3117c6a3409380e2509443c8092874f505c652432188da351a18ecc2317c62f6c1d38bf4860b084489e42bba2f60aec21984311bdd0aee5069052856b0aec4e6829700090aa630792d88317189430f89ac820b025433a40a1985e2982002c0a1161a05f463a800503160aa4082418b841e2982082ca6102fa0014050810503162ef2154c35119ad062e432881f00ba49a2082c01916e20b5456d40a1800a2ecc0508e79031604147b4809914e9062e0c580bf19b201848fe80991859062e7b48105a7b24ed441e833b29460b1a050cbb3000a0fb405081051cf2062c19d82a8831703ec0c5928f02fe26147b5418b84ca03ea082c0051766041473c87c9046a03e41638f68820b00145d980a1031602fc12783ed00c2018c077880104ca4a3c686810523fa2a2c3e6817f124e0ddc3618ef91f3e3d7c7ca8e9302060c1469a881314e50286050818b130a0fb4423849d02fa0ad41d88b6f00322b04499893114c231d47b983f11eda1ed44328ac70ab6154c4279049182205246278e35029200648ea8d0d006e08b47b8831d0642172430992e50cfa1b2c71243b18a721c342a342b587da0aa61638d59046a0d842a982b48317062c05f83ed07620fa468682a9006e0f4c269c59923310fa605f8265175d0eee01b845f03010ec60c58213017e07741dd8d0d0552190c1d843bb842602fc0ee818b014208d455191c104ea03e44428a3f167a29642564275842649240788618831702fc5d78265042602fc1f68d0d05521e743c782750f92018403185a7130a1c241b08557115502861cf80a107d2134a050c3ed21620eec1cf818b0142134e26983b5077a2fd2269cb7507722cf2050c213017e02844219441022a1b0a1ddc4d307763baa269ca89076a2a7a1f4c0bf1a1a0aa401b876c878f214c4fe42c794b22982002cbb31882085c05f81dd000a085c9648db7017e458407b41dd92be009c01580f6800b310453081dd058e00146db82691b6e19643c782651a19001605f821702fa03dc1e380a5000a27ec58885470ab63a921e3c217017e03dc63d81fb17e20fa41e48c90858f4e9c8a683cb017e085c87380f71dda2a2a0eec2c706764e9c0ee42c782fa0b1c5b8942b13810b1e05f817d03ba4e9c8a6914f0d7a006402a83c715122dcc51291d51a1a134c1638b468d7b151c46441dd8d7a3b5c0ee943113830064464c55b1d2905de1d581768bc723242f1848a8bb7015415691ae8653110419489c086fb0b2432585db1de62604176837c85cb3b5c3748e9884830b9412046c785ca1b1a245c2e509150be617282f886f70b941bd4a5185ca2942042c2e50109012e172804a95670b94723497985ca25e2465c2e511952616172898492c70b944b1420185ca0802297c2e50a5d051e1728146828b0b940a240f985ca03e2558c2e51d61026e172809a870b0b941c2413585ca04d2166c2e505992a961728dca86c70b941b14aa385ca393a54ec2e51c892426172890885970b941654a9b85ca352a30cc2e50c310d7e172835e8c970b9432541af85ca06ba548c2e51b2529961728ce887d70b941f542ef85ca0bba237c2e508dd0b4617282d094a7))) (q (ReplayFast.packedGroup 6 0x2dfa0a0d14f0392291c0b483cd018601fc05d875f0ea60fbc6b882370c56188c0a2840312c64ad45f484b1028107260b480c30b3206c4a5d83ee83631edc44541878b9a43820b4c5991b1e1dcc06180bb229e331c523816908da440a0b4c16900322d6407e8fbb18e224ba0b4cf6b1c864e244f741419ffe3db400c80fd932a12945bf40c98ab613ca061c0c901861ee407e890b0cdd03f605d84a92731032673480c380fe098c134914f01fa16642999199079a030c238847923060aac6368dfe818703f429983cd0b32302c03f8263018603248a78141281205a41b78339120e513c2ad41698176453c07e8599233201fc1318533079a11dc8c182ab235e0324a048c0b018635941b78339120e43bc29e8f8a828303f429983cd0b32466403f826304d2030c05d914f005a32448af8987055616bc6368141013e0ba207ec0bb229e4bd403f826304d203242d283cd1cc237fc05d80c3229e1664064807f04c64bd42d283cd1cc243f400683d724121d4c3af826906de061c0b440c3819201fc3db8369018609a497a85cd04c643f49d7800f01fa18a42cc94bb0b4a0f5c1e68753241237fc0b4ca911be903f63db80bb229e01545a988430c523982061c0fd00fe032405d914f04d2098c2cc877323324b6c061879b039237fc6fa84b1090211dc0d88169037627920e4c77303e607ac0fc81c922be16bc6ff814192f237d2061d19905560abc061856481fb450c2cc8c0a81934e240a080c9228603249c48533079a16640a081bf229e0dbc017922721aa23e42d9850d27be33f46af8459271d03269c48599229e03f41b78533035a06dc1e68141037e02ec23b81e30402002c00989e5008222541f28d5f019242f476f420181764e242cc81bf08f211dc8a780fd23320504247802f11f2301c22a84b081fb4e2429980bb03c64e242cc853301760f340df914f0f6e466496d847708f2460c07e879b096207b62408df481fb466407e82ac83c72acc91d414186aa243a03fd35300fd03f68a480c30e4101fe8a780fd079a050403f87b70ebe00648b08223044a00342d8827f12d6216c3978ced06ea1caa03fc5990446003c07e83cd044a16cc17b800d0b6209fc2d7800b23da458403f940918160ce447e914909c901fe8f684d3028203f48f681e30eaa1c9439188c300fe45846db8223001a11dc8e2889280ff1e541c5807f055d078e8f685990ed5077e4ca82d315b905068a78141017617e44ac81cda3da2c8a0a0c0fd079a02ec8a78b3f16c208942d88223001a09fc56e91ed06a2094c12488cf2292128c4ca8a2716fe2da402b8ad081fb47b429940bb814a02ea05ecddf1d2102ee2cc8213017642bc0e687dd288102ee05d8055079a05f48a780fd08ee460c05e40fd80aa05f401b80bda3aa0c9a05dc1df01fa510406080bf017a02ec85783cd02821d7c3a986a51be90506458802f26a638749138abd0f92302c2d788fc81fb36dc0308213126a018c0ef80fd01da1e9c0a081ad229e1e6487384ab077638740c88c0b198e3da45238e031859077e2cc81ed0fba43fa07ec213014a50841a485990426029407e80bb122a03ec03194210f22030460392e7217a196a0dfc1bf1599076607d80fd018205fa0ebc01915ba2dfc16a8b608347015490d419f82d61ef435888d482d711b40a34169814e027c0dd801b0b4e045c24941478f7a424c02a827a82074ed497a907d214644648b0867120f205f40038ed1020633b47fb90e71bda41ec36682631e1e17240038ed10032118482c85f5028e408418693c4828f102c2ea801907a60ddc4108fd307061a847a44103a5ea1ef459140eb836225e2049c4fb0ef1017e15b89a88057017c9da802a80d3172c3ab862313be170202fc05f1ab501960058e1c80bf03ac65b806500be3584034887f028d01a66aa87d10126354421e80691949024e015850909f6333c0b58d4c80d3138c6aa8d470056117c6a18557199e009c0eb405f80ca138c0758d55196e00ac2cf85a100be1f4445385830326066c66785030a1235346a884bf087a040c6108ca480bf32dc2d1887f0fe2350c0758d550056173c9eb8ca5087a205c6a384351a7a33cc66e80330baa09649b98cf5003e22f43ef87d90b8a00ac34a81d90efa006432980d50be223b43ff805e80cb024c6a180691ac201940758d47196e33d43298169194a10d406a825d1a7a1204679860f19ba00cc2ea82711076339c14b8cfa82d34f64015409381d64744034cd47196e01a4652845f1a8633d400c809280d301940758d55196e01a469e814710f621c40ef8cdd19c600aa034c04d0a7201a420a843f10ee1ff401f8169261a35320b4c04d0a72351c2d181d903c6051c43f87d102d6333c0b4923b0956297a0b5c4ed281901960158d51087a32946bd8d51086234f421e8ca51a8e32dc2d18d150dda019445088a310de1f2c0a38d610b8a1fc46a18cf3072633742e8825707da17c20a3c3e91a8d01966a38d51087a32942188d3d17aa00ac032814705de19ac0cf406581d635546a38cb7005635840328d2903460e4c0b5874f0eb6277a0d1c0eb08ed05ae6a3802b11720e4a0a3cd471aa210f465284311a7a2f5401f802b0b96117c0b5819f03461ae48fd930b0cf2051a0d1c02b007e351c5ea816b0b961efc88093e51b66122425585db19e9067e48491230e1d) (q (ReplayFast.packedGroup 6 0x4b5433880150a5201fc1478333104e1ca4913822b037a003461e8152851f0cec2e7911080870cec294807f051e1ef48f692d5135e44448dc866f068a18e4a37840f00850a3e19d8529116d0a160a584b482eb18a424785bf02e909fe14e822d128509c63158623078d097653b8ad512ee2bdc57c86cf15e5077601b91d4828700bc97e807f0285074e05282cc837f04fc10981dc81bf002c06f419f8a46154a06cc21126d100569da80150f7a05ac591911101b209a46fa40d98f7a05ac591817d1275011e003851480871a1c97e4015895206fc00a801300863a1c1af8c88808709c40cf8703095206fc021804702fa353c9a181d3083e147c2a780d914821c4206cc16b08d61dcc4ee84610f7a022c337889d214646e431c856d04ba331406c924316460c747ba40d98ee60efc2bc80d91ee909761b58b0c83a712a40b587bd1165067e12e819f0f7a074c97e87bd03a605ac35a8716837f05ac3de94010cdd029e053809f037d09c6254934302fa353c496425d895221aa12bca9307b62382110c7950da62ac20e9c84b0d0a18f45e241bf8bba107c265801a832300e424d416982fa05a41cc415b80ca35f20a9c3d3050a507a09dc2190405009e013923b156604ea0a7c53709122482088c2c11795030e01290f5130e21b406140bb949e1b5a04dca3512c101ee2e7807b0d0e1c9c04d407b80f64f6c16d40ab824e0edc75d407b8222019434380bb01561dc44ae8065022202ec05587710d2601ec0f381e913661a1c35989010d8e0aea055c07b03ce07a41478065229a1edc34390ad0a5a04449be80aa817701ec0f380650d0e02ea088c07b03ce0194343874b006e0e6c04dd3e305ed01ee032868700f61d2c01b809b01770e6c25982f6813700dc0f98a5301364c2487f407b8d0e019403d8c8714a60c943938203071e026c8af90fe813737c46db407b83e6019403d9187106d01ee0fc8687013601948a6937d03de24041b7807b014602ae3438dd30d7d026e29680bf015501ee192829f07aa026a032c0650d621d6c3a78a13103202ec02a93d714e9019650985cf0eb601ec3a782c90d0e1afc0e4806501761d9c3b2897b07060bac0a9922708ad01ee03280bb0eb61d3c34385cf259e211403d40658dbe072405d8c3121de241c3b38687023a019426f91df1f7e015453a406581761a1c3ad874f18621b7c0e486b7259e019435240bba76a02ec0be8a130ece1d6c3b2874f0d0e11e4255847702221ac436a88190e0644a415e86050c963672088c75b14261a1c2ac855b0dbe4abc35b81c90c0a2db205dc6870eca38740078efd001a002c3b393b508ee01fc509875b0e9e173c9eb911501761c5c10c93bd0d0e25443ad874f03a60724302837d130209ac066838481774b3c22982c880ff02ec88a807e817701fc05d87630eca48a491b40bb80fe4ed40df819102b6053c2cc8111150e02ec258807f0d661adc8a78a711ba60f343ad874f0392114c24091830592100c40a836f0e5500ae01587d483a300ac3c441c98eb61d3c2a141bf8322056c03f814f0d6602ec8a78e9f137e06fc5b08c9301fa2e045638b7e837f01fc0a786b3256106468a7801916c2056c05d80191671056e088848e829f04442478599022201fc05d93b50b9e29c43ad874f0a86074423b847908a612c20a0cf7921662cfa088c07f022219143208a170282053c6ba8599242213320a7c07f0222053c34385cf259d053e03f814102b6044432293570c921e748a785cf27ae08ac005814f11fa4e920adc1bd0ece50220a7c14102221924322879d00fe053c1358767037a23f2088c07f276a04442cc814f80fe173c91480550f2e1e3c3ce914f14f250249ec8e1d117609ac005800f277a0cd447e864308fe056a088c79d00fe453c0a0859914f20444359836f2452098c70e9409001e445a088c07f1c3a16640a08a7900fe003c9de800d0f1e1e748a7922904c6502423b83390c0a04441b789f3268e21742ec933282834ed403f40c38f22275203fc5990282030c05d914f00fe053c8cc81b1091e46bc0adca471ed1053e03f80c3229e0e540a080bb229e18a48d7407f82b60504061807f0176453c0a785cd037e06448d780551072187c16592c314c506fe91e83cd2536073a0c8c15b176a053c2e681410186453c97a90fd039e5024005800f0ebe06fca2781c905ee16f453182b906c206420e4cbb50e520d847b441bf920e43e419a865f0db218040e4419181863da20a7c15b0282030c05d914f0ee6302c8cc81b1079a123c8d78bb50322457c2d98f69005a06fc87c833515320d840a7807d0a2a07262c884e0837f241ca27836083232ed4a048f6906c2381419a415b828202ec8a7815b27121dcc0df91af096206445dd41bfa7121dcc0db81ad079a06fc0a080c300fe489c110815d08f211dc2d78e71090a1e9c869837e82d300fc135415b8f72242c9cb41418b32030c03f81410f1e46643218d91039205a493994a32712056a0b4c14101860154324863f0176453c258940505ba3daa0a0c59902d2050412b8259a146446212bc1690c5205020e4c7271a3505a62cc80c300fe49d411a8c0b1b1e0f346b841418186166403f80bb229e05a41e681c9148e050412b920722922fa48c1928f24d611dc11c80eb2826029c86042578962501480190011ed6080632981e38032) (ReplayFast.packedGroup 6 0x4b2419341cb86ca14a20e3c0191701036600c8b81048a0cec0df818f00aa00641b1836f046a38ec67282ab03f20dd45c18b3f132a289c5b0869f07724aac432884901b20b7c9d68313038e049c54440d9976e0ce42a086c501b1071e00c8b3f144e063c1b1836f1c760dd45c18b612556218c46d886511ca0ee40df824519ca07ac0f9833b0396071c8578d1f0aee289454041cba6c6001c0e54375848a06fc46793990d590d8e0c78365067606fc00c899500322d243648a27167e153458e85210ff60b7c17088e916aa2b8c2da8b82848b06fc0c78019048a0dac1b2829796fe2e044ca8b49127e289a122c1bf0425088600c8e7d1451084e00c8e5e837f063c02a8d0d04c600149d3837b031e01546868239046e4dd400c81bf08823fbc95d88f0837f0dec0c7800500aa343411c823703ba06fc3db93a700fe0aec1098e51245243ac577421380fe006407989fa837f1edc9358221048a4282079c6b30b2606c2002c00501e601541ba8d0d045a05f400c8b7f11ce2e02079c019144d001600c8a27000a063c02a8d0d047247541bd80f306c603e2079c0f3017e01541bd818f107a504c686823723aa0014899802d0036045c26882971b0103ce0df80f306f6084c00c8a8903d2063c96480bf052e1c344d18a9324523aec5d0816302be15ea14bc00506f6063c96483750032153c06383851fdd06fe002837b00aa343407d9413005a203c9f84005817e06fc14b800500aa02fc00c837b175e2a24094837c870b0d1c489437d9a1a0df41bfd3431ca10df625584ee86f701541a18d0c86eb01540c7937500322d221b6cb4505b22d2a1b0c2cd03f50316860801b018a1074a33849a86a345849da8984859b085c873836106d626149da80fb116243fc25582cd080a45343c68ae522c607f4342853711350b368738361130a4ed407d84ab0b9e08ac005911d24520d441b5817d07f628dc55291630b260b341e5874f128e1a944498e5103ca2a240cd927886c3439c10b818f044a45842d780fb21fe12ac1afc1fd1be90d6625c8db686ab3b94a18435181f20dac0be842913c245321a4d0870bd228ea1a2c0ef013a0b6a19ec17f28090cce92492d2832300fc0c8432f8d0e01943604143803e17143c9411382261a140a141ff89ae07fa192c51924d509de0639485141105060a0832f0eca1d5c315840503d207ac6ab805526ae21642ac8c2c82830cbc22f925f0eca01fc3158623235e15fc13b86ab0d5e1a148b3855b0a5e050213bc62b0c464b3c2e081f704ee41a41b78324865f4a7c19783328283156c29e8141074a3de2199d1af17750cbe3b28757080a07ac24c805517750c964d891ec8643355c24c42a3909607da0ebc74b03ad077e3b1876905ee18a423481df054618ac7c38e43244e27ba18ed4051f0d077e3b491f505ba077a17bc75d0ec60bdc2c9855085ef1d8c38686230c56077c3b48a7b05ee380452342f788d2292c38e42ef97de52645fd41df88d2077c7fa8ff1086e3fe20efc1df0ec652ec66342ed93f604fc75642e980aa36dc964817d04ca1b6a173ca93133909d692480ed01e2250413a42db8d8603a408a42d786120c1c76b42d580320154a1484a2835b06b40db820285a7033c00c8daf031e2d0450f9289127e2cd2168c94d039d0b2e99a934885930cc407f42c3870a294a15ec7051c550ae610994a880d315f43ab884b00d10a0e621837484871a3c5b741e385060b9a073c7bd0c7e46e407382b882d727ec75d40e78f7a46e407386211a89039e0b587bd2372189c37d862101cd05ae0be87bd237216dc6a2816b292e0dac0c5c18f14e905ae31f818b0f7a46e42db8d4502d62a4c1ed90e71d8905ae31f82c30f7a46e46a28627259a062c073884b0a360af4207880b02d616540f190dd22962a9c121823905a21ecc1b691b724c648348ab881d06f50b0e3de862123710af63de91b90c7e0ae6310818b21261ef4313841101cd078e0f98afa83a3193c41a81d083af1d5c2a1418f80322b740c781d700320b5c4ca41d7831e00640eb94b0839b504c452418f83c6063c3e081cc83af36dc471818f831e05f40eb429fa2c22452143d3430575077e2c9855a837b01fc577418f831e00645b0418f8032077a0c5c18b13d1037e12780de82a7093c12988c300aa1efc36a820b06ce488c91a88190392437c3b740df9186094a021cd9d047a063a008c07f067614a400880df00860cec4df83d3074600647c08f7d19da1ba475d8bfd065e208a021c2b900860cec0de92d527f6054c0be833b0731054e008833b0a520ae40de89bf0032010c96a921702a6474c14340eb951a03aa143c33b0952349a0dec1530572010c3358669067626c411e86210c4e253a0a9c2b900860cec3388161136208f413992170306189ca5e82ed073a4ebc94c40df81be0044021833b0a5201fc5238fdd22c64ed423e82872452173c11586810d060cd4943800d037a09f4a0f40dfa4520cec294801100fe291c06f879d276a11f466440df802201fc927401186761ef406f80110b7a16cc8d48993109601543de827a80230a7c19d801102a6037c0b5804308d2502415c823d28e50ae619d852905b90a7ea5e80de851f0cf451041538676037c914835928ed037e3de866f23720cec888804302a6173c9eb822b01be09aa0a9c9af067644443de866f0c72))))) (q (q (q (ReplayFast.packedGroup 6 0x7d65dd8173013a4fc46db806100c600642158311140e006c542855482e705cc18c847927e20d640fa8ac305b6129c0608d0f173219146618e3482e74fc41ac81f524ce05cc1a19473140e0a643444319a7e20d640fa926702e60d0ca398a070d1200dc14ccdb51776006402a82cf0726129c5ae8b27093e3d1414c8f0885b70c449f88db708ea018c2158ac3010e159c54a856103eb4fc4929842b02e6281c23c88cd15a61e3449540af97fa02bc5ac40c989c603220f7d0e714e9009e378802683c71efc8504031a1ce00c438683d503c642545738fb483c708047c94031a1ce00a401883610bae0ffc20091f51c6e019c2ac81e90f1a00fc56989ab1dfe078c7da83491f61078e00c8e7f20f900c6873834304a600a41ea8db70062006402a8b7f1376195c329908f20263c640f18f5726fa07d40c8821725922d8c4d980ed0ab216ec0a885231b3a422484881a7169a20fc7ec419180ce064425841e380320a645964031a1ce0d0c01483d51df6086c0f1821707fa085403390f50de2030c18e855122e600c471c847b251e3b5c01181ef0e5e03f45448f8703363ec422e84f91f323e8c084877a83df4df4159819083c70d0c77d821b1f6a17541ea82811b6e439c01492c72262156c2ac878f09c614646ce89bb03c64df40f78f9902a2148c20585f5034e3e8c7ec867f0b5a4ba20f1d0e7068636dc96385591b3a14642ad84e322621e3c77d8f731f6a0f541f4806107da1cbc6bc8f87067a19444e5942901d21b0c16d81171fb23e8c18c81e287db439c1a185591b3a15547b943e9a1ce0d0c6ce8db7258e3dcc061872f0aa907be0f785b127ad0f5e49180d70b39080e101811714b90f5681893d687a30da42ac43cd835a3222023c04708e50f1631a94c285ef363c17b890e845308a40058e4a86eb01fc544435fa5ea11ca1aac71517f90b5e16b888485e729bc39b8a2a850b278c3cf417982f21dfc1424243923e36da0cfc19f136507f630a8fb2839b14e40e681fd271232241b782cd247643ac87186ef027e1dcc60591990f7649ec4db866f0a1611dc8a4848106c637d20e6d38906de0b34377927b039907f62748b3e839b1564644836f059a48ec00c82f321d61bbc23b81ed09621f04851844f0d4a3d9447f411d8f761c82081c48108ed01e614a8a0480db00b40be81fd26c60054081806d00f211b41e290a3089e0f6c1cd88571ee9040e0fe92f5089e428c03f801502fa4d8c003846b02063bb408e8f43055e14449218afc823b040c873817d002a4d8c01684a9045616bc4c381bb06bd040e00a80111ed100560e6818f03fa00b404f8103002a006c11b858a802b4d8c2358015023a073403f801902fa001c9da92b120e241f41aa8aab0a2904760fe936308da0734016844f013e063c1e3811d046f006c11b8666823b073400c936308d605f4230846d214647ac03f8243000e4ed428a8517002a2aaa081c1cd26c611ac016817d08c211b485191eb03fa113c03f8019000e0dd466893b50206090c1e38515023a3652081d36308d6040a1bac1cd26c611ac0be846d03fa113c03f800707a60dd21e3c17d071d0dd60be8f4322960e3a0e6d36303fa05f423681cd089e0e3a17acf8f1d223e4c77a84b71eb907f63cb81fd0c7e52dc17a924300fe48c402a8afc85eb05f405b805506ea0dc2161c2c305e907f61e381bb00aa18f431d817d005a261c0fe80c31be90f1e02a817d016e030c1b843c58ce2123c9da846b23310eee12291af059a0d9414b4221859e088212bc49d04ad0a8e3ab82a2874f0b3c4fa40bb89fe02ea142c53f0509076624e81d8874b215461842d785ae226209ec501027907d60f381f4859f06fc16741138a06044a1d1c70d0eed0e66323818e872b33547534393837e1952042c2ff098102060408084828b18ac0a24379837e0de21c7c0191c5d0e2e1468c9c870b16bc21c403da1ce36dc91d803d13610b4e7ec8c371dad02be00c82d31311014602880af25150df6166865886f70f4c03f83d086eb00940be8a2e839b01540e6431d89620c7215bc2b726990dc67608dfe85b331d416c8c4086c70064189d43916fd0b7e00c8998852f006414b42aba3022d8212bc4a702fd072e36a92008027004c005886d0d3a261c3c841c78b9a15f44f087651f3a260a0b8c40b0285046e1669266817302e40e3835b0d3e1eac12b80192562063c4ca820d00b2388408d8b4916ee1b7c0ab817115120aac7178b2d03962cca155c18f01b251420b8c0190172265402c81c706b61a7c3d5825725620f140938bbf196205c45b094590bd6184436640b9838e0d6c34f87ab04ae0064958873505be2a24103812706e20aac05c933716f6085c166836116ee3fd45758eff02ae255c41742df82fa00645bf81c706b6095c00c92b10bd21bcc5b082cd06c20f247fa8d010ab2343c57841c784ae071a002c019170a097c5b280050d2d095e39a818f04ae4bac073801916c20d4c95588650fee0aac4ca8e2f0ea249045bb90491691039e00c853901ce2654155c17d000a0c9a073c019019e395c0738e2e84af006439a8a89078a049c15582df00b20c4c1ed8ebb191248ec5b087af04ae2efa189c055031e0dac3df85d7258e07a439a83d907e60b7c02c82ab00322a240938b4906823ab4644923b1b990b7e51982ab831e1cd40be800503f3) (q (ReplayFast.packedGroup 6 0x293c0538e3e808f01a4062836f0002000c01e80910c4e01fc8f6817d0ab2156c2ca80cd297a506c949823d0a26011a066c36f0ab2055c2ad8a8f099208ec204804680d303140018069007900060628003007a0244313862108ce037400087c1018606342ac93af280e116a000c03d000205f41c784670006037423180cd0a3a196a066c03d0122000c062846302c206142b88eff0e39031601e8147000700f4048800100fe05f48f6866b0952000c85c80cd04ce4d0c06240cd800606ac01e8105095219a433586270c42033454e8e0119fa108c53540cd800200f40be84a9020a189c8f693af019a19ac04880032172060c0d5846900fe1884334836f259a150c1498a6b070e108c06881ad01ce09a453a41ad871e3e2a068c36f25de153c28988a9036e277436e82a517e1000e0d5803d020a117c234809100fe188425486690cd6189c00091ed06f60dac1b280c301a215642ad84030e7206b49d78c07000506b69a1824d0ade455a0d5c46d08d2440c04840c59bea00641d3891b01722e0a000c00108d211b401e863f012247b4131938903560aba000c03d23da00041318a5a800300f48f693550c7e486c313862104c600046b88383018a0dba09ccc8514d9037601e863d212647b490d80dd1c760dba06ec1ef007a18f4849921b06de00f409c85cd271208ac00791ed0c7a486c0b0809100fe037425e8463039e092ca5e81eb07a206e206ec03d0c7a424c04881f3047e037209cc60326fa521425e4105801643f2062ce01046a1792048c03d0c5202448f680c5007a19a4335836b01a2098c9c48003a3da0dac01e866908d2030c2ad855900062c2428a40c5807a2a4c1ed91ed0b9a098c115800d133e296c7ba83c70079024601e809107b62a4c7ba8a9307b605f400c80251512312c8c88a271d76049c59f4091807a47b41b580698f82041413d403d80d200f410491ed042609a46ff4069841247b41b58365052e07bc6ff803da3da09a410484b100d2117c23491ed01220dac01e812b06d60d9414b84b10ab615641ee8515039a39c409c8137018900f601e90f2812308241098dbd041200f4258809121e64522048c46d1c5a02444378209007a4404258847b08be11a47c28f8d00e23a0c22584491bea29d479085f30abe09dc28f8f888123082401e9101096201a422f846d08d2127419d86110fb638b46fa848914ea2a340488f7522062a4a048cf8500e2007c1ed837b035a064c3d18bb50122081402c8d4114c2047c152403d841212c4034845f007a09bc92f88f684df082431184b100d200f4315846d08d2121c244826f0bb601fca4f8a9b27120fbc24a8a89050f3dd471682891e4109be878820909624a3c2bf4069841201a42144209a3da26148f6826923da082423684290c4601ec3ab857d0b9612ac1668263045622c400585a90d4a4bbc15d4245814a018403187dd01da0ccc15c87a7147108261a8921d23d907be13491ec83d716e411e8384807b07bc31586290f7647b41b582cd0256101401e85590ab607ac18e85931ad2364420d8d57198107be3158629059a47b41b2836b0ed20f2c09581730ab2156c18e8145259e132428a8c37174d076e60687271525068e10486f483331edc995418b8316017402d8954831725f402c8a10819336dc0c540c3818635cc061812b0c52189c3e0819908d219a40d190b901a2439c8f6938906ca09bc0648a1503b5068e0958629018607bc00c871b031d066609581a30e3901a60a0848700d104ae06182cd025505ce00c8245062504ae06190e723da0d9414b8a7481b700647938e3305123dea061c73324a604ac3e087bb02e6173406d80c308d206e2061c1990185036e09587bb0f82440450c85cd0c5a18049f2878f06c20ffc06d81e703d605646ab89a90eea49aa0ccc9e1244e145a061d2271d6a030a0b9c7bf025744c40f586590b9a05cc2db85bd0bfa18844b8812b21c2355c50c8049084e14ac6e44173a26207a432c84010b9a06e4234845f02e618b42588a190eca1d4c9138517117608ac1b985c1001645241d1824d00aa1b64518417389520a1c49640c389e6030a095c5b70c0217f48678a4c81b739d452640c39cf21bac63b403d8776063a013d11f120e367456f402582e6009494f80c327e218f424c8039220900965dd80af0622281c00880af00aa19d43dc93f102e619c401e82990032009c68b8025151206641ed87588137026c4b340c382e6030c9f840af82e64fc405780c397764fdc0138173139e4fc487a8a07138e0e4436a802906864802012c0251cb502be9f88bbb068600a402a89ba804f05cc9f8806b004e030c0b993f1025600a40338bbb25d60b02013c31117760b6c0b993f1059e38dc05780db004d0b3e0b993f123c20a6409580db8622281c061830b059e0bf406d87591fa2173c0ad42db8f8204145dd40c38186068c5dd40c382e61a9c07e4027804e0a62012c06d02e64fc487a802501522eec18880550de2030c8a38e37235d04ae5dd93f1005205cc0338055025643f43388dae85834fc40b991e105823b2a167d3f1060e439c50342c180320154544812b024e0e9c4a58a1d24362cca14ccecb1d9210b4769409b813625ba0fac9a117460b044e44173977600649f88db702fa05cc07480ef014a01540df8a89094e27e40fa92c7059e185c09383ad1d95) (ReplayFast.packedGroup 6 0x35e0028a74810712740418eaf0c5e07747c8408d8a4e154a044cadd162e185458d408784d60d32041c3c51ce63aba040c2d107b501d626c855a80e705f45bf82ab144d01860858130804f3e1c02a818f00c2009c831826500ea3e1c0c7806104ca379c01390630b9a02047c3818f00c20994013906300023fc400c80731295020606a915f1cb501d607d84670e8e2ad2039d389011901867c3818f004e418c018c0011361009e3088f8720c219c410040179f6a0c2c74c4005804e14e49ec8db70106009c95880270a7200140c98db700c64f642a3801921fa01cc6fe4005804e00c43c28031004e151c0188027256a00c40138539000a4f646db806100c603c407680f52562006492485a71366005c0c081571a5e1654a56845f126a1b84397911f04d23da417f8f5c8063009c29c93d9010636da013cdb727b226140028db700c2018c07880ed01ea009c4af89f9180e060422f808727b21c346db806301da03d4013895f01e2001427183e50a0e38d415692c90dc61bf47c68f911f263c8471684bb1f11009e6db806100c600c4a56808727b21c34018854f028e03b40028ac51b6e4b2407a802713a6331c17b83d706f5009e9ec870d0a9e36dc964800500c2018c07680f502a2045436180750102294422e851507b6009a03ac0f501da36dc96493d9158a054408a800501e2035c51c8aa303e251d2018c087028e4f643868db725920014030806301e203b407a85510f6e00c4044859b08ba054403a8115147102262a980051b6e018403180f101da03d492485a708ba0222018c087028e4f6438685510f6e154c6db92c900c2018c07880ed01ea52a40a8816113ba00c20b0c5230d22080a0a8d3d907b60b5a018c03107b627ba0a3c08727b21c346db92c9028e0544091837b04ea30347ba415397ae0d1c5f6415181da00149ec8ac51b6e03d4491839d120616cc9eb414781da00149ec80871c6a0ab45628db7259203c424e80cf11e60f7c09181511be2035c1cf845f08ba3e3459f872f17fe1cec0a3415186f62bf20a3cbe70a1e0f145c840b980322ca2043c17d010e06fc193808700320d649d38b83144e02e459f40d7800a36dc07880ed01ea248c06b8a3881cf4e9c00c8b89145602e45fe4087810e0df43c58db706b24e9c002806100c605f4073846908be030c0a382451bba0d247c640e781e200141ac84ab01ce2e0425693d912d61cbc9eb8bfd19da16cc88982ff10b630b44d390b71eb9039e07385e91f1d051e7b78db7000a0184031846908be3eb41228ddd028e09e2073d3d90dd605f45bf84ad028e28b2043c17d06b2021c25593d901ce243421081470dd63e5c6188c6a828f051c2ac40e782fa03c40028359010e26fc07385e924a625aa073c4ab06b205f40438a4718ce1084073814786863672073c559082e320a043c4ad0bd63dba042cb61177a2b1c5c04083930a1c32002c4ab006e09b49ec8db700c2018c12780f101da03d473d808708ba051c0028f931f223e3c7c2826906863da42e9807302c202147c484f9010502167c186e91dea086c03885f5081633c433d880d115e22b43eb887d0f9608cc539844d0fe217c418d8635245a158c0e840739b6e09a47b48f8f27b23e4c22e80f101da03d47c586e70e1a0ec47c58f9102fa23646e9859505e6058c8b98e90800b03d407680f11b6e018c030808708ba00dc0be801916fe001467089972562374c96480e6800b05f40df8db702a603d407680f11b6e018c0308087006213e40024031837e05f42ad92c90d35001607a80ed01e236dc031806127b2021c22e84ab02c206fc01b8e7b02fa374c2ca839905d215644668519000a0ffc0398151034e0d0c018808504023fec8368fd70dd214c2042cff920d63f540428f10800b05f400c8b7f000a1104a36415389c6054a0b0cd770b75020e6db80ed01ea045c0cf80830d85054e0fc855a828f03c40a3814b803238b20a3c03701e205f40a38b7e810f12ac01b84770296021c9e0856b0e59052e2558477010e4f0400d81171a49051e7168e630ca63992094c1f5173e27140fa8c26824705f40df8616821f32d46a289ea820b18a448840e586023a8206ec07f274e222477e40d193aa09aa066c725031103169ab85aa815b0654094812d1541029e5cb88b08123043c1aa407d80fa2292046cde702be3b2a034c1271d59015e00c865716fd01469ab81c8801331d44ed800318820b645b78bf114c2276c10883b523b2219c469886311b621a43f588650fee12943da893112660d4c02c830300a224940f080ad182602340b3807f024631e4004874305522c1c2e386990bce18c4406400393b6298400181a300d204fc5308c7515822fc409380571d5a1c041a08b0d18224a245d98a7f0c6a09fc5f88ac114c2049c41887f718de052c29d844680d3000c09f89db14c2068c63a8ac117e2049c02b8ead0e020d045868c111b3a4a241168bb314fe016425280e480af049c1b580691619000e10a8091042a2a0c63a824f0006298403f8c7900ae12942f68bf116de1c04130866081234bac20380df12f901a6001805709a9011e2e7832e807b04fc3e78eac8007054c15a4001812200f400181610002514c023803d000601b406e404780d20004062803d000609cc04886270c420dbc02380a7020a108c18840a78712055c29a90ef016a))) (q (ReplayFast.packedGroup 6 0x401385cd00da07940438fef003211a40088a8924f2066c9138e5081131d2c30d40879bea00c68f6803100024d0c4d84031810e0d0c04380311b6d021e2548001011224e43148c4b010e2a4a044c63d0c520004254921b07b6021e00888f081070a9c1e9404d837e0132040c343156901ee00280fb06864a3c0bf4073800a0092026c005009a03ec0be801916fe1bf4166821724ce354c65981d925621c4c07385e92002422c2ac8aab105e1552026c07300aa063c002807b01024d0c06090cf08ce01cc002807b031e02049a180c100aa50a41489319047601341d3801902fa2dfc48c80831ba2017c0af802d1a7e2cea041c18f1dda02061a8826a80f7013400c817d16fe015400284a70172127c0134073809a03a400c817d16fe0014091809d23c6245c1bc92531675013603980a5059a00640c78063009a499c958837d0f1a1ea41a2809d15322a240be8a27040e2d242aa8b810bd643a2039c005109a085c0a68957059a063c07f926700324ac41be878d04d64d0c05192a71ffa10ba02ed2fd0d0a4c12025c00501f500f61b48336800b036c041804b01123da403980050b26043c3db86b301ed001604180db02fa012c534820f01122dfc5fd83b507e221943fb84ab00e6001463a8549025a25249e7816d1902052402e8c19162e00f41b480f90ab601ec1c4403d82fa00f48c48af0809712ac0398087017e012c07687b70102154c46e80991c6a150c3938af105ba01fc053c13f01423ab204cc0bf009602042a9808701da12ac039817d00fe438c04c80a11d5a0b742108af11b3a43e41d28ef300ca4e12050c0ad0141026605f804b010201cc04380ed00fe438c46e85530f6e12ac2a18a650e4e076c75d8af125ee27ec05682dd1f7206a45f882e118210206039808701da270c29d8ff505ba1b54894404b817e12ac03980870102001404c855b00960dbc03d8389019d026605f80a70132020c06b40a7810e001412080a70236021c00282410daa020403987b7175603e419d80bf01b61ed42558083067203dc5278599108e0fdc4348807022a0a0c8d5942f08dd046e04380050482020403987b7067602fc06d87b50956020c0be832301ee1664235884707ee21a44038115218e04d467c4115827e15dc03980870e4e076c3aa8ebb13f602b40d48bf1158205dc53040f7810201cc04381bc817f01cc04380810b2602fc07b810f895601cc0438081000a012c1b7807b07661564067c861057502fe0398083010e020424e8115017e033c42384ad2562021207bc7b70d6606f206dc073010e020406d80f7021e04560798a3c821f12b45b040f782fa021c62884ab187e18cc06d80730b26033c0418081000a127419d80f70ee60e5402540f78d2a1acc629870b0cb9036e039807f010e295c620813f17ce04b40418e90819f01fc03940bf80e61acc3db8087010201fc2c98aee810705f404381bf064d01ce0438073037e1bf2039c087010200140be8073067602fc04180db05ba31442558421019d036e0438c54810701cc06d835317fe036c10780bf00e60ef404484ab0105036e039808705ba12ac05f807306761084040800514da0224067c6150dc902fe03980bf010e2d8205fd4c5167d02260be866c810718540414073800a036c87f88b10112021c0be84ab1ed201cc6fa8a75268602fc7ba83db07a60af43e981d30d4a4d6c3a28240817f094c0438005073e21441ae919324521f22039cf690112021c0398b8307722d82039c49d010e05f45bf800501b622c40448f7507b6268c0e980bf132e2dbc5968a2717061a8c0968635095e01cc5c08b6103aa05248e48b4906d2033a06dc35101ed02267b483511ed205f406d84ab167e021c0028df51c5a29d49a1829504a63dd404487c907b6074c04c40f7810e029417340db810e0f7c24e817d09560bbc5f340cf8bda2b72043c361059a001406d826b042e021c45890ff12ae4d0c6fa82cd000a021c458821721fe255c06d826b268602043728019042e001404388b121fe255c16680db04d64d0c32c878d01ee046c0678fef03ca0aec2aa85591ffa0cd4578882f254e32e41bb801d071636e206dd3a701b6046c040817d162e063c56e810f13ae07f450d410f96322bd41ad8f68810f0f9c00284ab014a0b340438019031e2a2459f826b144e049c1bf4087859a046c0028f691bea4d0c210808681b7094c127800522c244741244081800200148f6826b010212ac064d3431fdd0206002800123da1734913826b010200dc0be80c901b503c67d68ced1f61036e00080db274e07ec002808125ea085c0e983d906ee17340be862d0be6440487f88b112ae03dc17190fd003a00dc0678c1681b7000400291ed04d602040be80db137e03d40df822101e2185a07aca751f3637d2078c35316c1036e002800123da1734913826b010200dc0be80c980324bd40008a751bea0a1c22f805f08d2071c08f40818192154c46e800101e2499c01b800502fa03d423689eb2202117c23488b121fe2b142b980db13460f4c04081a1029d036e00290ff25a6036c09f8a9302d503d6000800502fa1edc66386ab0b961d2c0eb898115221872064c00101e2001406480f503ba45c4386826b0002043c87e87b711e6383206dd2d30af2036a07ac001161d03c62ad80f102fa04aa078c00101db156c2a38a3d1fe9) (q (ReplayFast.packedGroup 6 0x2de00280b68043001401040a3800a028a0a3c005062505060028172827700141904135800a068a004c0050011000e002800282630014a1c412f800a084a095c005063904a600282de824700141b1411f800a0b2a08dc0050281045e002825c822b00140e0410f800a062a07ec00501f903ee00285fe800f001400340f1800a262a077c0050ad103ae0028e9e81d3001459840dd800a36ba06bc0051c85034e0028886819b00148f040c5800a097a060c005043102e600289b8814b00144da409d800a25d2035c0051329019e002898c80c700144c84057800a25fa027c0051379013600289f6809700144b2403f800a25b201dc00513a100e60028968806f27c4002c00506a2012a002c04f013a00fc01c81fb006e001401d8a3d01821b543db870922521ac466080c4807f00dc0fd82dc8073018c01c8dd5017210ec811403b878602e201cc1fb152500de01c804f03f60134031800501f605340528f67006e303201cc0b902fa015a014d3d901a63e3c01c80e900c64fdc00880d3063a037406b802900d61bc4a2487bf25d600fc0c8855122e611441f5403981a6018c9fb802900ce43d41a180e9039638d401f8ac5007200ec7b48f931f1a03347ba8c0906121cfc0a98a48819b0f340668bb5223e145404c403f81ae018c9fb80110052019c01c803f111a12c2074c0d300c64fdc0148067007200ec7b48f930dd22ff467683091d220f347ba40dd81a6018c0148067007e30b206bc0630052019c01f802481a700a40318067007e009403193f700220d0c2ff806327ee00441b140d19b3a51cc2ac409b81362694094812f125103365da82f4816f0b7c34f899a815300c496d409f800a12c2020c09f00821ee42008065226207a401893d90cde38741a792d5125a002c477409f815200c4020834f013e123c2e7822b001a0acc07640b3a1ce173ca4f8370815300c402087b9164602a403f848f0c7618e450b8a25027e27ec46440a9808200c438189e8808300c4851848f25aa244488c863b0082035c4a24041806202a45e3834f091e0c7c85191190f722c8c96a80410e0e3e2c6b28546808301fc04f80310b26156c6c180df00822b74142885a815300c43dc8b23006244448519119122200442c989450ab6059471e8a60813f027c2358086813f00c49da825881233f547e684351b89020e2c9817480fb2adc5f38c3f0166034a03bc17d01b20e3a02ecf910e7a3e4a020c7bd00621d84963836b03d2021c96a844f135e004471a870f095218e4207826b26860172010c0310641005e027802d22be16cc009801721ce16bc4c380a91112221c03b802112a60864161402187f237d453a801b151a0e04054401b9bea37fc0758a74802f004c036804f02e5004e97a806d0026005c7fd82011ff1005e7b48013809e005c009916104ca034200bd161009e00b44c3800700da4ed413580170042006c03e804108d637fa020c3db176a124402080030af203c406640418a2e1454a498df48037027c9da804f005a01b40039161002e00840e28bb504d6261c0dd80410036020c97583c921be1e340488bb51532241c28a8a610ab60592041c04f276a00b4036800722c2005c010826b130e0dec05b8235217e0bac2888083073902de52380f50131008613580190042071404f80b7235e2d64110823506820db44c740b780324bac1e490df0f1a155454c8235120e36bc16f851513ba0d6c530402180aa00645bf80a9282650e200bd15f0b6616bc8b092f5009e00b44c3800700da4ed403f80a900fa221c00b802700fe01dc05b826b08d646646059413049a00844a9832d027503361728c7680431eec06e830e802f01fc0668889093a4e4426f82d51c46008463a8bf10ca2005a027c00500c603a402780fb06a24e9c16e88f0809f03a4002804f0f7652ac14f404f800a018c07d8351005a03a48af916104d60dec2d8823504761c9c662804e80af3fec02b8f6881d3018c00280fb066203a40318f3e81d3018c00282170592012a04ec00500c64a8a04cc2c714c230141a08be2806f05f401b85cd230e056203dc21b02e1012e0258063a1ce013400280631f0d01ce38681b10b263a22031c17f018201cc087800502fa478c0318e3526ae1904322840f00f5018e9ec806280f727ac4ad406382fe00143a3810f04ae448c5628cc702fe115400280c123c601cca10810f1b6e4b24031817d00f643f492e83db10be0e6c5bf8c0d123901ce0878db72592013400280ef01d202740528f87122e1b0c0bf811700e6448c08a90c90e8e119405e93b50a2a331c1df8579013104569da8e34821f36dc0398005021e45fc026871d0656090a087c063017205fc02680050e3a3da42ac855b0a3e0cac523810f0cb207fc3c7874708ca387428a410f842e076205cc005017103fe254808681f300c4a3f40d78062035a07bc0191ec6389c1468f1a81db006440440e7836611da06bc5930ced004606b806d006205f403592d521ea00a41a1816900ce0044366844f007630b42ac8ad3135611dc77f88fe802300c40be92d521ea00a41a192010de20d2c073801106520e3c71640e782fa00a41a186f106960e3c7b440dba41e021a06bc03127b24442067c505034a495c46540bf84c608a205cc04d1f0d028e947831c810f19c4018c087093a00c4012409987b63dea043d2530062) (ReplayFast.packedGroup 6 0xb62f487b10a9a00b446b88eb0cc900b63f687fd06060784932402b80fe2cfc0168aa10f6e00ac010800500fe2bbc2bb8847003200241cf80a517ce023c897886907e20cec4e982dc805b00b41b58021000a01ca016c04101ae2cfc00c807f0a722a840528af517f6023c02d85ed01c21f9c43984428057127406b8673022900260028105000a00ac00090c70e4e01fc004836b181a04bc7ba402b800a00840cc400980fe001401090c70e4e3b0c0c780091eea04fc6db802b021e388c48380e48057370c1868d9e801336dc08f8dbc800b1ac411580290016001436886d30df2109c15d4005800a01443b2802d019600ac04f8478800b0084015802f0012003c35986ab0f6e1dc439284df001a00b401c870300fe1c9c35886f90916032c23c8477067e120404d8401017a063c11c8004807300a401587b700421dc423c8477067e120415d402b80561d9c359807f027e3aec004807f015900ae055800901ce04b4053807f0d6604fc04c803b00aa00ac1ba83a900720d0475687031d2900e635586b10132506c967807f0ece2abc55481191de600f2015c0ab0d561ac404c941b259e0f041d6809901560f0435586b128362dfc01c8099014e02ac073803b07820eac01f8009025a1aac358941b259e1d9c162802b00962d2401e8ef302322d52025c34111f500ae05883e300fe04d404c862f0ece1fcc3fc882d0fd20a6c14e80e304da08b40cb8119007a00ac0a48c02807f1aac3588981165900f61b387ad28e500ee055807f0012026431786b10d564b3c4c0941b014e039c01c803b076e2ea46068c3f0b1a02ec01e833b05ba00fc4178c48807f18dc004403d9302506c19392cf178201f201dc135025a2e6c3a48ab7152e2ba456583a106a61ed43c3923f0cc60c140298828807302ac03f8039007e0edc01d403981561aac3588099259e01fc01e80390782018a01ec07f015600f402583ab007d012e02583c100cd00f6073807f0156002409680a70d6604fc35586b10132506c4c092cf0e9a1d8c3b381190c0e3bcc47a803f0782013c359807f06d60bb48c680f103d200f2027c18f04da013c91682530139013e41887f700ae0d5c75688fb06ce013a08cc74d0ece1aac08c8397230e0bac1b381e726e1039e03f8a0301560f0451340ab948601fc55080a50d561ac404c941b17f61ac43558099259e506c67b820700121acc4c0876717de2e4459f83af011e2f7449e87e5105a220c44b889f22a64c8c1368415270a1a3408c8bf926da05e45fb40a78012152452180ab076e029c52b8549001102ae03f86b31401029e29c86ab0d6202643ce86b300fe3af41b580a714fa1aac35880990a72170c4c0879d0d663af41b5824704a5029e1d580990a72170c35586b113021e743598ebd06d6091c05382bf0156094c57f40ab8dae17ec20940a7813214e42e186ab0d6226043ce86b31d7a0dac1238253046102663b3874d141602643db8400813301fc359874d0f6e282c40c82dd014d002605587b700121acc0738819013202ac0048a0b00fe1acc05340098d661aac358941b0011032e35586b1019502ae3598bf10e9e1acc073807f0155039e020800281573104560813f0156298206eca4101cd034609585950205032e01887a4818b00c4366403d8da200f2061c031089d02de0188b22816b4a1c01891b8815f00c48514089806226ba021c21b0285009e0ce868a804300c40138b8f2202000401080430112063c0ab934324d602bc0f183270196061a057d3430062172c0bd93e50186452419340898052009c02180310112172c7ce857d130629d2044d389004e02247c3803108d24404010800100861c3405794930a3e055c213800b044d02be5da8515001102260148df8808700840218031004e44041718489019602d40a9803100322dfc09480fd0bd2423c05b80dc808700840138031000202240ab9343015e030c3e180d10002055c018881b0b9a348402140af8042000404481572686009c2e680af018903462e680c5806218b47ce86a8816b00c41c640af806211a401080010112055c9358525004e4404546949300922e3c2e6818711fa11f491388408113009c0188b8f2202061c0008733004e00c4010900522020004546818f01a20d347b44021804200640ac402180622dfc000802102b2063c0ab8235026100860188001011204ac0108157126d00860138031220200842e68f9c811300c401391010002063c02a8157015e008601880211b9e04ea013c00103be188c3158089239601fc0188157016a006402a8b7f151203f4013811b24d601249df8963028a1eec9c480c50bd24bd42f78574804f00c404f8026815f027c057411b80aa00c400080210276128419340b5805237d4018812b0002472c0ab811b03be188c315808924d617849df87a10b8205842a183ef016a1374411949315d902d6311862b0002472c0ab926b0f4201fc0ef811b006204ac0b083ef0bc202d40a9846d1bca489c24a89ef240a2a7a0b0c487091a0d7a08dc62b006200043b281f705461a1c02a812b0c92046c5ca805e8113472c00087b702ae18ac31182710112306a021c00102ae010c98c4159805237d2021c00102ae010c9354157805209aa0a9c0291bfd008632480cb0041054694b8844829f00c41a7414d8a9a3fd204dc4970bc5001630b80050135)))) (q (q (ReplayFast.packedGroup 6 0x8400680191ed2173c00493b500061aec340868300323e440598e2d0a860a540268f74801b008419d800d0026295400c80291b7a003400c8f910516003c0698f20801f006403f8e91060e00aa006c7810052003400c80031f1e03b47c980390dd225cc7ae400d800600f400c85cf1c3a456c0ad800f003a00346de8f8f01da38b47488f8d1eba057c17e810702661fbc080886f111e10d47c180931f12130c0308f8506ee460a006c4e30dee02f2005c03d165e005a001c03d000603b42e786ff0e064f6488a822b04d6003461e89831096182c00883e08007002401480191f2237fc01d803d1bea00d4105800301be03d4018800b0902136423b80330b0e015c1b5826a807700a401e80191f2237fc7168df5051a0a547ba83db007616bc2db85e100a24ebc13e8f208083098c461403d8052285200bc019002e3e2c00c803d0c2211e400c9227005216c42d78df500761bbc8e240358c22013c30880410032388c0768e2d052a3dd465c8029176a3e3c1408e911b7a3d7410f867d020e00d422e8dfe806b38b45b58f8500da102c2fa8071006a3e0a032cdbd1bfe3bd422e807b1f09013e00b80191f161e0401784e3165e4b9c6f2404180323e4a015c15f0095005e0148019237d002600493b50056052a004c02b003238b403f80090042005a015c04100fe2ab405240098b2600ac027846b0ece0022015c0410b260194015855a80cb01fc2c9813f0082006471e8bf0801300640108f910012156c2a38b9c809f00647c38041009d005e00b8772808301940208019024200ca032c041000a4f6488a93b50b9e08ac00680750ece1d6c032874f0eca11dc03c807d00ee01cc9be407d8eca03b203cc8bb00ee12b417e80f680ef467c42586850e5a23fa03ac02100fe01049da80191f22006471680791ee901ce8c1825b0f8901b626d8e3c80830064748807f2452000409f403780fe00dc64b807318aa01b41a98bfe806f00dc252804080db01fc01b807f008201fc03687b500e63152036c059041a3e1c010807f00e63154077928b124a01b443281e1011614e49fc81390fee059c2ca81212812002c8fc407380fe0854975840701be2c6a037c22d02ad01b610787308017002c06840698016028a033c00b028d000e005800280c7002c5bf405b801604ba02bc00b022d014e00580fc80a3002c07d404f8016035a026c00b1c55012e00594908087002c60040418016325201fc00b028100062c98021181600fc03f8041240a143400384d90002010c1ca836f21aa36ea021c00b00fe1bbc0108479019a05040f6811c800300842c980410a1a481400384d91816000403f80430f7644c430286ef03d2471429b8cc70ab1010e020920500fe164c2868021000e11e426c8001244e16c437791730182116c242854a8083010c01f807f0096005c020404b8016050401940418016010c6b28593004211e4025851f0a9e027c019800b004201fc0208bc717d2048a025c0431aca008407985588087164c27e807f1bf900fe010909e8003162400080210ee50006010800b0002133c5ad87bb025e00fa020c00b0032088454489bf1bee01a201fc07f22e600ca000c7250b124b442b8837b03ce1eec898800116b500f622880228067002c7c980291d2237fc185830d1ed23dd40008f9100362dac71682a5007202fc6de8f211f1e3bd40768033043a00f43ed88c111be3e34095847b08ba3e4404b8f85024a1dea01ec5d510220ac49b982551f1100ee0058a8d0076002c04f848901b9006e014801722be16bc00d403b890204aa018c00b013d008e005812a802308e42e0400b802200a4005818f1be9002e011800b010e12a400888d10849008e111801180da008c01880f901b20042018c023029e03e405a8a47005209ac0208086802300a401180af010e12a46fa8a7504a2031c28f934321ba07cc01e8087005212a46fa934302ae008c5c580f921ba0b8c5728f93018e29d428f803100223e4471680750085008e026803b005202bc043849d002200c4326878300961114027845d1f1a38b46fa8a751f2233cc028805301121824381822f007e3e4c6f28bb30e76008c43a8c5e80a7156c2ac80230e3e3c82011c28d00de17dc88388c1118e36f47c48ef5104a20443f0801f00664dcc08685d522fa008c18b8f5d05620ddc97b82d280a3177c28f80a90ab1013e0f68086809700ec0148a75006211dc027803b006200440148f911c5a013462c8f93009613e428380439d2236f47c48f85081a19ec084804304c63bd2025c04b007601340278c591f2602bc01882f90ab60234044842505c64ca474884db01422fc406e830d1ee9013e01d804b00fe05bc041863d280224140508e90809b00a41358087241e012e0148df5007700ec3de80b6807b4f0422e8570807700f401d40418952032201dc04b005209ac062804101b602540b78087002200c422e92790dca00ec0268c4508fa3474523404d8dd21cec62d81110099012e014826b018a010406d8095002200c423b80cf1fde311437480e8808300a413580db057500fe05787bd02a100563f58302802303fc008803f008209ac9a18df5002a0792008c03f02ae00fc9a180111bea00646f780d500d50106008803f9f1e00f602a80c3015201da011c19b00464f4201dccf31fdd00e61c182f102ba22d4112928906f5) (q (ReplayFast.packedGroup 4 0x1a4008401ba512004200cc0eb00c64ac40298084802f049c1ad800e8023000c596400f9fea3ab4003c0170a0e001c007802f26a64e2426c8479002204dc018845500aa000c11b806680234e2400b8507000e002c23c84d900360074679801900524e340084017802e006c00ec02904d64d4a00dc03f001d005e86a8dc700160064014801100be012493585e1151a149447e82a1002e04fa00cc02902aa4504135801b0042006200dc5090ab500662848007000a1bfc97e884b0032009423a848d010100666e3800b000e00a440d80311fde024424182fb08ee04fc0e19016801f001c0148019001e37d200cc0291bfe3e3c22e802308f600843c185071b8e001c0148f9100063e146de8e2d1eba1c643f890cb003e220443f87350fc61f4498781930b36157400c8f89027a044c02e8f74803300a433f810b00ca0c942624017836a06bc007c021001e11e2009d4c9144500467f78c4505fe0242007c103006100361628635106601bc14e400b80062cfa004c0630007000c0108007001200647c8803d0016283a004c003000e00843c040038042002400c8f91001e00a46ff8003006612740068e911f2611ac025801b1f1a3dd40228027006e010c01680b88007000c00c8f91001200a400780191f1e00cc6de804b17fa01642f4850e801f) (ReplayFast.packedGroup 3 0xc003836b0045001e009800b000e003400d80130006289c5a483411d5a049c54492bf1c6e0f24680400d8006289c004800300a60b1400680b1002900961ad814c802f004c5c08b83002e0f3c544401d970600745a4402380c6289c2a28b808027004c0058021831e44549a98032803f48a4386401380b6004c00cc02914e9004e009833b00060064003801300161c0c01940138016055c010801f1ed21c3491480128043000c01089bf1ed10086003815700163da4009c0290006004c01080f5006637d402382b6803f000c4df801f1fe9004e009900f051d00867ba8e91060e3da200fc02915c1007600289d28023))) (q (ReplayFast.packedGroup 2 0x289a002c00300260dac97580070016289c5c1800500020bb41a0801c800f003401f800700310036003800d0006002c5138025170100360098003000e4bac0058a890f7e289c093800d00362d241a0870f062a003a006c0090006289c00382c50052007c0b240078026001c01f8365001a0104008400d8026) (q (ReplayFast.packedGroup 1 0x1495880130012000c0068365000a001c0058a2717062e045a4820d00fe1ec40a486c915121fd40938b6f0ffe1a54000400d800a001c0058003002e) (ReplayFast.packedGroup 0 0x601ac00580210006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37421 : (runProg 6 (evenMask 217) (s37421,get4 s37421 0) p37421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h48 h76 h82 h86 h88 h90 h98 h100 h102 h112 h116
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37421 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R Z7670 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R Z4910 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1654 u88 88),(R Z5585 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2732 113),(R Z6882 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3670,(R (R (R Z7767 u34 34) u98 98) u116 116),(R u65 Z233 65)⟩,⟨(R Z1075 u81 81),(R Z5073 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2004,(R (R Z5857 u48 48) u112 112),Z2004,Z2004⟩,⟨(R u113 Z2940 113),Z7070,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3882,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1294,Z5261,Z1294,Z1294⟩,⟨Z2169,(R Z6400 u88 88),Z2169,Z2169⟩,⟨Z3110,(R (R Z7343 u34 34) u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z646 79),Z4781,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1471,Z1471⟩,⟨(R (R Z2369 u38 38) u48 48),Z6684,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3238 63),(R Z7521 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3514,(R (R Z7693 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R u82 Z906 82),(R (R Z4939 u76 76) u86 86),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1812 u100 100),Z5651,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2782 102),Z6937,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z284,Z3742,Z284,Z284⟩,⟨Z1167,(R (R (R Z5111 u48 48) u90 90) u112 112),Z1167,Z1167⟩,⟨(R u36 Z2037 36),Z5988,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2981,Z7096,Z2981,Z2981⟩⟩,⟨⟨Z459,(R (R Z4355 u48 48) u112 112),Z459,Z459⟩,⟨Z1366,(R (R Z5313 u86 86) u90 90),Z1366,Z1366⟩,⟨Z2218,(R Z6483 u116 116),Z2218,Z2218⟩,⟨(R u127 Z3151 127),(R (R (R Z7401 u34 34) u88 88) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z692,Z4801,Z692,Z692⟩,⟨Z1501,(R (R Z5450 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6737,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7555 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3560,(R Z7727 u116 116),(R u65 Z126 65)⟩,⟨Z961,(R (R Z4974 u76 76) u90 90),Z961,Z961⟩,⟨(R u36 Z1843 36),(R (R Z5734 u48 48) u112 112),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u127 Z2846 127),Z6971,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3810,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1190,(R (R Z5174 u48 48) u112 112),Z1190,Z1190⟩,⟨Z2107,(R Z6091 u116 116),Z2107,Z2107⟩,⟨(R Z3016 u90 90),Z7124,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4716 u48 48) u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1397,(R (R Z5337 u86 86) u90 90),Z1397,Z1397⟩,⟨(R u36 Z2250 36),(R (R Z6538 u34 34) u98 98),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3197,Z7443,Z3197,Z3197⟩⟩,⟨⟨Z715,Z4836,Z715,Z715⟩,⟨Z1517,(R (R Z5503 u48 48) u112 112),Z1517,Z1517⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6804 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3299 127),(R (R Z7578 u34 34) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z173,Z3614,(R (R (R Z7751 u34 34) u98 98) u116 116),Z173⟩,⟨(R Z996 u18 18),(R (R (R Z5038 u48 48) u76 76) u112 112),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u102 Z1954 102),(R (R Z5824 u48 48) u112 112),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2882,(R (R Z6997 u34 34) u98 98),Z2882,Z2882⟩⟩,⟨⟨Z376,Z3858,Z376,Z376⟩,⟨Z1236,(R Z5206 u86 86),Z1236,Z1236⟩,⟨Z2135,Z6260,Z2135,Z2135⟩,⟨Z3068,(R Z7164 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z580,Z4753,Z580,Z580⟩,⟨Z1413,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1413,Z1413⟩,⟨Z2303,(R (R Z6563 u34 34) u98 98),Z2303,Z2303⟩,⟨Z3219,(R Z7496 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z735 15),Z4888,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5531 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6837,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,(R Z7631 u116 116),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,Z7680,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R (R Z4921 u76 76) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5605,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z6890,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3688,(R Z7795 u116 116),Z244⟩,⟨Z1084,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1084,Z1084⟩,⟨Z2010,Z5861,Z2010,Z2010⟩,⟨(R u113 Z2952 113),(R Z7079 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3985 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1301,Z5267,Z1301,Z1301⟩,⟨Z2178,Z6422,Z2178,Z2178⟩,⟨(R Z3119 u116 116),(R (R Z7355 u34 34) u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4785 u86 86) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1481,(R Z5417 u86 86),Z1481,Z1481⟩,⟨Z2380,Z6712,Z2380,Z2380⟩,⟨(R u63 Z3247 63),(R (R (R Z7525 u34 34) u88 88) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3524,Z7701,(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z4949 u76 76) u86 86),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1817,Z5661,Z1817,Z1817⟩,⟨(R u102 Z2793 102),(R Z6947 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3756,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1176 u88 88),(R (R Z5123 u48 48) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2059 102),Z5996,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2990,(R Z7104 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z472,(R (R (R Z4408 u48 48) u90 90) u112 112),Z472,Z472⟩,⟨Z1375,(R Z5319 u86 86),Z1375,Z1375⟩,⟨Z2225,(R (R Z6495 u34 34) u98 98),Z2225,Z2225⟩,⟨(R u127 Z3162 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z697,(R (R Z4809 u48 48) u112 112),Z697,Z697⟩,⟨Z1505,(R (R Z5460 u48 48) u112 112),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6745 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R Z7559 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z7732,(R u65 Z130 65)⟩,⟨(R Z966 u81 81),(R (R Z4978 u76 76) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1893 u38 38),(R (R Z5739 u48 48) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2852 127),Z6978,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3817,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1194,(R (R Z5183 u48 48) u112 112),Z1194,Z1194⟩,⟨Z2112,Z6123,Z2112,Z2112⟩,⟨(R u63 Z3025 63),(R (R Z7128 u34 34) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4734 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1401,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1401,Z1401⟩,⟨(R u36 Z2257 36),(R (R Z6544 u34 34) u98 98),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3203,(R (R Z7449 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z719,Z4846,Z719,Z719⟩,⟨Z1529,Z5507,Z1529,Z1529⟩,⟨(R u49 Z2546 49),Z6816,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,Z7586,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3618,(R (R Z7755 u34 34) u98 98),(R (R Z191 u76 76) u100 100)⟩,⟨(R u82 Z1010 82),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u102 Z1964 102),(R (R Z5834 u48 48) u112 112),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2888,Z7007,Z2888,Z2888⟩⟩,⟨⟨Z380,Z3863,Z380,Z380⟩,⟨Z1260,(R (R Z5218 u48 48) u112 112),Z1260,Z1260⟩,⟨Z2140,(R (R Z6312 u34 34) u98 98),Z2140,Z2140⟩,⟨Z3086,Z7168,Z3086,Z3086⟩⟩,⟨⟨Z587,Z4760,Z587,Z587⟩,⟨Z1429,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1429,Z1429⟩,⟨Z2327,(R (R Z6568 u34 34) u98 98),Z2327,Z2327⟩,⟨Z3223,(R (R (R Z7502 u34 34) u88 88) u98 98),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z743 79),Z4895,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5539 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2664 36),(R (R Z6842 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3395,Z7639,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z7685 u116 116),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),(R Z4930 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5634 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,(R Z6898 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R Z269 u38 38),Z3701,(R Z7841 u116 116),(R Z269 u38 38)⟩,⟨Z1091,(R Z5088 u90 90),Z1091,Z1091⟩,⟨Z2022,Z5867,Z2022,Z2022⟩,⟨(R u113 Z2958 113),(R (R (R Z7085 u34 34) u88 88) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4176 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1310 u18 18),Z5296,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2185,Z6448,Z2185,Z2185⟩,⟨(R Z3123 u116 116),(R (R (R Z7359 u34 34) u98 98) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z669,(R Z4791 u86 86),Z669,Z669⟩,⟨Z1491,(R (R (R Z5427 u48 48) u90 90) u112 112),Z1491,Z1491⟩,⟨Z2384,Z6719,Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R (R (R Z7529 u34 34) u88 88) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z88,Z3539,(R Z7715 u116 116),Z88⟩,⟨Z940,(R Z4953 u76 76),Z940,Z940⟩,⟨(R u36 Z1826 36),Z5691,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u63 Z2808 63),(R Z6954 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3769,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,Z5135,Z1181,Z1181⟩,⟨(R (R Z2081 u100 100) u112 112),Z6054,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3002,Z7113,Z3002,Z3002⟩⟩,⟨⟨Z481,(R (R Z4657 u48 48) u112 112),Z481,Z481⟩,⟨Z1388,(R Z5325 u86 86),Z1388,Z1388⟩,⟨Z2237,Z6516,Z2237,Z2237⟩,⟨(R u127 Z3166 127),(R (R Z7413 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z705,(R Z4815 u90 90),Z705,Z705⟩,⟨Z1509,(R (R Z5484 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u113 Z2526 113),(R (R Z6769 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z7563 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3578,(R (R Z7737 u34 34) u98 98),(R u36 Z148 36)⟩,⟨Z975,(R Z4989 u76 76),Z975,Z975⟩,⟨(R u102 Z1899 102),(R (R Z5747 u48 48) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2871,(R (R Z6982 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨Z356,Z3828,Z356,Z356⟩,⟨Z1198,Z5191,Z1198,Z1198⟩,⟨Z2119,(R (R Z6132 u34 34) u98 98),Z2119,Z2119⟩,⟨(R u127 Z3049 127),(R (R Z7133 u34 34) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4738 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1405,(R Z5352 u86 86),Z1405,Z1405⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R Z6551 u34 34) u98 98),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3211,Z7481,Z3211,Z3211⟩⟩,⟨⟨Z723,(R (R Z4855 u48 48) u112 112),Z723,Z723⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5517 u48 48) u90 90) u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2594,(R Z6826 u116 116),Z2594,Z2594⟩,⟨Z3324,(R (R Z7590 u34 34) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3644,(R (R Z7759 u34 34) u98 98),(R u1 Z201 1)⟩,⟨Z1046,(R Z5056 u76 76),Z1046,Z1046⟩,⟨(R u102 (R Z1971 u98 98) 102),Z5840,(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨(R (R Z2908 u88 88) u116 116),Z7030,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z392,Z3869,Z392,Z392⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5228 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2148,(R (R (R Z6361 u34 34) u88 88) u98 98),Z2148,Z2148⟩,⟨Z3094,Z7172,Z3094,Z3094⟩⟩,⟨⟨Z591,Z4767,Z591,Z591⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5400 u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2344,(R Z6619 u116 116),Z2344,Z2344⟩,⟨Z3227,(R Z7510 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4900 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1627,(R (R (R Z5568 u48 48) u90 90) u112 112),Z1627,Z1627⟩,⟨Z2669,(R (R Z6846 u34 34) u98 98),Z2669,Z2669⟩,⟨Z3418,(R (R Z7645 u34 34) u98 98),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R (R Z7689 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4935 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1791,(R (R Z5647 u48 48) u112 112),Z1791,Z1791⟩,⟨(R Z2774 u38 38),(R Z6932 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z3719,Z7851,(R Z273 u38 38)⟩,⟨Z1130,Z5099,Z1130,Z1130⟩,⟨Z2028,Z5872,Z2028,Z2028⟩,⟨Z2972,(R (R Z7092 u88 88) u116 116),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z449 65),(R Z4309 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R (R Z5308 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2189,Z6459,Z2189,Z2189⟩,⟨(R u63 Z3137 63),(R Z7396 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z688,(R Z4797 u86 86),Z688,Z688⟩,⟨Z1496,(R (R Z5439 u48 48) u112 112),Z1496,Z1496⟩,⟨(R u102 Z2394 102),Z6727,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3255 127),(R Z7545 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,Z7723,(R u65 Z115 65)⟩,⟨Z950,(R Z4964 u76 76),Z950,Z950⟩,⟨(R u36 Z1836 36),(R (R Z5702 u48 48) u112 112),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u127 Z2834 127),(R Z6958 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3793,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1186,Z5145,Z1186,Z1186⟩,⟨Z2090,(R (R Z6064 u34 34) u98 98),Z2090,Z2090⟩,⟨Z3012,Z7117,Z3012,Z3012⟩⟩,⟨⟨Z503,(R (R Z4680 u48 48) u112 112),Z503,Z503⟩,⟨Z1393,(R (R Z5329 u86 86) u90 90),Z1393,Z1393⟩,⟨Z2242,Z6532,Z2242,Z2242⟩,⟨Z3185,Z7432,Z3185,Z3185⟩⟩,⟨⟨Z710,(R Z4825 u90 90),Z710,Z710⟩,⟨Z1513,(R (R Z5495 u48 48) u112 112),Z1513,Z1513⟩,⟨(R u113 Z2531 113),(R (R Z6783 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7567,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3593,(R (R Z7744 u34 34) u98 98),(R u36 Z159 36)⟩,⟨Z980,(R Z5009 u76 76),Z980,Z980⟩,⟨(R u102 Z1906 102),Z5751,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2877,(R (R Z6992 u34 34) u98 98),Z2877,Z2877⟩⟩,⟨⟨Z369,Z3842,Z369,Z369⟩,⟨Z1202,(R Z5200 u86 86),Z1202,Z1202⟩,⟨Z2130,Z6168,Z2130,Z2130⟩,⟨(R u127 Z3057 127),Z7153,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4748 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1409,(R Z5361 u86 86),Z1409,Z1409⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z6558 u34 34) u98 98) u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3215,(R Z7489 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4879 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5521 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2632 113),Z6831,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3355,(R (R Z7596 u34 34) u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3661,(R (R (R Z7763 u34 34) u98 98) u116 116),(R u65 Z225 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5062,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u102 (R Z1976 u98 98) 102),(R (R Z5849 u48 48) u112 112),(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨Z2912,(R Z7054 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z401,Z3878,Z401,Z401⟩,⟨(R Z1287 u81 81),(R Z5234 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2163,(R Z6372 u88 88),Z2163,Z2163⟩,⟨Z3100,(R Z7313 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z622 15),Z4773,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1452,(R Z5407 u86 86),Z1452,Z1452⟩,⟨Z2354,Z6648,Z2354,Z2354⟩,⟨(R u63 Z3233 63),(R Z7517 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4904 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1644,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1644,Z1644⟩,⟨(R u49 Z2717 49),Z6867,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3436,(R (R (R Z7649 u34 34) u98 98) u116 116),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,Z7671,(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1655,(R (R Z5594 u48 48) u112 112),Z1655,Z1655⟩,⟨(R u113 Z2733 113),Z6883,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R (R Z7768 u34 34) u98 98),(R u65 Z237 65)⟩,⟨Z1078,(R (R Z5074 u86 86) u90 90),Z1078,Z1078⟩,⟨Z2006,(R (R Z5858 u48 48) u112 112),Z2006,Z2006⟩,⟨(R u113 Z2943 113),Z7071,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1295,(R (R Z5264 u48 48) u112 112),Z1295,Z1295⟩,⟨Z2172,(R (R Z6410 u34 34) u98 98),Z2172,Z2172⟩,⟨Z3113,Z7349,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z647 79),Z4782,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1478,Z1478⟩,⟨(R (R Z2370 u38 38) u48 48),Z6696,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3239 63),(R (R (R Z7522 u34 34) u88 88) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3515,(R (R (R Z7694 u34 34) u98 98) u116 116),(R u1 Z40 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R Z4941 u76 76) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1813 u100 100),Z5656,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2787 102),(R Z6943 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3743,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1168,(R Z5112 u90 90),Z1168,Z1168⟩,⟨Z2040,(R (R Z5990 u34 34) u98 98),Z2040,Z2040⟩,⟨Z2984,(R (R Z7097 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z462,(R (R Z4356 u48 48) u112 112),Z462,Z462⟩,⟨Z1369,(R Z5314 u86 86),Z1369,Z1369⟩,⟨Z2219,Z6486,Z2219,Z2219⟩,⟨(R u127 Z3152 127),(R Z7403 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,Z4802,Z694,Z694⟩,⟨Z1502,Z5451,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6738 u34 34) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7556 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3561,Z7728,(R u65 Z127 65)⟩,⟨Z962,(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),Z962,Z962⟩,⟨(R u36 (R Z1844 u34 34) 36),Z5735,(R u36 (R Z1844 u34 34) 36),(R u36 (R Z1844 u34 34) 36)⟩,⟨(R u127 Z2847 127),(R (R Z6972 u34 34) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3813,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1191,Z5175,Z1191,Z1191⟩,⟨Z2108,Z6096,Z2108,Z2108⟩,⟨(R Z3017 u90 90),(R Z7125 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4720 u48 48) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1398,(R (R Z5339 u86 86) u90 90),Z1398,Z1398⟩,⟨(R u36 Z2251 36),(R (R Z6539 u34 34) u98 98),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3199,(R (R Z7444 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z716,Z4837,Z716,Z716⟩,⟨Z1518,(R (R Z5504 u48 48) u112 112),Z1518,Z1518⟩,⟨Z2541,(R Z6805 u88 88),Z2541,Z2541⟩,⟨(R Z3316 u112 112),Z7581,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z179,Z3615,(R (R Z7752 u34 34) u98 98),Z179⟩,⟨(R u82 Z998 82),(R Z5040 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1958 102),(R (R Z5828 u48 48) u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2883,(R (R (R Z6998 u34 34) u98 98) u116 116),Z2883,Z2883⟩⟩,⟨⟨Z377,Z3859,Z377,Z377⟩,⟨Z1238,(R Z5207 u86 86),Z1238,Z1238⟩,⟨Z2136,Z6292,Z2136,Z2136⟩,⟨Z3071,Z7165,Z3071,Z3071⟩⟩,⟨⟨Z581,(R Z4754 u90 90),Z581,Z581⟩,⟨Z1414,(R Z5370 u86 86),Z1414,Z1414⟩,⟨Z2312,(R (R Z6564 u34 34) u98 98),Z2312,Z2312⟩,⟨Z3220,(R Z7499 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4890 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5535 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2645 u116 116),Z6838,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3380,(R (R Z7633 u34 34) u98 98),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z7681,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R (R Z4923 u76 76) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5606,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z6891 u34 34) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3690,(R Z7824 u116 116),Z247⟩,⟨Z1085,(R Z5085 u86 86),Z1085,Z1085⟩,⟨Z2013,(R (R Z5863 u48 48) u112 112),Z2013,Z2013⟩,⟨(R u113 Z2953 113),Z7081,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3987 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1304,(R (R Z5288 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2181,Z6428,Z2181,Z2181⟩,⟨Z3120,(R (R Z7356 u34 34) u98 98),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z658 79),(R Z4786 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,(R Z5418 u90 90),Z1482,Z1482⟩,⟨Z2381,Z6713,Z2381,Z2381⟩,⟨(R u127 Z3248 127),(R (R (R Z7526 u34 34) u88 88) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R Z7702 u116 116),(R u65 Z66 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z4950 u76 76) u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u36 Z1823 36),Z5662,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u102 Z2796 102),(R Z6948 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R Z1177 u88 88),Z5125,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2060 102),Z6000,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2992,Z7107,Z2992,Z2992⟩⟩,⟨⟨Z473,(R (R Z4456 u48 48) u112 112),Z473,Z473⟩,⟨Z1376,(R Z5320 u86 86),Z1376,Z1376⟩,⟨Z2229,(R (R Z6496 u34 34) u98 98),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R Z7409 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,Z4810,Z702,Z702⟩,⟨Z1506,Z5461,Z1506,Z1506⟩,⟨(R u49 Z2518 49),Z6746,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z7560 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z139,Z3572,(R (R Z7734 u34 34) u98 98),Z139⟩,⟨(R Z967 u81 81),(R Z4980 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1894 u38 38),Z5740,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,(R Z6979 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3823,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1195,(R (R Z5187 u48 48) u112 112),Z1195,Z1195⟩,⟨Z2113,Z6128,Z2113,Z2113⟩,⟨(R u63 Z3036 63),(R (R Z7130 u34 34) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4735 u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1402,(R Z5349 u86 86),Z1402,Z1402⟩,⟨Z2258,(R (R Z6546 u34 34) u98 98),Z2258,Z2258⟩,⟨Z3208,(R (R (R Z7450 u34 34) u98 98) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z720,Z4851,Z720,Z720⟩,⟨Z1530,Z5508,Z1530,Z1530⟩,⟨(R u113 Z2572 113),Z6818,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3320,Z7587,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3619,(R (R (R Z7756 u34 34) u98 98) u116 116),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R (R Z5052 u48 48) u76 76) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u102 Z1965 102),Z5835,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2899,Z7018,Z2899,Z2899⟩⟩,⟨⟨Z383,Z3864,Z383,Z383⟩,⟨Z1273,Z5219,Z1273,Z1273⟩,⟨Z2142,(R Z6339 u116 116),Z2142,Z2142⟩,⟨Z3087,Z7169,Z3087,Z3087⟩⟩,⟨⟨Z588,Z4761,Z588,Z588⟩,⟨Z1438,(R Z5395 u86 86),Z1438,Z1438⟩,⟨Z2338,Z6584,Z2338,Z2338⟩,⟨Z3224,(R Z7505 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z744 79),Z4896,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5540 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,(R (R Z6843 u34 34) u98 98),Z2665,Z2665⟩,⟨Z3397,Z7641,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z7686 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R Z4932 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2757,Z6899,Z2757,Z2757⟩⟩,⟨⟨(R Z270 u38 38),Z3703,(R Z7846 u116 116),(R Z270 u38 38)⟩,⟨Z1092,Z5091,Z1092,Z1092⟩,⟨Z2024,(R (R Z5869 u48 48) u112 112),Z2024,Z2024⟩,⟨Z2961,(R Z7088 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4297 u48 48) u86 86) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1311,(R (R Z5299 u48 48) u112 112),Z1311,Z1311⟩,⟨(R Z2186 u98 98),Z6452,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u63 Z3126 63),(R (R Z7360 u34 34) u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z671,(R Z4792 u86 86),Z671,Z671⟩,⟨Z1492,(R Z5428 u90 90),Z1492,Z1492⟩,⟨(R u102 Z2391 102),Z6720,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3252 127),(R (R (R Z7530 u34 34) u88 88) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,Z7716,(R u1 Z91 1)⟩,⟨Z941,(R Z4955 u76 76),Z941,Z941⟩,⟨(R u36 Z1827 36),Z5692,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u63 Z2814 63),(R Z6955 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3771,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1183,Z5136,Z1183,Z1183⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨Z3003,Z7114,Z3003,Z3003⟩⟩,⟨⟨Z483,(R (R Z4659 u48 48) u112 112),Z483,Z483⟩,⟨Z1389,(R Z5326 u86 86),Z1389,Z1389⟩,⟨Z2238,Z6520,Z2238,Z2238⟩,⟨Z3175,Z7422,Z3175,Z3175⟩⟩,⟨⟨Z707,(R Z4819 u90 90),Z707,Z707⟩,⟨Z1510,(R (R Z5490 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z6777,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R (R Z7564 u88 88) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z152,Z3579,(R (R (R Z7738 u34 34) u98 98) u116 116),Z152⟩,⟨Z976,(R (R (R Z4998 u48 48) u76 76) u112 112),Z976,Z976⟩,⟨(R u102 Z1900 102),(R (R Z5748 u48 48) u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2872,Z6985,Z2872,Z2872⟩⟩,⟨⟨Z359,Z3829,Z359,Z359⟩,⟨Z1199,(R Z5193 u86 86),Z1199,Z1199⟩,⟨Z2121,Z6140,Z2121,Z2121⟩,⟨(R u127 Z3050 127),(R (R (R Z7134 u34 34) u98 98) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4740 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1406,(R Z5356 u86 86),Z1406,Z1406⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z6552 u34 34) u98 98),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3212,Z7482,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z726 15),Z4856,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5518 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2597 49),Z6827,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R (R Z7593 u34 34) u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3654,(R (R (R Z7760 u34 34) u98 98) u116 116),(R u1 Z212 1)⟩,⟨Z1048,(R Z5057 u86 86),Z1048,Z1048⟩,⟨(R u102 (R Z1972 u98 98) 102),(R (R Z5843 u48 48) u112 112),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R Z2909 u88 88),(R Z7031 u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z394,Z3873,Z394,Z394⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5230 u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2149,(R (R (R Z6362 u34 34) u88 88) u98 98),Z2149,Z2149⟩,⟨Z3095,(R Z7308 u88 88),Z3095,Z3095⟩⟩,⟨⟨Z618,(R Z4768 u86 86),Z618,Z618⟩,⟨(R Z1445 u76 76),(R Z5401 u86 86),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2345,Z6624,Z2345,Z2345⟩,⟨Z3228,(R Z7511 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z748 79),Z4901,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1629,(R Z5569 u90 90),Z1629,Z1629⟩,⟨Z2700,(R (R Z6847 u34 34) u98 98),Z2700,Z2700⟩,⟨Z3432,(R (R Z7646 u34 34) u98 98),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3506,(R (R Z7690 u34 34) u98 98),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4936 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R (R Z5648 u48 48) u112 112),Z1808,Z1808⟩,⟨(R Z2776 u38 38),Z6934,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z275,Z3722,(R Z7852 u116 116),Z275⟩,⟨Z1153,(R Z5102 u90 90),Z1153,Z1153⟩,⟨Z2029,Z5883,Z2029,Z2029⟩,⟨Z2976,(R Z7093 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),(R Z4311 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1350,(R (R Z5309 u48 48) u112 112),Z1350,Z1350⟩,⟨Z2212,Z6464,Z2212,Z2212⟩,⟨(R u63 Z3139 63),(R Z7398 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z689,(R Z4798 u86 86),Z689,Z689⟩,⟨Z1497,Z5440,Z1497,Z1497⟩,⟨(R Z2397 u112 112),(R Z6728 u116 116),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3256 127),(R Z7548 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3547,(R Z7724 u116 116),(R u65 Z116 65)⟩,⟨Z951,(R (R Z4966 u76 76) u90 90),Z951,Z951⟩,⟨(R u36 Z1837 36),(R (R Z5703 u48 48) u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2837 127),Z6959,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3794,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1187,Z5146,Z1187,Z1187⟩,⟨Z2095,Z6072,Z2095,Z2095⟩,⟨(R Z3013 u90 90),(R (R Z7118 u34 34) u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4681,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,(R (R Z5332 u86 86) u90 90),Z1394,Z1394⟩,⟨(R u36 Z2244 36),(R (R Z6534 u34 34) u98 98),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3194,Z7433,Z3194,Z3194⟩⟩,⟨⟨Z711,Z4827,Z711,Z711⟩,⟨Z1514,Z5496,Z1514,Z1514⟩,⟨(R u113 Z2532 113),(R Z6794 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),Z7571,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3594,(R (R (R Z7745 u34 34) u98 98) u116 116),(R u36 Z160 36)⟩,⟨Z988,(R Z5010 u76 76),Z988,Z988⟩,⟨Z1923,Z5752,Z1923,Z1923⟩,⟨Z2878,(R (R Z6994 u34 34) u98 98),Z2878,Z2878⟩⟩,⟨⟨Z370,Z3847,Z370,Z370⟩,⟨Z1203,(R Z5201 u86 86),Z1203,Z1203⟩,⟨Z2131,(R (R Z6254 u34 34) u98 98),Z2131,Z2131⟩,⟨(R u127 Z3061 127),Z7154,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z567,(R Z4749 u76 76),Z567,Z567⟩,⟨Z1410,(R Z5362 u86 86),Z1410,Z1410⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z6559 u34 34) u98 98) u116 116),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3216,(R Z7490 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4885 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5525 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2633 113),Z6834,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,Z7617,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3663,(R (R Z7764 u34 34) u98 98),(R u65 Z226 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5066,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1977,Z5850,Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R (R Z7058 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3879,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1289,Z5236,Z1289,Z1289⟩,⟨Z2165,(R Z6380 u88 88),Z2165,Z2165⟩,⟨Z3101,(R Z7319 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z634 15),Z4776,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1468,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1468,Z1468⟩,⟨Z2355,(R Z6663 u116 116),Z2355,Z2355⟩,⟨(R u63 Z3234 63),(R Z7518 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4905 u76 76) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1645,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1645,Z1645⟩,⟨(R u49 Z2719 49),(R Z6875 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3437,(R (R Z7650 u34 34) u98 98),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3454,Z7672,(R u1 Z7 1)⟩,⟨Z758,(R Z4918 u76 76),Z758,Z758⟩,⟨(R Z1656 u88 88),Z5601,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2738 113),(R Z6887 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3683,Z7777,(R u65 Z238 65)⟩,⟨Z1079,(R Z5077 u86 86),Z1079,Z1079⟩,⟨Z2007,(R (R Z5859 u48 48) u112 112),Z2007,Z2007⟩,⟨(R u113 Z2946 113),(R (R Z7072 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1298,Z5265,Z1298,Z1298⟩,⟨Z2174,(R (R Z6411 u34 34) u98 98),Z2174,Z2174⟩,⟨Z3116,Z7352,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z648 79),Z4783,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1479,(R Z5415 u86 86),Z1479,Z1479⟩,⟨(R (R Z2372 u38 38) u48 48),Z6700,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3241 63),(R (R (R Z7523 u34 34) u88 88) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,(R (R Z7695 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R Z4945 u76 76) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1814 u100 100),(R (R Z5659 u48 48) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2790,Z6944,Z2790,Z2790⟩⟩,⟨⟨(R u102 Z288 102),Z3745,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1171,(R Z5114 u90 90),Z1171,Z1171⟩,⟨(R u36 Z2049 36),(R (R Z5991 u34 34) u98 98),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2986,Z7102,Z2986,Z2986⟩⟩,⟨⟨Z465,(R (R (R Z4405 u48 48) u90 90) u112 112),Z465,Z465⟩,⟨Z1370,(R Z5315 u86 86),Z1370,Z1370⟩,⟨Z2223,Z6488,Z2223,Z2223⟩,⟨(R u127 Z3153 127),(R Z7406 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,Z4806,Z695,Z695⟩,⟨Z1503,Z5457,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6743,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7557 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,Z7729,(R u65 Z128 65)⟩,⟨(R Z964 u81 81),(R (R Z4976 u76 76) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6975,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3814,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1192,Z5177,Z1192,Z1192⟩,⟨Z2109,Z6100,Z2109,Z2109⟩,⟨Z3018,Z7126,Z3018,Z3018⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4721,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1399,(R Z5341 u86 86),Z1399,Z1399⟩,⟨Z2252,(R (R Z6540 u34 34) u98 98),Z2252,Z2252⟩,⟨Z3200,(R (R Z7446 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z717,Z4838,Z717,Z717⟩,⟨Z1519,(R (R Z5505 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u49 Z2542 49),(R (R Z6808 u34 34) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z7583,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3616,(R (R Z7753 u34 34) u98 98),(R Z188 u76 76)⟩,⟨(R u82 Z999 82),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1959 102),(R (R Z5832 u48 48) u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2884,(R (R Z6999 u34 34) u98 98),Z2884,Z2884⟩⟩,⟨⟨Z378,Z3860,Z378,Z378⟩,⟨Z1248,Z5211,Z1248,Z1248⟩,⟨Z2137,(R (R Z6310 u34 34) u98 98),Z2137,Z2137⟩,⟨Z3073,Z7166,Z3073,Z3073⟩⟩,⟨⟨Z585,Z4756,Z585,Z585⟩,⟨Z1425,(R Z5371 u86 86),Z1425,Z1425⟩,⟨Z2318,(R (R Z6566 u34 34) u98 98),Z2318,Z2318⟩,⟨Z3221,(R Z7500 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z741 15),Z4891,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5536 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2652,(R (R Z6839 u34 34) u98 98),Z2652,Z2652⟩,⟨Z3392,Z7636,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,Z7683,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4924 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5607,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6894,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z259,Z3694,Z7825,Z259⟩,⟨Z1086,(R Z5086 u86 86),Z1086,Z1086⟩,⟨Z2015,(R (R Z5864 u48 48) u112 112),Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R Z7083 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4036 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R (R Z5294 u48 48) u112 112),Z1307,Z1307⟩,⟨(R Z2183 u98 98),(R Z6439 u116 116),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3121 u116 116),(R (R Z7357 u34 34) u98 98),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4787 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1483,(R Z5420 u90 90),Z1483,Z1483⟩,⟨(R u102 Z2382 102),Z6715,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3536,Z7708,(R u82 (R u65 Z67 65) 82)⟩,⟨Z917,(R (R Z4951 u76 76) u86 86),Z917,Z917⟩,⟨(R u36 Z1824 36),(R (R Z5683 u48 48) u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2801 u86 86),(R (R (R Z6949 u34 34) u88 88) u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z302 15),Z3765,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1179 u88 88),Z5127,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2066,Z6008,Z2066,Z2066⟩,⟨Z2994,(R (R Z7108 u34 34) u98 98),Z2994,Z2994⟩⟩,⟨⟨Z475,(R (R Z4500 u48 48) u112 112),Z475,Z475⟩,⟨Z1381,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1381,Z1381⟩,⟨Z2230,Z6504,Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R Z7410 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z703,Z4811,Z703,Z703⟩,⟨Z1507,Z5462,Z1507,Z1507⟩,⟨(R u49 Z2524 49),Z6767,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R (R Z7561 u88 88) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z141,Z3574,(R (R Z7735 u34 34) u98 98),Z141⟩,⟨(R Z969 u81 81),(R (R (R Z4987 u48 48) u76 76) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1896 u38 38),(R (R Z5743 u48 48) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,Z6980,Z2859,Z2859⟩⟩,⟨⟨Z349,Z3826,Z349,Z349⟩,⟨Z1196,(R (R Z5188 u48 48) u112 112),Z1196,Z1196⟩,⟨Z2115,(R (R Z6130 u34 34) u98 98),Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R (R Z7131 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4736 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,(R Z5350 u86 86),Z1403,Z1403⟩,⟨(R u36 Z2262 36),(R (R Z6547 u34 34) u98 98),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3209,(R (R Z7451 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨Z721,Z4852,Z721,Z721⟩,⟨Z1536,(R Z5510 u90 90),Z1536,Z1536⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6819 u34 34) u98 98),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3321,(R (R Z7588 u34 34) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3620,(R (R Z7757 u34 34) u98 98),(R (R Z193 u76 76) u100 100)⟩,⟨Z1023,(R (R (R Z5053 u48 48) u76 76) u112 112),Z1023,Z1023⟩,⟨(R u102 Z1966 102),Z5836,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2906 u116 116),(R Z7028 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z386,Z3866,Z386,Z386⟩,⟨Z1274,(R Z5222 u90 90),Z1274,Z1274⟩,⟨Z2143,(R Z6356 u88 88),Z2143,Z2143⟩,⟨Z3091,(R Z7170 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z589,(R (R Z4764 u48 48) u112 112),Z589,Z589⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5396 u86 86),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2342,Z6600,Z2342,Z2342⟩,⟨Z3225,(R Z7507 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4898 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1606,(R Z5541 u90 90),Z1606,Z1606⟩,⟨(R u36 Z2666 36),(R (R Z6844 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3399,Z7642,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,Z7687,(R u65 Z25 65)⟩,⟨(R u79 Z787 79),(R (R (R Z4933 u48 48) u76 76) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,(R (R Z5639 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2768,Z6900,Z2768,Z2768⟩⟩,⟨⟨(R Z271 u38 38),Z3704,(R Z7847 u116 116),(R Z271 u38 38)⟩,⟨Z1096,Z5095,Z1096,Z1096⟩,⟨Z2025,(R (R Z5870 u48 48) u112 112),Z2025,Z2025⟩,⟨Z2965,(R Z7090 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4299 u48 48) u86 86) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1314 u18 18),(R (R Z5303 u48 48) u112 112),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2187 u98 98),(R (R Z6455 u34 34) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3127 63),(R (R Z7361 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z678,(R (R (R Z4795 u48 48) u86 86) u112 112),Z678,Z678⟩,⟨Z1494,(R Z5430 u90 90),Z1494,Z1494⟩,⟨(R u102 Z2392 102),(R (R Z6721 u34 34) u98 98),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3253 127),(R Z7532 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3543,Z7717,(R u1 Z92 1)⟩,⟨Z948,(R (R (R Z4962 u48 48) u76 76) u112 112),Z948,Z948⟩,⟨(R u36 Z1828 36),(R (R Z5698 u48 48) u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2815 63),(R (R Z6956 u88 88) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3773,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1184,Z5141,Z1184,Z1184⟩,⟨Z2084,(R (R Z6062 u34 34) u98 98),Z2084,Z2084⟩,⟨Z3005,(R Z7115 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z484,(R (R Z4660 u48 48) u112 112),Z484,Z484⟩,⟨Z1390,(R (R Z5327 u86 86) u90 90),Z1390,Z1390⟩,⟨Z2240,(R Z6523 u116 116),Z2240,Z2240⟩,⟨Z3177,(R (R Z7424 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨Z708,(R (R (R Z4822 u48 48) u90 90) u112 112),Z708,Z708⟩,⟨Z1511,Z5491,Z1511,Z1511⟩,⟨(R u113 Z2528 113),Z6778,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),(R (R Z7565 u88 88) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3589,(R (R Z7739 u34 34) u98 98),(R u36 Z156 36)⟩,⟨Z977,(R Z5005 u76 76),Z977,Z977⟩,⟨(R u102 Z1901 102),(R (R Z5749 u48 48) u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2874,(R Z6989 u116 116),Z2874,Z2874⟩⟩,⟨⟨Z365,Z3830,Z365,Z365⟩,⟨Z1200,(R (R Z5194 u86 86) u90 90),Z1200,Z1200⟩,⟨Z2122,Z6156,Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R (R Z7135 u34 34) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4744 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1407,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1407,Z1407⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z6555 u34 34) u98 98),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3213,(R Z7486 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z727 15),Z4857,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1549 u90 90),(R Z5519 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2598 49),(R (R Z6829 u34 34) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,(R (R (R Z7594 u34 34) u98 98) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3658,(R (R Z7761 u34 34) u98 98),(R u1 Z213 1)⟩,⟨Z1063,Z5058,Z1063,Z1063⟩,⟨(R u102 (R Z1973 u98 98) 102),(R (R Z5847 u48 48) u112 112),(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7034 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z397,Z3874,Z397,Z397⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5231 u48 48) u90 90) u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2152,(R (R (R Z6363 u34 34) u88 88) u98 98),Z2152,Z2152⟩,⟨Z3096,(R (R (R Z7310 u34 34) u88 88) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z619 15),Z4769,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5402 u86 86),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2347,Z6628,Z2347,Z2347⟩,⟨Z3229,(R (R (R Z7512 u34 34) u88 88) u98 98),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z749 79),Z4902,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1630,(R Z5571 u90 90),Z1630,Z1630⟩,⟨(R u49 Z2706 49),Z6864,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3433,(R (R Z7647 u34 34) u98 98),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3508,(R (R Z7691 u34 34) u98 98),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4937 u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R (R Z5649 u48 48) u112 112),Z1809,Z1809⟩,⟨(R Z2778 u38 38),Z6935,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3724,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1154,(R Z5104 u90 90),Z1154,Z1154⟩,⟨Z2030,Z5907,Z2030,Z2030⟩,⟨Z2977,(R Z7094 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),(R Z4316 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,Z5310,Z1362,Z1362⟩,⟨Z2214,Z6474,Z2214,Z2214⟩,⟨(R u63 Z3140 63),(R Z7399 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,(R Z4799 u90 90),Z690,Z690⟩,⟨Z1499,Z5441,Z1499,Z1499⟩,⟨Z2401,Z6729,Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R Z7550 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,Z7725,(R u65 Z117 65)⟩,⟨Z952,(R (R Z4968 u76 76) u90 90),Z952,Z952⟩,⟨(R u36 Z1838 36),(R (R Z5704 u48 48) u112 112),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2840 127),(R Z6968 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3797,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1188,Z5147,Z1188,Z1188⟩,⟨Z2104,Z6076,Z2104,Z2104⟩,⟨(R Z3014 u90 90),Z7121,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4696 u48 48) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1395,(R (R Z5333 u86 86) u90 90),Z1395,Z1395⟩,⟨Z2245,(R (R Z6535 u34 34) u98 98),Z2245,Z2245⟩,⟨Z3195,(R (R Z7434 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z713,(R (R Z4834 u48 48) u112 112),Z713,Z713⟩,⟨Z1515,(R (R Z5499 u48 48) u112 112),Z1515,Z1515⟩,⟨(R u113 Z2534 113),(R (R (R Z6796 u34 34) u88 88) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),Z7576,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3595,(R (R Z7746 u34 34) u98 98),(R u36 Z161 36)⟩,⟨Z989,(R Z5011 u76 76),Z989,Z989⟩,⟨(R u102 Z1952 102),(R (R Z5819 u48 48) u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2880,(R (R Z6995 u34 34) u98 98),Z2880,Z2880⟩⟩,⟨⟨Z372,Z3848,Z372,Z372⟩,⟨Z1205,(R (R (R Z5204 u48 48) u86 86) u112 112),Z1205,Z1205⟩,⟨Z2133,(R (R Z6255 u34 34) u98 98),Z2133,Z2133⟩,⟨(R u127 Z3062 127),(R Z7155 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z576,Z4751,Z576,Z576⟩,⟨Z1411,(R Z5365 u86 86),Z1411,Z1411⟩,⟨Z2295,(R (R (R Z6560 u34 34) u98 98) u116 116),Z2295,Z2295⟩,⟨Z3217,(R (R (R Z7491 u34 34) u88 88) u98 98),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z732 15),Z4886,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6835,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3373,(R Z7624 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3665,(R (R Z7765 u34 34) u98 98),(R u65 Z227 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5069 u48 48) u112 112),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2001,Z5851,Z2001,Z2001⟩,⟨(R u49 Z2921 49),(R Z7065 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3880,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1291,Z5245,Z1291,Z1291⟩,⟨Z2166,(R (R Z6391 u88 88) u116 116),Z2166,Z2166⟩,⟨Z3107,(R Z7329 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z643,Z4777,Z643,Z643⟩,⟨Z1469,(R Z5411 u86 86),Z1469,Z1469⟩,⟨Z2358,Z6668,Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R (R Z7519 u88 88) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4907 u76 76) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1648,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1648,Z1648⟩,⟨(R u113 Z2727 113),Z6877,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3439,(R (R Z7651 u34 34) u98 98),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R Z7679 u116 116),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z4919 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1657 u88 88),(R (R Z5604 u48 48) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2739 113),Z6889,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,Z7789,(R u65 Z239 65)⟩,⟨Z1080,(R Z5081 u86 86),Z1080,Z1080⟩,⟨Z2009,Z5860,Z2009,Z2009⟩,⟨(R u113 Z2947 113),Z7077,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1300,Z5266,Z1300,Z1300⟩,⟨Z2175,(R (R Z6412 u34 34) u98 98),Z2175,Z2175⟩,⟨(R Z3118 u116 116),(R (R Z7353 u34 34) u98 98),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4784 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1480,(R Z5416 u86 86),Z1480,Z1480⟩,⟨(R u102 Z2379 102),(R Z6703 u116 116),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3242 63),(R (R (R Z7524 u34 34) u88 88) u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,(R (R Z7696 u34 34) u98 98),(R u65 Z63 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R Z1815 u100 100),Z5660,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2791 102),(R Z6946 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3746,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1174,Z5116,Z1174,Z1174⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z5992 u34 34) u98 98),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z2989,Z7103,Z2989,Z2989⟩⟩,⟨⟨Z471,(R (R (R Z4407 u48 48) u90 90) u112 112),Z471,Z471⟩,⟨Z1371,(R Z5316 u86 86),Z1371,Z1371⟩,⟨Z2224,(R (R Z6494 u34 34) u98 98),Z2224,Z2224⟩,⟨(R u127 Z3154 127),(R Z7407 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z696,Z4807,Z696,Z696⟩,⟨Z1504,Z5458,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6744,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7558 u88 88) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R Z7730 u116 116),(R u65 Z129 65)⟩,⟨(R Z965 u81 81),(R (R Z4977 u76 76) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z1892 u38 38),Z5737,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2850 127),Z6977,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3816,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1193,(R (R Z5179 u48 48) u112 112),Z1193,Z1193⟩,⟨Z2110,(R Z6116 u88 88),Z2110,Z2110⟩,⟨(R u63 Z3024 63),Z7127,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,(R Z4733 u76 76),Z512,Z512⟩,⟨Z1400,(R Z5345 u86 86),Z1400,Z1400⟩,⟨(R u36 Z2256 36),(R (R Z6543 u34 34) u98 98),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3201,(R (R Z7448 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z718,(R (R Z4845 u48 48) u112 112),Z718,Z718⟩,⟨Z1520,Z5506,Z1520,Z1520⟩,⟨(R u49 Z2543 49),(R Z6815 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z7584,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3617,(R (R Z7754 u34 34) u98 98),(R (R Z189 u76 76) u100 100)⟩,⟨Z1004,(R (R (R Z5047 u48 48) u76 76) u112 112),Z1004,Z1004⟩,⟨(R u102 Z1960 102),(R (R Z5833 u48 48) u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2885,(R (R Z7000 u34 34) u98 98),Z2885,Z2885⟩⟩,⟨⟨Z379,Z3861,Z379,Z379⟩,⟨Z1259,Z5215,Z1259,Z1259⟩,⟨Z2139,(R (R Z6311 u34 34) u98 98),Z2139,Z2139⟩,⟨Z3085,(R Z7167 u116 116),Z3085,Z3085⟩⟩,⟨⟨Z586,Z4757,Z586,Z586⟩,⟨Z1427,(R Z5372 u86 86),Z1427,Z1427⟩,⟨Z2326,(R (R Z6567 u34 34) u98 98),Z2326,Z2326⟩,⟨Z3222,(R Z7501 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4894 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5538 u48 48) u90 90) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2653 36),(R (R Z6841 u34 34) u98 98),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3394,Z7638,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z7684,(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z4926 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5628 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z6896,Z2750,Z2750⟩⟩,⟨⟨Z261,Z3697,(R Z7831 u116 116),Z261⟩,⟨Z1090,(R Z5087 u86 86),Z1090,Z1090⟩,⟨Z2016,(R (R Z5865 u48 48) u112 112),Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z7084 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1309 u18 18),Z5295,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2184 u98 98),Z6447,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z3122 u116 116),(R (R Z7358 u34 34) u98 98),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4788 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,(R Z5424 u90 90),Z1490,Z1490⟩,⟨(R u102 Z2383 102),Z6716,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),(R (R (R (R Z7528 u34 34) u88 88) u98 98) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3538,Z7714,(R u82 (R u65 Z69 65) 82)⟩,⟨Z935,(R (R Z4952 u76 76) u90 90),Z935,Z935⟩,⟨(R u36 Z1825 36),(R (R Z5689 u48 48) u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2806,(R Z6952 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3767,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),(R (R Z5134 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2072 102),Z6032,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2997,Z7111,Z2997,Z2997⟩⟩,⟨⟨Z478,(R (R Z4540 u48 48) u112 112),Z478,Z478⟩,⟨Z1382,(R Z5324 u86 86),Z1382,Z1382⟩,⟨Z2236,Z6512,Z2236,Z2236⟩,⟨(R u127 Z3165 127),Z7412,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z704,(R Z4813 u90 90),Z704,Z704⟩,⟨Z1508,Z5463,Z1508,Z1508⟩,⟨(R u113 Z2525 113),Z6768,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R Z7562 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z146,Z3575,(R (R Z7736 u34 34) u98 98),Z146⟩,⟨Z970,(R Z4988 u76 76),Z970,Z970⟩,⟨Z1897,Z5744,Z1897,Z1897⟩,⟨Z2870,Z6981,Z2870,Z2870⟩⟩,⟨⟨Z353,Z3827,Z353,Z353⟩,⟨Z1197,(R (R Z5189 u48 48) u112 112),Z1197,Z1197⟩,⟨Z2116,(R (R Z6131 u34 34) u98 98),Z2116,Z2116⟩,⟨(R u127 Z3045 127),(R (R Z7132 u34 34) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4737 u76 76) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R Z5351 u86 86),Z1404,Z1404⟩,⟨Z2271,(R (R Z6548 u34 34) u98 98),Z2271,Z2271⟩,⟨Z3210,(R (R Z7452 u34 34) u98 98),Z3210,Z3210⟩⟩,⟨⟨Z722,Z4853,Z722,Z722⟩,⟨Z1542,(R Z5514 u90 90),Z1542,Z1542⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6824,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3323,(R (R Z7589 u34 34) u98 98),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3642,(R (R Z7758 u34 34) u98 98),(R u1 Z200 1)⟩,⟨Z1025,(R Z5054 u76 76),Z1025,Z1025⟩,⟨(R u102 Z1970 102),(R (R Z5839 u48 48) u112 112),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7029,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z390,Z3868,Z390,Z390⟩,⟨Z1280,(R Z5224 u90 90),Z1280,Z1280⟩,⟨Z2146,(R Z6360 u88 88),Z2146,Z2146⟩,⟨Z3093,(R Z7171 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z590,Z4765,Z590,Z590⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5399 u48 48) u86 86) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2343,Z6608,Z2343,Z2343⟩,⟨Z3226,(R (R Z7509 u88 88) u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4899 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1617,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1617,Z1617⟩,⟨(R u36 Z2667 36),(R (R (R Z6845 u34 34) u98 98) u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3412,(R (R Z7643 u34 34) u98 98),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,(R (R Z7688 u34 34) u98 98),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R Z4934 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1770 36),(R (R Z5643 u48 48) u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2771,(R Z6929 u116 116),Z2771,Z2771⟩⟩,⟨⟨(R Z272 u38 38),Z3716,(R Z7850 u116 116),(R Z272 u38 38)⟩,⟨Z1129,(R (R Z5098 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2027,(R (R Z5871 u48 48) u112 112),Z2027,Z2027⟩,⟨Z2969,(R Z7091 u88 88),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R (R Z5307 u48 48) u112 112),Z1341,Z1341⟩,⟨(R Z2188 u98 98),(R (R Z6456 u34 34) u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u63 Z3128 63),(R Z7395 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z679,(R Z4796 u86 86),Z679,Z679⟩,⟨Z1495,Z5432,Z1495,Z1495⟩,⟨Z2393,Z6726,Z2393,Z2393⟩,⟨(R u127 Z3254 127),(R Z7534 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3545,Z7719,(R u1 Z104 1)⟩,⟨Z949,(R Z4963 u76 76),Z949,Z949⟩,⟨(R u36 Z1835 36),Z5700,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u63 Z2826 63),(R Z6957 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3774,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1185,(R (R Z5144 u48 48) u112 112),Z1185,Z1185⟩,⟨Z2089,(R (R Z6063 u34 34) u98 98),Z2089,Z2089⟩,⟨Z3008,Z7116,Z3008,Z3008⟩⟩,⟨⟨Z492,Z4661,Z492,Z492⟩,⟨Z1392,(R (R Z5328 u86 86) u90 90),Z1392,Z1392⟩,⟨Z2241,Z6528,Z2241,Z2241⟩,⟨Z3182,Z7429,Z3182,Z3182⟩⟩,⟨⟨Z709,(R Z4823 u90 90),Z709,Z709⟩,⟨Z1512,Z5492,Z1512,Z1512⟩,⟨(R u113 Z2530 113),Z6781,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z7566 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z158,Z3591,(R (R Z7740 u34 34) u98 98),Z158⟩,⟨Z979,(R (R (R Z5008 u48 48) u76 76) u112 112),Z979,Z979⟩,⟨(R u102 Z1905 102),Z5750,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2875,Z6990,Z2875,Z2875⟩⟩,⟨⟨Z366,Z3832,Z366,Z366⟩,⟨Z1201,(R Z5197 u86 86),Z1201,Z1201⟩,⟨Z2125,Z6164,Z2125,Z2125⟩,⟨(R u127 Z3056 127),(R (R Z7136 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1408,(R Z5360 u86 86),Z1408,Z1408⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6556 u34 34) u98 98),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3214,(R Z7487 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z728 15),Z4858,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1550 u86 86),(R Z5520 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2610 49),Z6830,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,(R (R Z7595 u34 34) u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3660,(R (R Z7762 u34 34) u98 98),(R u65 Z221 65)⟩,⟨Z1064,(R Z5059 u90 90),Z1064,Z1064⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R Z5848 u48 48) u112 112),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7035 u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R Z400 u88 88),Z3875,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5232 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2155,(R (R (R Z6364 u34 34) u88 88) u98 98),Z2155,Z2155⟩,⟨Z3097,(R Z7311 u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z621 15),(R Z4770 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1447,Z1447⟩,⟨Z2348,Z6632,Z2348,Z2348⟩,⟨(R u63 Z3232 63),(R Z7515 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4903,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1631,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1631,Z1631⟩,⟨(R u49 Z2707 49),(R Z6866 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3434,(R (R Z7648 u34 34) u98 98),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3510,(R (R Z7692 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1811,Z5650,Z1811,Z1811⟩,⟨Z2781,(R (R Z6936 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z282 102),Z3733,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1155,(R Z5108 u90 90),Z1155,Z1155⟩,⟨(R u36 Z2036 36),(R Z5976 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2978,Z7095,Z2978,Z2978⟩⟩,⟨⟨Z455,(R (R Z4353 u48 48) u112 112),Z455,Z455⟩,⟨Z1364,Z5311,Z1364,Z1364⟩,⟨Z2217,Z6476,Z2217,Z2217⟩,⟨Z3149,(R Z7400 u88 88),Z3149,Z3149⟩⟩,⟨⟨Z691,Z4800,Z691,Z691⟩,⟨Z1500,Z5443,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6734 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7551 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,Z7726,(R u65 Z118 65)⟩,⟨Z960,(R (R Z4972 u76 76) u90 90),Z960,Z960⟩,⟨(R u36 (R Z1840 u34 34) 36),(R (R Z5728 u48 48) u112 112),(R u36 (R Z1840 u34 34) 36),(R u36 (R Z1840 u34 34) 36)⟩,⟨(R u127 Z2841 127),Z6969,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3799,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1189,(R (R Z5168 u48 48) u112 112),Z1189,Z1189⟩,⟨Z2105,Z6088,Z2105,Z2105⟩,⟨(R Z3015 u90 90),Z7123,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4712 u48 48) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1396,(R (R (R (R Z5336 u48 48) u86 86) u90 90) u112 112),Z1396,Z1396⟩,⟨Z2246,(R (R Z6536 u34 34) u98 98),Z2246,Z2246⟩,⟨Z3196,Z7440,Z3196,Z3196⟩⟩,⟨⟨Z714,Z4835,Z714,Z714⟩,⟨Z1516,Z5502,Z1516,Z1516⟩,⟨(R u113 Z2537 113),(R Z6801 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),Z7577,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z162,Z3613,(R (R Z7749 u34 34) u98 98),Z162⟩,⟨(R Z991 u18 18),(R (R (R Z5032 u48 48) u76 76) u112 112),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R u102 Z1953 102),Z5822,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2881,(R (R Z6996 u34 34) u98 98),Z2881,Z2881⟩⟩,⟨⟨Z375,Z3854,Z375,Z375⟩,⟨Z1235,(R Z5205 u86 86),Z1235,Z1235⟩,⟨Z2134,(R (R Z6256 u34 34) u98 98),Z2134,Z2134⟩,⟨(R u127 Z3063 127),Z7156,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,(R Z4752 u86 86),Z579,Z579⟩,⟨Z1412,(R Z5366 u86 86),Z1412,Z1412⟩,⟨Z2300,(R (R Z6562 u34 34) u98 98),Z2300,Z2300⟩,⟨Z3218,(R Z7494 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z734 15),Z4887,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5529 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6836 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3376,(R Z7630 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3666,(R (R (R Z7766 u34 34) u98 98) u116 116),(R u65 Z232 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5070,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2002,(R (R Z5853 u48 48) u112 112),Z2002,Z2002⟩,⟨(R u49 Z2932 49),(R Z7068 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3881,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1292,(R (R Z5254 u48 48) u112 112),Z1292,Z1292⟩,⟨Z2168,(R Z6395 u88 88),Z2168,Z2168⟩,⟨Z3109,(R Z7340 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4780 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1470,Z1470⟩,⟨Z2367,Z6672,Z2367,Z2367⟩,⟨(R u63 Z3237 63),(R Z7520 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4908 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),(R (R (R Z5583 u48 48) u90 90) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2731 113),(R Z6881 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3445,Z7668,Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37421 ok37421)
