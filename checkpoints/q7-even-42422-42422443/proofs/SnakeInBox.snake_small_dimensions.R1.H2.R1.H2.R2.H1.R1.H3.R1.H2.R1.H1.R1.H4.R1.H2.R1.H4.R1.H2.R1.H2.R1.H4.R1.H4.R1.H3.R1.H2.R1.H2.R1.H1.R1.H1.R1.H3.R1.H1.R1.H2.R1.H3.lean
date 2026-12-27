import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s34618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 747678905225494548) (lf 57349)) (node (lf 8191210140627507527822) (lf 3490021400) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906513037) (lf 9150593969139103825978) (lf 15906513037) (lf 15906513037)) (node (lf 13429788193594314408036) (lf 122608700391472) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1812045835) (lf 3473761) (lf 846767993437683750) (lf 1812045835)) (node (lf 33538393350157) (lf 981870486713892892) (lf 33538393350157) (lf 33538393350157)) (node (lf 120410953375891) (lf 9298167932724164952142) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 1004411581708681284) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072140) (lf 13087653934) (lf 111063023042608) (lf 82209907429036952849072140)) (node (lf 9076653869361651925142) (lf 102258474123308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104575551798932480008470554) (lf 1062954524547579912) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 127556167467100) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 9297942718657935556624) (lf 1098986073566904388) (lf 18143619751945)) (node (lf 11806208975238779502624) (lf 116559910174766) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7315693637) (lf 1004417076045676564) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 8707754990291166740488) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3522881) (lf 945837291111579668) (lf 1204363)) (node (lf 15100813457) (lf 981880382318559256) (lf 15100813457) (lf 15100813457)) (node (lf 131405666967755) (lf 9298113881832055013440) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449927727) (lf 134153237332016) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740152582155) (lf 3195245) (lf 8707709970787567370278) (lf 24740152582155)) (node (lf 1071961176664260750) (lf 7084387479601361141788) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 9150566962934502342742) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187076642734132) (lf 1062972120760156228) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1204243) (lf 1008926176385433690) (lf 909834881834975280) (lf 1204243)) (node (lf 138001394393267) (lf 12885426220) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057749) (lf 801717705861644300) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366077) (lf 6272523563778688778248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 9150422809263519252496) (lf 7674728343549600366652) (lf 14698111115)) (node (lf 1728707) (lf 12482723892) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 105015709843494) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 7305577262904345001996) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 7305757411287486660628) (lf 13221601413)) (node (lf 100617059360903) (lf 12885426200) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434513) (lf 119860995244116) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695729) (lf 105015978426428) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537246853) (lf 3252619) (lf 891806189405732906) (lf 10537246853)) (node (lf 32439284441139) (lf 136349911810076) (lf 32439284441139) (lf 32439284441139)) (node (lf 117112082825364) (lf 122609640030271) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147447) (lf 936859779543466058) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 1080943082922508304) (lf 1044949469739221040) (lf 1220629)) (node (lf 33539064504349) (lf 981897974504865836) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 1004417075508805644) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 6936723444023752441864) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186381) (lf 8043708236831480463376) (lf 9003056046445689634876) (lf 103914386186381)) (node (lf 98531217821735768159698950) (lf 1008919572671742004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621357445551800420) (lf 105014769352746) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490077) (lf 801717702841729036) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3211609) (lf 9002920916466635718676) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 1117009263874179096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1080987069898670224) (lf 138553498501216) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124990160) (lf 134155385372788) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 11745222791) (lf 3539327) (lf 8707746001783609655338) (lf 11745222791)) (node (lf 64325524299827) (lf 9298140883638609985564) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120885333) (lf 882810539452432392) (lf 8120885333) (lf 8120885333)) (node (lf 66528440393833) (lf 114355585384528) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 954848892909928580) (lf 864770297587662864) (lf 846774592655032370) (lf 954848892909928580)) (node (lf 139101174472891) (lf 1135030259721961516) (lf 139101174472891) (lf 139101174472891)) (node (lf 942147) (lf 1004393986301149204) (lf 942147) (lf 942147)) (node (lf 2023615) (lf 1098953083654111240) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 9150593946049359642640) (lf 9003074068540780544074) (lf 188431)) (node (lf 14698537163) (lf 136351656640566) (lf 14698537163) (lf 14698537163)) (node (lf 7315742763) (lf 122606955757610) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 1098979473544347660) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548869) (lf 3359035) (lf 765693303735009300) (lf 548869)) (node (lf 4362346525) (lf 123151745122328) (lf 4362346525) (lf 4362346525)) (node (lf 1062963874826322060) (lf 113262583201856) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13429788193594314358828) (lf 114362027737136) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5033385995) (lf 3162467) (lf 91265639514150) (lf 5033385995)) (node (lf 11068316686594672508940) (lf 1134992876326191132) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8929206032956583854226) (lf 9150548947436481200212) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 936856481008582724) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059469) (lf 15033172003) (lf 127555697705008) (lf 114908697059469)) (node (lf 136902151184567) (lf 123151745187884) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 1099000913752653832) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 129757338239068) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378259) (lf 1008885487811067920) (lf 1044949475108126800) (lf 1946378259)) (node (lf 106115557171361) (lf 131953073193006) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638241477) (lf 1044916484390510612) (lf 15638241477) (lf 15638241477)) (node (lf 3285391) (lf 9002947931467330224136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3227973) (lf 1098959680723877908) (lf 872488965)) (node (lf 417827) (lf 1135002771930857496) (lf 417827) (lf 417827)) (node (lf 131405666967695) (lf 8855446067257749012544) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 1004406082942500914) (lf 16175194319) (lf 16175194319))) (node (node (lf 80999653353768227677749252) (lf 3342701) (lf 8707745999584586399782) (lf 80999653353768227677749252)) (node (lf 26941189365777) (lf 105563585773596) (lf 26941189365777) (lf 26941189365777)) (node (lf 7852433477) (lf 9150666042126304673878) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028069) (lf 909835989198389318) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422773267) (lf 79167790186512) (lf 1044942872669356080) (lf 3422773267)) (node (lf 138001260109995) (lf 1080969471201902636) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492374438441861204) (lf 846753702135431180) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 7231754255613330292744) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069837) (lf 8265006115321614434320) (lf 9002893916859104002108) (lf 51129237069837)) (node (lf 1459221259480481796) (lf 954868679756480564) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257863) (lf 1004411579695415334) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 6272640659568023879692) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3490127) (lf 846758099980615700) (lf 1105927)) (node (lf 1908903) (lf 14227767320) (lf 1908903) (lf 1908903)) (node (lf 1513271052884099088) (lf 138552693194836) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129454063665) (lf 111063023214666) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1140973575) (lf 3219847) (lf 1062942977795948586) (lf 1140973575)) (node (lf 63225878470707) (lf 8265069172313467502620) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 630578720997998600) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 111057050501194) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 6420169578360718196752) (lf 1098993765584617520) (lf 29139004497941)) (node (lf 68723570860061) (lf 981901273039798316) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321697) (lf 76972190040076) (lf 6510321697) (lf 6510321697)) (node (lf 1007735) (lf 8560054936911655288840) (lf 1007735) (lf 1007735))) (node (node (lf 103914386137229) (lf 8043735258429244735504) (lf 8560226106682844512324) (lf 103914386137229)) (node (lf 1035945575865442498) (lf 1080980466318344244) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803303) (lf 860290894329774122) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440927) (lf 936825693676109836) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3490139) (lf 9002947938064399990804) (lf 1122313)) (node (lf 129204361715851) (lf 1008926169741606936) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222141603906) (lf 8043735292514105196622) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255348851) (lf 909830485197799484) (lf 8255348851) (lf 8255348851))) (node (node (lf 1187857) (lf 1080943082922860560) (lf 846774590507466800) (lf 1187857)) (node (lf 1387172460931489842) (lf 9150666010240467468316) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 8120885273) (lf 1004411577682149384) (lf 8120885273) (lf 8120885273)) (node (lf 136905775554793) (lf 1062963874087403600) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691192343) (lf 1008885487811002384) (lf 9003056040948131495986) (lf 3691192343)) (node (lf 138551351550138) (lf 11677368366) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990885) (lf 122605479002132) (lf 1990885) (lf 1990885)) (node (lf 1126035162746568894) (lf 846777894142705672) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1319055) (lf 9298275985030361579536) (lf 9003074085033454960744) (lf 1319055)) (node (lf 14698504331) (lf 9150666024534118629430) (lf 14698504331) (lf 14698504331)) (node (lf 15906726091) (lf 1062942977796333610) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 846753701934104588) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 8560054943508725055508) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 95661001654296) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 123158187999296) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 12818546736) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 3309923) (lf 846777896155971622) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 837755296490618908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933445) (lf 9298140914424935563348) (lf 5704933445) (lf 5704933445)) (node (lf 68727329415221) (lf 107764958068804) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114909770817677) (lf 16107044931) (lf 891816085010481200) (lf 114909770817677)) (node (lf 1531963) (lf 1080963973643681836) (lf 1531963) (lf 1531963)) (node (lf 1126021967331803290) (lf 860278797688422412) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846315707) (lf 1062977062656868447) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 7822239221555506102288) (lf 1044950574619754578) (lf 6107389979)) (node (lf 106115624272032) (lf 9150539919346505515054) (lf 106115624272032) (lf 106115624272032)) (node (lf 1941733) (lf 1098959680724262932) (lf 1941733) (lf 1941733)) (node (lf 3178761) (lf 8707908112678497615880) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 909828289731313684) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 119852807651352) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8781650092566125297862) (lf 116562057658446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 909824987639660594) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997285959254020) (lf 3457393) (lf 1062940778773053478) (lf 9887652997285959254020)) (node (lf 62125695688721) (lf 8855301932278463594524) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995510293) (lf 9150666044325327929434) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040563618513108) (lf 1044943978019749958) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013707411) (lf 837748699420622864) (lf 936857579513495600) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 14227767340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 891817738975625228) (lf 1826911) (lf 1826911)) (node (lf 139105067245757) (lf 666607514862911496) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569877) (lf 113259361976336) (lf 8560226102284798001212) (lf 51131384569877)) (node (lf 14295801989) (lf 13825065012) (lf 14295801989) (lf 14295801989)) (node (lf 16577781959) (lf 1044940128051331110) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 8560036924712169029644) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 7674728321559367811092) (lf 2617368583)) (node (lf 1515657) (lf 16107044888) (lf 1515657) (lf 1515657)) (node (lf 16174948559) (lf 136353804124246) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991730552880) (lf 12348809308) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301723143) (lf 3441021) (lf 1098979475557613610) (lf 5301723143)) (node (lf 133603213631667) (lf 8265096193911231774748) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 860280996443275272) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 1044957722653294666) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 7822122127965194256400) (lf 1062977062656868400) (lf 83418980732527781374738436)) (node (lf 35738221912093) (lf 1135023662652096556) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709957996704) (lf 1044957718492545036) (lf 123709957996704) (lf 123709957996704)) (node (lf 909407) (lf 846751500763267080) (lf 909407) (lf 909407))) (node (node (lf 846764701413228684) (lf 9298113855443775946768) (lf 9002956971651933814852) (lf 846764701413228684)) (node (lf 8486466157489704943750) (lf 1135026961187029044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145189) (lf 891817740988891178) (lf 16175145189) (lf 16175145189)) (node (lf 3162407) (lf 1098955282677366796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188959098322862084) (lf 3244381) (lf 8707908119275567382548) (lf 1188959098322862084)) (node (lf 128655344099466) (lf 1117015860944044056) (lf 128655344099466) (lf 128655344099466)) (node (lf 102158438020456222074355730) (lf 8043744299713359953998) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332435) (lf 103360469106748) (lf 8255332435) (lf 8255332435))) (node (node (lf 26939175854089) (lf 1597464) (lf 936846584397054000) (lf 26939175854089)) (node (lf 11437512784544503578646) (lf 837765192095219756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967193) (lf 1004417075240370184) (lf 8120967193) (lf 8120967193)) (node (lf 136905708437736) (lf 1099000918584492112) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14429642899) (lf 783705503489703952) (lf 936852088934760508) (lf 14429642899)) (node (lf 516155) (lf 8855256906177794457646) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 846758100181942292) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 7674692286165279014920) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269903) (lf 10469212184) (lf 1269903) (lf 1269903)) (node (lf 14027415749) (lf 123157785346106) (lf 14027415749) (lf 14027415749)) (node (lf 16846250187) (lf 105015306240048) (lf 16846250187) (lf 16846250187)) (node (lf 3244337) (lf 8560172032700990390284) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 882786895388868628) (lf 1597573)) (node (lf 10805813393) (lf 11677319192) (lf 10805813393) (lf 10805813393)) (node (lf 43435743043599) (lf 8043708263219759530048) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399416036) (lf 127558314950704) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 3228009) (lf 7453331373773036159014) (lf 13624500363)) (node (lf 131403384971407) (lf 1080949679992504348) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045651) (lf 9150666041026793046100) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 1044942872669577284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 936828446616682632) (lf 16912449603) (lf 1044938474622779440) (lf 936828446616682632)) (node (lf 94905178124558541550665754) (lf 954865381221548076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 765688908842614796) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 1099008064269221996) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 102264245534736) (lf 1062977067757174888) (lf 14698127515)) (node (lf 680003) (lf 8855446057362144362542) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 105014500917286) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 666609713886167052) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122437) (lf 3293511) (lf 1044936278552674324) (lf 1122437)) (node (lf 11745419399) (lf 954863182198259736) (lf 11745419399) (lf 11745419399)) (node (lf 8781650092016033906830) (lf 131955220676686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 1044957721042681906) (lf 1974385) (lf 1974385))) (node (node (lf 10537246859) (lf 3539315) (lf 801734195516145706) (lf 10537246859)) (node (lf 62126769446929) (lf 117658213859356) (lf 62126769446929) (lf 62126769446929)) (node (lf 117112149942421) (lf 9298276037806919712880) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980628) (lf 1062972120894373958) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013756563) (lf 954842291477086224) (lf 111056849027120) (lf 12013756563)) (node (lf 35738222026797) (lf 16107044908) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 909804096918732812) (lf 778319) (lf 778319)) (node (lf 1139548161054703804) (lf 8559955857719852957704) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 85837127663781805736280076) (lf 131951059927056) (lf 1044938474623041596) (lf 85837127663781805736280076)) (node (lf 12027736550504854511682) (lf 15033172020) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 1062972118746890278) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 6936741460621285212172) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 8707745989688981749780) (lf 11208302727)) (node (lf 127555698213000) (lf 1008919572671741976) (lf 127555698213000) (lf 127555698213000)) (node (lf 16175079633) (lf 136354072559706) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074449) (lf 129755191378028) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745239183) (lf 3359103) (lf 8560136020396645777450) (lf 11745239183)) (node (lf 133053122240658) (lf 8043744272225569259548) (lf 133053122240658) (lf 133053122240658)) (node (lf 1108007568553951382) (lf 1004400582565707784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 1098989367538212938) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 9150287701274697891856) (lf 936849889508851762) (lf 117108525670533)) (node (lf 68723570810925) (lf 1117012562409111596) (lf 68723570810925) (lf 68723570810925)) (node (lf 942181) (lf 1098983321835044876) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 936823494652854280) (lf 2056415) (lf 2056415))) (node (node (lf 778273) (lf 8855419019271705673744) (lf 8707908145663846449220) (lf 778273)) (node (lf 12175256455500754599946) (lf 113261912113206) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925227) (lf 936853737262678058) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 891813890684928012) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9731907719) (lf 3318163) (lf 6936741474914936373286) (lf 9731907719)) (node (lf 59926672416811) (lf 85765396987932) (lf 59926672416811) (lf 59926672416811)) (node (lf 133605361361107) (lf 8265123242996786741326) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 1062952873400983612) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 117660831105068) (lf 1098976173398310960) (lf 44531361882121)) (node (lf 135802102669491) (lf 1008901980485435436) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 122604674056200) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905574121656) (lf 1062964968028889170) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 963870385950048390) (lf 95667175669776) (lf 936856486981271620) (lf 963870385950048390)) (node (lf 1564859) (lf 7822284274044454305838) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 1004411578487455764) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 9002857859474782650376) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564823) (lf 1080949679992307736) (lf 1564823) (lf 1564823)) (node (lf 13624713357) (lf 9298113878533520130106) (lf 13624713357) (lf 13624713357)) (node (lf 1941613) (lf 105015977410608) (lf 1941613) (lf 1941613)) (node (lf 3326259) (lf 9002947933666353479692) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 828753600833699860) (lf 90117)) (node (lf 1318945) (lf 105557411594264) (lf 1318945) (lf 1318945)) (node (lf 15906414733) (lf 9298167921729048674362) (lf 15906414733) (lf 15906414733)) (node (lf 13429734148749317144620) (lf 108864469516336) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2885787659) (lf 3490145) (lf 882796790993518630) (lf 2885787659)) (node (lf 59927477755949) (lf 1008892084880769052) (lf 59927477755949) (lf 59927477755949)) (node (lf 8929206034056162730178) (lf 9150666037728258162766) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 909834889686761540) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072136) (lf 1116999921649516590) (lf 114361557975088) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 105557411659820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1062924286098661384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 127550328922204) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677893641) (lf 864770297587728400) (lf 1062958376059502662) (lf 1677893641)) (node (lf 11806492703664705601568) (lf 117659421818926) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 1004418175557320724) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 8560199052099731406856) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3547567) (lf 81370034864148) (lf 1597587)) (node (lf 15101075617) (lf 1008901980485435416) (lf 15101075617) (lf 15101075617)) (node (lf 114912858300559) (lf 8265105220901695832128) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 134148203995184) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559941) (lf 3244397) (lf 9002857875967457067046) (lf 15944059559941)) (node (lf 1071961176664227982) (lf 102265050841116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820741) (lf 8855446079352376918102) (lf 6241820741) (lf 6241820741)) (node (lf 139104933028083) (lf 1098986074036666436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1543675923) (lf 1117015865977405536) (lf 936856480001851440) (lf 1543675923)) (node (lf 103916399583387) (lf 954868679756480556) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767837) (lf 105015709630476) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329235005) (lf 630578717843881992) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 9297996761853464100880) (lf 882808887232200764) (lf 14698373275)) (node (lf 1613893) (lf 954865381221548084) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 122607895887910) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 7674512144379207122956) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3342667) (lf 7453331363877431509012) (lf 1220741)) (node (lf 1035927981531652230) (lf 954868679756480536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192721) (lf 123159530176596) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084186161) (lf 107764958822468) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 702640716170477700) (lf 3424633) (lf 936842186350526506) (lf 702640716170477700)) (node (lf 30240126951443) (lf 138548935098396) (lf 30240126951443) (lf 30240126951443)) (node (lf 1098995421161226388) (lf 14966030399) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986896983) (lf 1004417079669555274) (lf 7986896983) (lf 7986896983))) (node (node (lf 15944596496403) (lf 1116971880478343184) (lf 1062963868517138480) (lf 15944596496403)) (node (lf 68723570860085) (lf 1008919572671741996) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 945860934504169484) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 8707610875103090622472) (lf 1056887) (lf 1056887))) (node (node (lf 88521223348365) (lf 8265069165716397735952) (lf 9003074060844199149628) (lf 88521223348365)) (node (lf 127008023109831) (lf 1080977167783411764) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361843598311524) (lf 93464864096298) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522845) (lf 101164465389580) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3277145) (lf 936830092528189460) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 1135023662652096536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 136355548954736) (lf 1728595) (lf 1728595)) (node (lf 132507124957392) (lf 882810542942093372) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13892706439) (lf 107212047581200) (lf 8707800044979138199594) (lf 13892706439)) (node (lf 64324987412501) (lf 8855446047466539712540) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839167513) (lf 882780300131205128) (lf 5839167513) (lf 5839167513)) (node (lf 70926621122665) (lf 122609505894480) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 116558702747780) (lf 9664036880) (lf 8707746006181656166450) (lf 116558702747780)) (node (lf 139100906021021) (lf 1117024657037197356) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 1004396185324437524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 8560090965708674318344) (lf 1958111) (lf 1958111))) (node (node (lf 86441664369572614215221262) (lf 9298167898639304491024) (lf 8707908152260916215888) (lf 86441664369572614215221262)) (node (lf 15772278987) (lf 138550679928886) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 1044940128319766570) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 7231970430594467725324) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 90119) (lf 3391803) (lf 828755799856988180) (lf 90119)) (node (lf 6509830173) (lf 131948911886360) (lf 6509830173) (lf 6509830173)) (node (lf 129756332376204) (lf 116561118134336) (lf 129756332376204) (lf 129756332376204)) (node (lf 139104396091627) (lf 114355585286192) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033517067) (lf 3195235) (lf 1044926379994775590) (lf 5033517067)) (node (lf 11068532865974057410572) (lf 95667980976156) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8929206034056095482002) (lf 8265123246295321624660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 1004417079266902084) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 15033172035) (lf 129754720993328) (lf 114908697059465)) (node (lf 16711622839) (lf 131948911951916) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967331868874) (lf 860268902083624972) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599003) (lf 134148203995228) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 1080943082922737680) (lf 1062963873617641552) (lf 3959660571)) (node (lf 869299194305118368) (lf 136351119769646) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1908965) (lf 1044957719029415956) (lf 1908965) (lf 1908965)) (node (lf 3293443) (lf 1044909887320719368) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 846777894948012052) (lf 1409359877)) (node (lf 1876101) (lf 105557411659800) (lf 1876101) (lf 1876101)) (node (lf 131405532717255) (lf 9298167925027583557696) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 882810542271004722) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 8707755006783841157158) (lf 9887580933094851559428)) (node (lf 62125695688749) (lf 7822284264148849655836) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704818709) (lf 8855446081551400173658) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028053) (lf 936857586962661446) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570453523) (lf 783705503086870544) (lf 1062957271447273520) (lf 5570453523)) (node (lf 7010609527555859234970) (lf 1116998268757737516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839366271999406669852) (lf 882810539720867852) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672121417788) (lf 7305541231908302716936) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143888187405) (lf 8855301925681393827856) (lf 891816086486958140) (lf 18143888187405)) (node (lf 11953940565910645915652) (lf 963875879145439284) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 1004413778718703654) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 747674507178983436) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 8560136008302017871892) (lf 1543577607)) (node (lf 12416508041) (lf 14362001432) (lf 12416508041) (lf 12416508041)) (node (lf 12396716473473078771728) (lf 119861129461846) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279995991999184944) (lf 122609103994954) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3154255887) (lf 3375485) (lf 1098971775351783466) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 9150512887853136592924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839151175) (lf 1004379691844468744) (lf 5839151175) (lf 5839151175)) (node (lf 16712130803) (lf 122609103241290) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 702640710196887568) (lf 127550328897584) (lf 46731190542357)) (node (lf 35738221977645) (lf 1008922871206674476) (lf 35738221977645) (lf 35738221977645)) (node (lf 106390194929471084095471648) (lf 122604942491660) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007727) (lf 8707628889501600137224) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 8265096187314162008080) (lf 8707800059272789360708) (lf 6936696433977169445004)) (node (lf 963883583311200390) (lf 1135023662652096564) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175145191) (lf 882810541734133802) (lf 16175145191) (lf 16175145191)) (node (lf 3473695) (lf 76971988353036) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271623) (lf 3539291) (lf 945837291782946836) (lf 13745036271623)) (node (lf 102266259726474) (lf 1117012562409111576) (lf 102266259726474) (lf 102266259726474)) (node (lf 102157552558725185994768402) (lf 8265096221399022469198) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 1004413780195098684) (lf 7852679251) (lf 7852679251))) (node (node (lf 9346855575561) (lf 1116999919636250640) (lf 882803388063301680) (lf 9346855575561)) (node (lf 1387172460931489812) (lf 9298239962830412316700) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 8120967253) (lf 909832137216704520) (lf 8120967253) (lf 8120967253)) (node (lf 136905775554745) (lf 1062963868517261392) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 1080943082922672144) (lf 9003074055346641010738) (lf 5838675991)) (node (lf 138551150198940) (lf 954858784151732270) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 1004400583371014164) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 1062950676256882696) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 85764859985944) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 105565599039546) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 1062972119015325738) (lf 15906726059) (lf 15906726059)) (node (lf 3506479) (lf 8560136003903971360780) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 801722100888240148) (lf 1106053)) (node (lf 4362346513) (lf 819750793317302296) (lf 4362346513) (lf 4362346513)) (node (lf 44535523139655) (lf 131954281152576) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177957) (lf 14966030384) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624254603) (lf 3342691) (lf 891813892429758502) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 864776894657495068) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852433491) (lf 8855446078252865290324) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867061) (lf 107758515617860) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114909770817673) (lf 16643981379) (lf 936852081955274800) (lf 114909770817673)) (node (lf 33539064487979) (lf 1116992771199516716) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 747674510333100044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 1062977070374420584) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 8264961079325340647440) (lf 1098993770148298834) (lf 10537361555)) (node (lf 565315) (lf 9298113871936450363438) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1099000914557960212) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 9003056017858387312648) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 936849887495585812) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 123151745187864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8191291231262545068174) (lf 117661569302606) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 1004418177570586674) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997286160605188) (lf 3482023) (lf 1098969576328888358) (lf 9887652997286160605188)) (node (lf 35737416605713) (lf 9298023790048298139676) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327672045589) (lf 9298239996915272777818) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 1044957722384859206) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 864770297587499024) (lf 108857825738800) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 14362001452) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 891789698409218060) (lf 794719) (lf 794719)) (node (lf 139105067180221) (lf 828743704423596040) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51131384569869) (lf 116557896908816) (lf 8707800054874742849596) (lf 51131384569869)) (node (lf 1026937276495052932) (lf 14227767348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 1044957720237375526) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 8707610877302113878028) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3260753) (lf 7748515297854340235284) (lf 4765048839)) (node (lf 1908921) (lf 16643981336) (lf 1908921) (lf 1908921)) (node (lf 14027448465) (lf 138552827412566) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279994892218925104) (lf 14966784092) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5301985295) (lf 3473789) (lf 7231970447087142141994) (lf 5301985295)) (node (lf 133603213598867) (lf 8855392004271011168284) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 105012487651336) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 1062960575552520266) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840614172431630340) (lf 8043483056850111528976) (lf 1099005860212703280) (lf 83418980840614172431630340)) (node (lf 68723839311917) (lf 1008923970718318636) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709957996704) (lf 1062954524816015372) (lf 123709957996704) (lf 123709957996704)) (node (lf 115457138689183988937637950) (lf 882780298319101960) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 846763051944411276) (lf 8265105194513416765456) (lf 1044942872669552708) (lf 846763051944411276)) (node (lf 1663051) (lf 1080987063388209204) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1004411579963850794) (lf 16712016101) (lf 16712016101)) (node (lf 3211559) (lf 9002812825677532119052) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188963496369373188) (lf 3277149) (lf 9003056024455457079316) (lf 1188963496369373188)) (node (lf 1053944579064422538) (lf 1135030259721961496) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410953392339) (lf 8265105228598277226574) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255332403) (lf 122608163717180) (lf 8255332403) (lf 8255332403))) (node (node (lf 44531361898505) (lf 107215269134380) (lf 97862709297200) (lf 44531361898505)) (node (lf 11437512784544503480342) (lf 864786790262095916) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1549304248956272724) (lf 1004418174752014344) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1121531563521933496) (lf 122609640112210) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159239) (lf 6715398548333900709904) (lf 1044938479991849020) (lf 12282159239)) (node (lf 516151) (lf 8855274920576303972398) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 1004406080929234964) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 846751502910849032) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564827) (lf 954848888546885656) (lf 1564827) (lf 1564827)) (node (lf 15906513099) (lf 131953878499386) (lf 15906513099) (lf 15906513099)) (node (lf 16846250155) (lf 122607492284464) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 8707745985290935238668) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 891794094777827348) (lf 1138823)) (node (lf 12953329821) (lf 927837185984806936) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929465358) (lf 8043735284817523802176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 129749620351024) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7674692302657953431590) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 1134992876326256668) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995624981) (lf 9298239993616737894484) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582258228) (lf 1044957722250641476) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 936836693155233932) (lf 1117009263874179107) (lf 1062952873400696880) (lf 936836693155233932)) (node (lf 94905178124558541550600218) (lf 1080966172666970156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 1004396184787566604) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019293) (lf 1099008059235991647) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12550627475) (lf 7822257235954015617040) (lf 1099005864776204392) (lf 12550627475)) (node (lf 1614019) (lf 9150593962542034059310) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 122606686961702) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 828743704692031500) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 1062950677062189076) (lf 13221568645)) (node (lf 15503581351) (lf 12482723864) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 136353267253326) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 1062972119552196658) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321394720901) (lf 3178869) (lf 101166478655530) (lf 86321394720901)) (node (lf 11216124826914795126800) (lf 119857237147676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 134704470319253) (lf 105013293342740) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982748884) (lf 1098987168514957382) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161240211) (lf 963849490866044944) (lf 1044946171204288560) (lf 14161240211)) (node (lf 35738222026781) (lf 16643981356) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 1004413776973873164) (lf 1843423) (lf 1843423)) (node (lf 139105000128700) (lf 8707529810309797806088) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 85837127663781805736230924) (lf 136349106503696) (lf 1062952873400959036) (lf 85837127663781805736230924)) (node (lf 12027664488512300269574) (lf 16107044916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 1098983323579875366) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 7231889365801174908940) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3227987) (lf 9002893894868871446548) (lf 13355786375)) (node (lf 1400875) (lf 981901273039798296) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 138553095848026) (lf 15101206673) (lf 15101206673)) (node (lf 132507057856721) (lf 129754720993375) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892722831) (lf 3383707) (lf 8707709972986590625834) (lf 13892722831)) (node (lf 133053390676114) (lf 8265105201110486532124) (lf 133053390676114) (lf 133053390676114)) (node (lf 1108007568553853078) (lf 105015709597704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 1099000918181838922) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 9297861653864642740240) (lf 1044936280565940274) (lf 85771907383428)) (node (lf 68723570810909) (lf 1135026961187029036) (lf 68723570810909) (lf 68723570810909)) (node (lf 827427) (lf 1098955282677751820) (lf 827427) (lf 827427)) (node (lf 2056383) (lf 74772965097480) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 9150566924451595370512) (lf 9003056050843736145988) (lf 221207)) (node (lf 12175328513094792527882) (lf 116560447045686) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449976939) (lf 936842187357421610) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 936849886958714892) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9731907717) (lf 3375457) (lf 8707628905994274553894) (lf 9731907717)) (node (lf 33538124898317) (lf 864776894657429532) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410819158163) (lf 8855419053356566134862) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 1062972120223285308) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398541) (lf 123158389325868) (lf 103366441533488) (lf 44533509398541)) (node (lf 135801968418983) (lf 1080959575597105196) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626206978123) (lf 1044940126038065160) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 1062972121699680338) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 8264925050528321617936) (lf 945863686236028996) (lf 13745439023113)) (node (lf 1564855) (lf 8855301942174068244526) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 909808494965243924) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 7674728314962298044424) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826967) (lf 1116978477548142616) (lf 1826967) (lf 1826967)) (node (lf 15906463885) (lf 8265105217603160948794) (lf 15906463885) (lf 15906463885)) (node (lf 68727060930667) (lf 122608163455024) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375413) (lf 8707908114877520871436) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 6936723450620822208532) (lf 155653)) (node (lf 2214830105) (lf 360472) (lf 2214830105) (lf 2214830105)) (node (lf 129756332376260) (lf 9150666026733141884986) (lf 129756332376260) (lf 129756332376260)) (node (lf 13429788193594314407980) (lf 111063492804656) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5033271307) (lf 3514795) (lf 891803990382477350) (lf 5033271307)) (node (lf 59926672416781) (lf 1080949679992438812) (lf 59926672416781) (lf 59926672416781)) (node (lf 8043744303020015894674) (lf 8043744303011894837332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 909834883244310596) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 12885426211) (lf 115461069619248) (lf 82209907429036952849055752)) (node (lf 9076653868811560468630) (lf 426028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1062972116733624328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 127558314950748) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330320810210796666888) (lf 9664102416) (lf 1044946176573243466) (lf 10330320810210796666888)) (node (lf 96718788228421268288176160) (lf 119858445107246) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906709733) (lf 81370236551188) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 8560226073697495678984) (lf 3219847) (lf 3219847)))) (node (node (node (lf 873778601320824964) (lf 3178821) (lf 1044916484390125588) (lf 873778601320824964)) (node (lf 319523) (lf 1080959575597105176) (lf 319523) (lf 319523)) (node (lf 131405666967751) (lf 8265123235300205346880) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 134155384815664) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740152582149) (lf 3260781) (lf 7305793449980110340134) (lf 24740152582149)) (node (lf 8781505959233624260750) (lf 7822257242551085383708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852499029) (lf 9150593984532266614870) (lf 7852499029) (lf 7852499029)) (node (lf 136905641320661) (lf 1098986069003329604) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422724115) (lf 1135043453861691459) (lf 945863679390810160) (lf 3422724115)) (node (lf 138001394393259) (lf 963875879145439276) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 101164465774604) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 828739306377019400) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 105562780467216) (lf 8560172059089269456956) (lf 1286173)) (node (lf 1459221260487139394) (lf 1135009369000722484) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040927463) (lf 860290894061338662) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 8559955859918876213260) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 7674692292762348781588) (lf 13221666949)) (node (lf 1515687) (lf 1008911876090232856) (lf 1515687) (lf 1515687)) (node (lf 1513271053890756686) (lf 131955623329876) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722499121) (lf 108864470450246) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 3449251) (lf 93464662769706) (lf 1171471)) (node (lf 63225610018867) (lf 7822347314543632957468) (lf 63225610018867) (lf 63225610018867)) (node (lf 1098995421161226388) (lf 127558314950719) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986896951) (lf 945866978798223434) (lf 7986896951) (lf 7986896951))) (node (node (lf 29139004465171) (lf 1134986279256260624) (lf 1098992666072973360) (lf 29139004465171)) (node (lf 33539064438813) (lf 1117005965339246636) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321745) (lf 945832893937762316) (lf 6510321745) (lf 6510321745)) (node (lf 1056879) (lf 765686706665242632) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638229) (lf 8855364976076177129488) (lf 8707773037675025088580) (lf 103914654638229)) (node (lf 118211393151111) (lf 981901273039798324) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361844068098150) (lf 122606955397162) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359007) (lf 846753699786522636) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 8560226080294565445652) (lf 13356032135)) (node (lf 102816082649227) (lf 1008923970718318616) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 138554572243056) (lf 50033618231379) (lf 50033618231379)) (node (lf 132506990739664) (lf 882808887433527356) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 13892968591) (lf 1008913528579162128) (lf 8707908131370195288106) (lf 13892968591)) (node (lf 64325524299797) (lf 9150593952646429409308) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967255) (lf 1004410478170505224) (lf 8120967255) (lf 8120967255)) (node (lf 8121131113) (lf 1044949475577888848) (lf 8121131113) (lf 8121131113))) (node (node (lf 1237015) (lf 954842291477250064) (lf 9002893911361545863218) (lf 1237015)) (node (lf 139101174472861) (lf 1135039055815114796) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892581) (lf 81368088707092) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 8707664918298619166728) (lf 1958079) (lf 1958079))) (node (node (lf 1319067) (lf 9150666003643397701648) (lf 1098993765584699474) (lf 1319067)) (node (lf 13893197963) (lf 8855446061760190873654) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 1044957720505810986) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 7305757406889440149516) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155655) (lf 3440955) (lf 6936741465019331723284) (lf 155655)) (node (lf 2214797329) (lf 136347495268376) (lf 2214797329) (lf 2214797329)) (node (lf 129755929673868) (lf 117660629778496) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177963) (lf 122609505796144) (lf 16175177963) (lf 16175177963))) (node (node (lf 9597722763) (lf 3228003) (lf 1062940778772693030) (lf 9597722763)) (node (lf 1433647) (lf 8855220867485170778140) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 8855419056655101018196) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 945863680263340100) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88520417976457) (lf 15033983072) (lf 134152767569968) (lf 88520417976457)) (node (lf 16711688377) (lf 138546787024940) (lf 16711688377) (lf 16711688377)) (node (lf 999919527894007962) (lf 666609717040283660) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980598971) (lf 134155384815708) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 1134986279256490000) (lf 1098992670636671056) (lf 6107144219)) (node (lf 106115624304824) (lf 138550143057966) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 1062930883168428052) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 1062924286098636808) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 882806691967041556) (lf 4630585349)) (node (lf 1867908) (lf 426008) (lf 1867908) (lf 1867908)) (node (lf 113813078204559) (lf 9150666030031676768320) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 1004410480989077554) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652990688889487364) (lf 3375473) (lf 8707800042780114944038) (lf 9887652990688889487364)) (node (lf 35737416622097) (lf 8043645193033766928412) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852433429) (lf 9150593986731289870426) (lf 7852433429) (lf 7852433429)) (node (lf 136905641205973) (lf 1004418178912763974) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10134659219) (lf 79168327057424) (lf 1098986069003108400) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 1135012667535654956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492374438441861148) (lf 882782499154460684) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792886373586534460) (lf 8559919828922833928200) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 9150449830861283524624) (lf 8707755018878469062716) (lf 33537050976269)) (node (lf 11953940565910645915652) (lf 1080969471201902644) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 1004418176765280294) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 828753600296828940) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3178833) (lf 8707709960891962720276) (lf 2617319431)) (node (lf 15637880999) (lf 14630469656) (lf 15637880999) (lf 15637880999)) (node (lf 1513271053890756624) (lf 123159664394326) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111225344864161882050265136) (lf 122609640865874) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5301739535) (lf 3391869) (lf 846777896424407082) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 7896161312436369653788) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7986667591) (lf 860278797419986952) (lf 7986667591) (lf 7986667591)) (node (lf 16712130791) (lf 1044946177043005514) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 7084252365015470014480) (lf 129749620588592) (lf 46732801155093)) (node (lf 35738221977629) (lf 1080980466318344236) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101313232) (lf 1044940126306500620) (lf 15101313232) (lf 15101313232)) (node (lf 1007711) (lf 801715503818473480) (lf 1007711) (lf 1007711))) (node (node (lf 720662262378037388) (lf 8855391997673941401616) (lf 9002947964452679057476) (lf 720662262378037388)) (node (lf 1035941177349128326) (lf 1008923970718318644) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712016103) (lf 882798991828877354) (lf 16712016103) (lf 16712016103)) (node (lf 3490079) (lf 1044912086343614476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3178845) (lf 9002956945263654748180) (lf 13745036271621)) (node (lf 128655344124075) (lf 1135026961187029016) (lf 128655344124075) (lf 128655344124075)) (node (lf 102158438002440724053245970) (lf 8855392031758801862734) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 1004417078730031164) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175854093) (lf 107214061027352) (lf 891810587452260400) (lf 26939175854093)) (node (lf 1499191) (lf 95661001654316) (lf 1499191) (lf 1499191)) (node (lf 6510256153) (lf 936853734980976648) (lf 6510256153) (lf 6510256153)) (node (lf 136905775456441) (lf 1062972121565462608) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838921751) (lf 1116971880478507024) (lf 882808893406216252) (lf 5838921751)) (node (lf 138551351550108) (lf 1080959575597154350) (lf 138551351550108) (lf 138551351550108)) (node (lf 1925351) (lf 101165002645524) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 7231970428395444469768) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826977) (lf 783712100156669976) (lf 1826977) (lf 1826977)) (node (lf 129206509461643) (lf 7822284280641524072506) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 1098983323848310826) (lf 16040943819) (lf 16040943819)) (node (lf 3522863) (lf 8707709956493916209164) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 101165002260500) (lf 1138821)) (node (lf 6509830161) (lf 837765192095219736) (lf 6509830161) (lf 6509830161)) (node (lf 44535523139599) (lf 136352327729216) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980517101) (lf 127556167467056) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 3178857) (lf 1062950678270148646) (lf 11476787339)) (node (lf 96218744414351) (lf 10469408796) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933397) (lf 9150593983432754987092) (lf 5704933397) (lf 5704933397)) (node (lf 66528305913909) (lf 122608700588100) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 720655664502898824) (lf 16644595832) (lf 945859281344233520) (lf 720655664502898824)) (node (lf 94902964506261946789871642) (lf 864793387331960876) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555817045) (lf 1004393985764278284) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 1099005860212703327) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 8855256889685120040976) (lf 127555697705052) (lf 10537361547)) (node (lf 581699) (lf 8265105211006091182126) (lf 581699) (lf 581699)) (node (lf 2007269) (lf 860280998456541222) (lf 2007269) (lf 2007269)) (node (lf 3227913) (lf 9003074032256896827400) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 945857086750343188) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 131948911951896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092566125297806) (lf 119860592590926) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 122607492628530) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720907) (lf 3506545) (lf 8707908129171172032550) (lf 86321394720907)) (node (lf 62126769446957) (lf 113260167282716) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 9150666047623862812768) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863572) (lf 1062958376529264710) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013723795) (lf 9663873040) (lf 1044943972181000240) (lf 12013723795)) (node (lf 1548349) (lf 14630469676) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 1004411577950584844) (lf 778331) (lf 778331)) (node (lf 139104664527037) (lf 6936642379230459625480) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85835946946058649289785356) (lf 119856431841296) (lf 9002947960054632546364) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 14362001460) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1062954526560845862) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 765688905688498188) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3293521) (lf 882786896999645204) (lf 9597689991)) (node (lf 1908873) (lf 16912449560) (lf 1908873) (lf 1908873)) (node (lf 123709085573265) (lf 123159932829786) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107241) (lf 127556168122472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 3506557) (lf 7305757423382114566186) (lf 9731956875)) (node (lf 102266796662930) (lf 9150539909450900865052) (lf 102266796662930) (lf 102266796662930)) (node (lf 1108007568553951430) (lf 74773166424072) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 1062960569982378058) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371454885892) (lf 8264843985735028801552) (lf 1099008059235991600) (lf 83418980840616371454885892)) (node (lf 68723839311901) (lf 1135024762163740716) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 1062926485121916940) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 891787497708060680) (lf 2056439) (lf 2056439))) (node (node (lf 846764701413179532) (lf 9150548910053085855760) (lf 1062957271447470148) (lf 846764701413179532)) (node (lf 50033081278475) (lf 1135030259721961524) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712081641) (lf 909832139498405930) (lf 16712081641) (lf 16712081641)) (node (lf 3227943) (lf 846777894411141132) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188963496839159814) (lf 3293533) (lf 9003074038853966594068) (lf 1188963496839159814)) (node (lf 33538393350187) (lf 1117024657037197336) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605092925651) (lf 8855401038958056620110) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 1044940129527726140) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143082815497) (lf 360483) (lf 1044932977064558640) (lf 18143082815497)) (node (lf 101717107957927) (lf 11677319212) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054145634328) (lf 105012488011784) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 136905708437688) (lf 1044950569250971730) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429642887) (lf 6862972500923845558288) (lf 1062952878501363772) (lf 14429642887)) (node (lf 516143) (lf 9297996778346138517550) (lf 516143) (lf 516143)) (node (lf 1089999768121016514) (lf 882786897200971796) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658034785) (lf 8560136001704948105224) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826971) (lf 981870486713761816) (lf 1826971) (lf 1826971)) (node (lf 14027415693) (lf 136351925076026) (lf 14027415693) (lf 14027415693)) (node (lf 15772246187) (lf 12819300400) (lf 15772246187) (lf 15772246187)) (node (lf 3195187) (lf 936825694481678348) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 909808493555744788) (lf 1204359)) (node (lf 15100813469) (lf 954858784151683096) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929432590) (lf 8265096213702441074752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 129755190755376) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3342697) (lf 846767995585265702) (lf 1155085)) (node (lf 855780147877691534) (lf 100066027552796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 8265123247394833252438) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434528969722038816768052) (lf 1062957277017636932) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936836693155233928) (lf 1135023662652096547) (lf 1098981670956531760) (lf 936836693155233928)) (node (lf 103916399648939) (lf 1116994970222805036) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294557) (lf 105012756086796) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889492573) (lf 1099008066416705644) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698111123) (lf 8264979093723850162192) (lf 1099008063799459948) (lf 14698111123)) (node (lf 1630403) (lf 9150666020136072118318) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 860285396503117862) (lf 7986815079) (lf 7986815079)) (node (lf 3195149) (lf 6936642381429482881036) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 1098979474081218580) (lf 10000375941)) (node (lf 12282290311) (lf 954865381221548056) (lf 12282290311) (lf 12282290311)) (node (lf 62128917192783) (lf 138552290541646) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186217) (lf 1098983324385181746) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731940485) (lf 3277173) (lf 846770192460939306) (lf 9731940485)) (node (lf 11216124835161333661712) (lf 123155772080156) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 134704470204565) (lf 122606687084582) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1099000917913403462) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 981863889643962384) (lf 945870276460675120) (lf 14161436819)) (node (lf 68723839311931) (lf 16912449580) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 936853735249412108) (lf 1827035) (lf 1827035)) (node (lf 139105000063164) (lf 9002677715489687502856) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 86322065875085) (lf 138548129792016) (lf 1098981670956793916) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 16643981364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 1098969576328912934) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 8560054939110678544396) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 9002902902068126203924) (lf 11208351879)) (node (lf 32438747504683) (lf 1008922871206674456) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174948497) (lf 131956428636256) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919587536) (lf 129757338861676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11745222795) (lf 3408255) (lf 7453367404769078444074) (lf 11745222795)) (node (lf 1089973376620322962) (lf 8265123215508996046876) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 122607895642120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 945870277333106768) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 116558702747794) (lf 783705503087034384) (lf 1062950679075455026) (lf 116558702747794)) (node (lf 68723570745373) (lf 1080987063388209196) (lf 68723570745373) (lf 68723570745373)) (node (lf 876647) (lf 1099000914021089292) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 1044909887320358920) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 9298140877041540218896) (lf 9003074065242245660740) (lf 221199)) (node (lf 12175328519691862294538) (lf 123157516910646) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255283307) (lf 1004417077522071594) (lf 8255283307) (lf 8255283307)) (node (lf 3195179) (lf 1044936278015803404) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79174032212100) (lf 3408225) (lf 801731996492890150) (lf 79174032212100)) (node (lf 59927477723179) (lf 10469343260) (lf 59927477723179) (lf 59927477723179)) (node (lf 133604958691475) (lf 9298140911126400680014) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662547) (lf 1099000917242314812) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398537) (lf 136347495268387) (lf 107764488110128) (lf 44533509398537)) (node (lf 7010591510958326464662) (lf 1116988373152940076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398212635) (lf 1044909887320743944) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615731) (lf 1098993765584724050) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677910037) (lf 8855220860888101011472) (lf 1044942878038360132) (lf 1677910037)) (node (lf 1564847) (lf 9150449847353957941294) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 1004413777510744084) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 8560172030501967134728) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564815) (lf 1134992876326060056) (lf 1564815) (lf 1564815)) (node (lf 15906513093) (lf 9150548933142830039098) (lf 15906513093) (lf 15906513093)) (node (lf 62129722712109) (lf 107764957872176) (lf 62129722712109) (lf 62129722712109)) (node (lf 3424565) (lf 9003056020057410568204) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 8707610881700160389140) (lf 286725)) (node (lf 2214830097) (lf 116553870049304) (lf 2214830097) (lf 2214830097)) (node (lf 114362766885004) (lf 9298239979323086733370) (lf 114362766885004) (lf 114362766885004)) (node (lf 13429788191944845590572) (lf 122609103093808) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2885804043) (lf 3539297) (lf 936839987327270950) (lf 2885804043)) (node (lf 59927477723149) (lf 1116978477548273692) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929188018558074372242) (lf 8265105231896812109908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 936856487451033668) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 12885450816) (lf 12348784688) (lf 79724190736521)) (node (lf 12953526455) (lf 116553870114860) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855819) (lf 1098953083654496264) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 129749620613212) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 954842291477315600) (lf 1062960575082758218) (lf 1269787)) (node (lf 11806492703664705503264) (lf 123156980039726) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16443580645) (lf 122605479362580) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 8707800026287440527368) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1062930883168043028) (lf 1089541)) (node (lf 352291) (lf 1116988373152940056) (lf 352291) (lf 352291)) (node (lf 114912858267791) (lf 9298140903429819285568) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 105015709941810) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740957921293) (lf 3309933) (lf 7674728331454972461094) (lf 24740957921293)) (node (lf 35737416622125) (lf 9297996768450533867548) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241820693) (lf 9298167937122211463254) (lf 6241820693) (lf 6241820693)) (node (lf 139104664576213) (lf 1099000917779185732) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570207763) (lf 702640708586242064) (lf 107758314094640) (lf 5570207763)) (node (lf 102816351084699) (lf 1008911876090232876) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556701) (lf 122607895674892) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 6936606350433440595976) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944730714125) (lf 7822284257551779889168) (lf 8707746011679214305340) (lf 15944730714125)) (node (lf 1459212463387459588) (lf 12885426228) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16577798375) (lf 1004410480183771174) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 9002677717688710758412) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1613957) (lf 3457359) (lf 7748479269057321205780) (lf 1613957)) (node (lf 1368201) (lf 13825064984) (lf 1368201) (lf 1368201)) (node (lf 1513262256791076880) (lf 136353669906516) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 70926084153393) (lf 122608835559494) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1140973579) (lf 3187075) (lf 1044928579018031146) (lf 1140973579)) (node (lf 63225878454323) (lf 8043708243428550230044) (lf 63225878454323) (lf 63225878454323)) (node (lf 134154714382484) (lf 860264503768612872) (lf 134154714382484) (lf 134154714382484)) (node (lf 7986798647) (lf 1004418179181199434) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944596496389) (lf 702640709660016656) (lf 115454895603760) (lf 15944596496389)) (node (lf 68723570860077) (lf 963886874261880876) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838173) (lf 1004418175020449804) (lf 8657838173) (lf 8657838173)) (node (lf 1056863) (lf 6936741458422261956616) (lf 1056863) (lf 1056863))) (node (node (lf 103914654638221) (lf 9150512881256066826256) (lf 936856480807256132) (lf 103914654638221)) (node (lf 127008023044231) (lf 1008922871206674484) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621361844068098148) (lf 860285396771553322) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408159) (lf 882782497342357516) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 8707800032884510294036) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 1117010363385823256) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618214931) (lf 138555109113976) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 1004410481660166204) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 1080943082922598416) (lf 101167015542832) (lf 7600842263877932630150)) (node (lf 1387141674136125460) (lf 9298167905236374257692) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 6510272537) (lf 891817738707189768) (lf 6510272537) (lf 6510272537)) (node (lf 13872528070710259515496) (lf 1044957723055947856) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910035) (lf 963849490866208784) (lf 8707908135768241799218) (lf 1677910035)) (node (lf 105565801365660) (lf 1135043453861691436) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925349) (lf 81370236190740) (lf 1925349) (lf 1925349)) (node (lf 1827007) (lf 9002812823478508863496) (lf 1827007) (lf 1827007))) (node (node (lf 1319063) (lf 9298239956233342550032) (lf 1099005860212703324) (lf 1319063)) (node (lf 15772377291) (lf 9150593966940080570422) (lf 15772377291) (lf 15772377291)) (node (lf 16846266603) (lf 1062954526829281322) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 7674692288364302270476) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 7231889370199221420052) (lf 155659)) (node (lf 4362346521) (lf 138546786959384) (lf 4362346521) (lf 4362346521)) (node (lf 129756332327052) (lf 119859653066816) (lf 129756332327052) (lf 129756332327052)) (node (lf 16980484331) (lf 122609640030256) (lf 16980484331) (lf 16980484331))) (node (node (lf 10403029131) (lf 3260771) (lf 1098969576328527910) (lf 10403029131)) (node (lf 26941189349415) (lf 9150368772665060474908) (lf 26941189349415) (lf 26941189349415)) (node (lf 6241820755) (lf 9150566961834990714964) (lf 6241820755) (lf 6241820755)) (node (lf 66528306159669) (lf 1004418178778546244) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 114908697043081) (lf 16107044899) (lf 882808885621522480) (lf 114908697043081)) (node (lf 136352328261814) (lf 12214255660) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126021967331868826) (lf 1004384090159480844) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846315739) (lf 1062977068226936936) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107127827) (lf 100065222246416) (lf 115461069701202) (lf 6107127827)) (node (lf 106115624304800) (lf 8265069182209072152622) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676933) (lf 1062972117538930708) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 1098953083654471688) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 891813891221798932) (lf 1409392645)) (node (lf 1368103) (lf 116553870114840) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 9298239982621621616704) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 1004411580500721714) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997286160605194) (lf 3441009) (lf 9002947947960004640806) (lf 9887652997286160605194)) (node (lf 62126769446959) (lf 8265006121918684200988) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045637) (lf 9298167939321234718810) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461525) (lf 122608834805830) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10403094675) (lf 819734300642705424) (lf 909835981346619440) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 13825065004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441811996) (lf 1004410478438940684) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067245805) (lf 8707493781512778776584) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 9298023783451228373008) (lf 936852082760745020) (lf 51129237020685)) (node (lf 15369674949) (lf 1135012667535654964) (lf 15369674949) (lf 15369674949)) (node (lf 16040911015) (lf 122606687322150) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 6936723446222775697420) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3211601) (lf 9002857866071852417044) (lf 4764803079)) (node (lf 15637733513) (lf 15033171992) (lf 15637733513) (lf 15637733513)) (node (lf 15101206735) (lf 131955757547606) (lf 15101206735) (lf 15101206735)) (node (lf 111225898279995991998988336) (lf 12819300444) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301723147) (lf 3416479) (lf 1062950678538584106) (lf 5301723147)) (node (lf 102816619585683) (lf 8043735265026314502172) (lf 102816619585683) (lf 102816619585683)) (node (lf 5839052823) (lf 1004393985495842824) (lf 5839052823) (lf 5839052823)) (node (lf 16712130775) (lf 1044946171204460618) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 85771570872336) (lf 134148203970608) (lf 46732801187861)) (node (lf 68723839311925) (lf 1117009263874179116) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101313184) (lf 1044912086343999500) (lf 15101313184) (lf 15101313184)) (node (lf 974959) (lf 101164196954120) (lf 974959) (lf 974959))) (node (node (lf 846764701413228692) (lf 9150539902853831098384) (lf 945863680062013508) (lf 846764701413228692)) (node (lf 1035945575395639430) (lf 1008926169741606964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 1004410480452206634) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522847) (lf 1062926485121531916) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9739988966106397196292) (lf 3195229) (lf 1098959680724238356) (lf 9739988966106397196292)) (node (lf 128654538793098) (lf 1080987063388209176) (lf 128654538793098) (lf 128654538793098)) (node (lf 102158438020455122562727954) (lf 9298113889528636407886) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896979) (lf 1004418178241675324) (lf 7986896979) (lf 7986896979))) (node (node (lf 44531361898509) (lf 286744) (lf 909824986230177840) (lf 44531361898509)) (node (lf 11437260579116744491030) (lf 819750793317302316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120868889) (lf 936823495659749384) (lf 8120868889) (lf 8120868889)) (node (lf 136905641238713) (lf 1098992666073096272) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159251) (lf 1134986279256424464) (lf 891816092660973628) (lf 12282159251)) (node (lf 532543) (lf 1135002771930906670) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 122607895740436) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 7453331357280361742344) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269911) (lf 864776894657298456) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 116560715481146) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 1099000916034355242) (lf 16040943787) (lf 16040943787)) (node (lf 3211569) (lf 7674728317161321299980) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 846758097833033748) (lf 1204357)) (node (lf 6510092321) (lf 864786790262095896) (lf 6510092321) (lf 6510092321)) (node (lf 61028197556295) (lf 138551351017536) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484325) (lf 127550328922160) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 3211625) (lf 7231970444888118886438) (lf 11476885643)) (node (lf 131403384971431) (lf 954848888547082268) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995625029) (lf 9298167936022699835476) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 1044942878508122180) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674566190327676371080) (lf 16912449571) (lf 103360267518000) (lf 7674566190327676371080)) (node (lf 94905178124558541550665770) (lf 12482723884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057755) (lf 860280996711710732) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 1099005867393450088) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 9150404794865009737744) (lf 129754720993372) (lf 12550643867)) (node (lf 614467) (lf 9298140893534214635566) (lf 614467) (lf 614467)) (node (lf 1876165) (lf 1004396186532397094) (lf 1876165) (lf 1876165)) (node (lf 3293449) (lf 6124985642184786214924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 101165002620948) (lf 10000343173)) (node (lf 12282355879) (lf 138546787024920) (lf 12282355879) (lf 12282355879)) (node (lf 8781650092566125265038) (lf 123159127523406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 1044940128856637490) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940491) (lf 3539313) (lf 9003074048749571244070) (lf 9731940491)) (node (lf 62125695672337) (lf 116558702215196) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704470319301) (lf 9298240000213807661152) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027414004498644) (lf 1062958370959122502) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161207443) (lf 927820693310210064) (lf 1098987168514752560) (lf 14161207443)) (node (lf 35738222026805) (lf 15033172012) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 909832137485139980) (lf 778327) (lf 778327)) (node (lf 139105000128748) (lf 7305577260705321746440) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 85837127663781805736280084) (lf 123154966773776) (lf 945859282015502396) (lf 85837127663781805736280084)) (node (lf 47834057990151) (lf 14630469684) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 1062940778773078054) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 828755799320117260) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3342673) (lf 8560172037099036901396) (lf 10134560903)) (node (lf 15637880969) (lf 954876376337989656) (lf 15637880969) (lf 15637880969)) (node (lf 132505178595473) (lf 131956025983066) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107217) (lf 127558315606120) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731956871) (lf 3539325) (lf 7674692304856976687146) (lf 9731956871)) (node (lf 133053390700723) (lf 9298113862040845713436) (lf 133053390700723) (lf 133053390700723)) (node (lf 999917328870719638) (lf 860285394489851912) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 1062972121162809418) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 8855139796094808195088) (lf 846777896961278002) (lf 117108525670547)) (node (lf 33538661785629) (lf 1008926169741606956) (lf 33538661785629) (lf 33538661785629)) (node (lf 876645) (lf 1062972117002059788) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 909801896485978120) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 8265123208911926280208) (lf 1098986069003305028) (lf 270351)) (node (lf 12175328519692063694914) (lf 1135039055815114804) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621465828) (lf 909820589593149482) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309863) (lf 882806691430170636) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188963496839159812) (lf 3342685) (lf 765703199339659302) (lf 1188963496839159812)) (node (lf 26941055131661) (lf 1135039055815114776) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211795902611) (lf 9298122896727891165262) (lf 118211795902611) (lf 118211795902611)) (node (lf 111830139851395719213236274) (lf 1044957721713770556) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 26939175837705) (lf 1597484) (lf 1062947375842476080) (lf 26939175837705)) (node (lf 101717107957911) (lf 954858784151683116) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 74773166784520) (lf 1794139) (lf 1794139)) (node (lf 136905708339384) (lf 1044957723190165586) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14429905047) (lf 7084333429808762830864) (lf 1098981675520393276) (lf 14429905047)) (node (lf 1581247) (lf 105564793733166) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 1004410478975811604) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 8707709954294892953608) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237135) (lf 1008892084880637976) (lf 1237135) (lf 1237135)) (node (lf 15906463941) (lf 138550948364346) (lf 15906463941) (lf 15906463941)) (node (lf 9224444023324234301610) (lf 14966784048) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309875) (lf 8707800028486463782924) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 936830091722620948) (lf 1597575)) (node (lf 12953329809) (lf 963865983540641816) (lf 12953329809) (lf 12953329809)) (node (lf 114912858300615) (lf 8855392024062220468288) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 129757338239024) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 3178861) (lf 8560136018197622521894) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 7822239228152575868956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 8855419057754612645974) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676543674628493180980) (lf 1062957271447494724) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 936836693155217544) (lf 1008923977362178134) (lf 891820483057057840) (lf 936836693155217544)) (node (lf 103916399648923) (lf 1135009369000722476) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 122604942131212) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 5460866824533992112136) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 8855274904083629555728) (lf 7453367414664683094076) (lf 12550627467)) (node (lf 1663171) (lf 9298239972726016966702) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1004400584578973734) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 7231790286609372577804) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3244363) (lf 7231970434992514236436) (lf 1155205)) (node (lf 15503646887) (lf 1116994970222805016) (lf 15503646887) (lf 15503646887)) (node (lf 53331750412305) (lf 117661971955796) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 1098976173398679602) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537279629) (lf 3309941) (lf 882798990016774186) (lf 10537279629)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (node (lf 134154714497220) (lf 122608834625599) (lf 134154714497220) (lf 134154714497220)) (node (lf 8121147507) (lf 936859785985917002) (lf 8121147507) (lf 8121147507))) (node (node (lf 7748434236364146507923) (lf 1008885487810838544) (lf 114355383959600) (lf 7748434236364146507923)) (node (lf 33539064504365) (lf 954876376337989676) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 936825694683004940) (lf 1827031) (lf 1827031)) (node (lf 139104597409980) (lf 747672308155727880) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 103914386186389) (lf 7822347307946563190800) (lf 8707908141265799938108) (lf 103914386186389)) (node (lf 12027736550504384708614) (lf 16912449588) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044900) (lf 1099000915765919782) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473693) (lf 8707628891700623392780) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3178841) (lf 8560199058696801173524) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 1080980466318344216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353681) (lf 136354475212896) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124990184) (lf 134152767570015) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892706443) (lf 3506559) (lf 7674728333653995716650) (lf 13892706443)) (node (lf 33538661834773) (lf 9150566931048665137180) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510272597) (lf 860290892048072712) (lf 6510272597) (lf 6510272597)) (node (lf 2039929) (lf 1004418179583852624) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 79168327221264) (lf 1098979476094484530) (lf 116558232961156)) (node (lf 106115557187741) (lf 1117015860944044076) (lf 106115557187741) (lf 106115557187741)) (node (lf 942183) (lf 860278798225293332) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 1062924286098276360) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 8855446040869469945872) (lf 9003074066341757288518) (lf 778267)) (node (lf 99740291233317385788735498) (lf 131953610063926) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 105014769713194) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 1062950676525318156) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138699) (lf 3440993) (lf 101166210220070) (lf 1138699)) (node (lf 59926403964941) (lf 954848888547016732) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 9150593980134220103758) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 891820491177246788) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907429028706310520840) (lf 136347495456812) (lf 108863999754288) (lf 82209907429028706310520840)) (node (lf 9076653869361651925158) (lf 1135002771930857516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 1044957718224109576) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615707) (lf 1099000918718709842) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910025) (lf 9150368766067990708240) (lf 1062957276547874884) (lf 1677910025)) (node (lf 1581121) (lf 113261375242286) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 936830092729516052) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 8707745983091911983112) (lf 3162371) (lf 3162371))) (node (node (lf 1826959) (lf 95660598984728) (lf 1826959) (lf 1826959)) (node (lf 14027366541) (lf 8855446063959214129210) (lf 14027366541) (lf 14027366541)) (node (lf 68727060930605) (lf 107758515421232) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 9003074034455920082956) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p34618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc1d5533b82aa4b241d553398ade1aca401c8c510054cde315865ea66b1a741d59333905a22fa998c12502a54cbe10d838e8f631ec445f532d8c1618442ba429b8ed20a6c10043d180ca16d41e8532b81c2037401243ab87260eaa994d023222e06b47e55327892612b42549052890f0e84243532586fa0364917532384120cec0c581b68f87208c3e153218e1a0cb21d9c03b07654c7e27784eb09c2299298ec6270c4a15d2461c8c511854c6e82d849523a14c663aa873682a70e4c019815325920eaa243c689090d4c5e8969029093e4522243c13d090d4c561cf85f50ae90cbe1bc832ea62704cc24453118a7a14fc24145b38b6616bc3b442cb84520b2a987c3a10266121a986c70d065d4c2e2f0822704fa498a984c3a1090d4c1e039930591361e5e43c8796a6070e742d483cca603032c149433186f20cc297fc3790e1a0cc297ec19703a14bee2fa809904e14be63b586930e510a8e1be82a2a5ef0ddc10d838aa5c716541164feda5c64bba7dcd2f71f7e3ee413c8fec9f7f47b413a8fbea5ef3ed47e2827d1f9d436e14090daa5eb15f42e152f3853e4bc6319862f0ae90e9e1c983a6a5df089c04182608fb709fc3ed52ed89d2139c62f52eb83063e6a974c57d07554b9e122830104854b961f78421081d4b8e91d879aa5c340540c18f4ea5bf010c0ad52dd8eaa1bda96dc76d0e514b661bc867b0cfe0cca96bc03107594b56113808b04c14b4e35a867d09810eb62c083ac8fb716042f08393044e020c01882610fb60eb2416c87910594b462ca86b28f6321e43d852cf807e08b2966c58d0e6a1aca965c393035e492493992c9905e1ece40a87b2a58f053c0db455188b61542962c223071d4b0e30f83750562032c14852c181b2046a95fc365071d4af630f85ff0c9d4aee3b88382a57314cc3bc84430a954ade10f838ea56b0e4c2c083a8a5674a5c3b452b1873a150429f83d0a55f088494952ad830612b40a947f38116097a08fc8c70fe5046608f81e902314aae0c190188aa714ec1118552a553036c08b52a7827a122a178c37305e14a963c98826a5070dbc94152a3805a0ea2950c53f241e00940c98200a53f205c3f3c8db0fcd4a760f581fd022d4a6e43e9299919e1eea920d24110894a5e38487070ae94a5610f929381b20472948c5ed0c6d4a3e1bb830907214a361bb8390a517077408044358a82039421a52898e1e11e428752878a66085c941854b250b207c441c88511054a0e10b8386a50300f43c28024a4ff1c140c88318a4fb0de438a927b8c4a1da22a7c53b0a9d49e6355873aa4ef1a2409e82d8a4eb036410f811483ab19e42ba86cd0d6d074e0e981e503a9498e2b192630c0d49ce17184b5024a0552938c5a300a60efa3c9c8c90f2549be01e81c902b549b63868768a4d71c2c39b52698e3e181a933c781104949962b585650799498e44f88c7111149863208602a4bf18fc92ec5df0c05496e01c807ca4b3030c0de81c30401495e1d492558c0e494e41488a39182228a927c1c7021a030a3edd24f0fb51e263c488bd0d3d494636d8177060120ee41d924f918e2092926c01b002a01f2925c10f00f949262c18033096a0eb2923c6550ed1491636d817709b11f1e0f18865119e1f1a921c6e90ed148f63148660a46f07a40f382a30eba0c0a917c62b0545058e385850e82bb058c00b815ca44b024406146098a76154a302c6090aae1812911c78502b5487e2ef86068fa745d412290a0800f001c00287d28f0b04bc096820081e703cc078878524464894201921ea44b00b4891840122551f4691e87d0a447488c014922507fa3f22912c0291f9d1e1607880cb01e6033407480c50f0a490a21ac63508690a861be82a0a433150431a84388f0b48649178784906722542e140098012000c9124785805a00ac3c290188fa719b41654785804e08b401680270012000c2b2856b224637f470083f52242177c1ed883d0f0a1f4c419923f2466420c91b911f037a070c05c8065079e483c10047d98a8210d23c7c78f0fb120e643c8838a433009c90c524381e248bc911524191b622b2418c8c710751e063c08830a47f001c00085a1046548f64638894a477231c3ed5239a45220f291bc02d005640640139235818600840ad50dd8bc2177c86e485d8f122172919c009000248c62cf83bca45f165c013822ca45b170c44bc785112d48ae2e1855f0d3148a63c28832a44f165c11652258bbe0f6a911c02d00523f1a3fac7d311921fd2910c83b118e227a90fc3ff228548660169218a43b23243e9521b8b16165c2c891d8853b0df414e5219845a162c2cb9128a42f231c3e8521587360eca3efc8c10fbd484e2d085c29fe3162c2cb8ff0a42322043d4c8b30f51483e0b88175004905be0b9816f00490e3e1bb838ea41b1c2c0cc850ea417032c1568102a41314f422883e10869481e1af821b071d481640488db11950e161b78384a40704c416c46bb80f201ec01246b58d7615a435a50db850a09dc86d4a6789da13ac26f8a66867f0cfc5f652018c9219148cc51ff8cfe0b628fec1e703de07428acd17122b20b848c651fb83d207c40e851f98ade0b4412151f7826200942b982daa3eb47d4322863f223147d688d8649237d47ce02e8061040147c624884a320d547be1c984ab074d47b6143828304fa3ed28f5c2170705) (ReplayFast.packedGroup 6 0x1da29dfc62305214ef610d92fca777010c97153b984fe193a9dbc04304594ed602d807ca76711cc287875509b14ec6065861f25754ebe1aa8771070918861a48620a75b14949d5c76f0a954ea63ab8330a74f062c380831aa74b17ac13653a3870a4e86395939f917220629ced20907c2038c06f850d08f600929cdc84911214e66385939783324dda9cac0c102b2073298dc77926364ae23d2c0a70f494e4e14e82a30c5e09c23d2c2b70196097408092c30fce1e929c8c0d308394e3e2929364a71b06240db53658416110c15b80a725724d9444081dd0f520402310c70103160dc4292876f041614cc43d887d10124a6445c831b063206dc0dc872b0e52493c04185e10cda0494301889f2476047c444825f05961b1c310888ea7170f4c9b0c61d26c14e2600b82d8a70f15a416c5385870a4da408042d38e22066c169833291af068c28847c38f86235a3dfc1b90f7e04029c1c2cf05f94e061378332a6ff4c6c2a5528ba51606e29bec21d0c114dee0cc8510a6f307c408b4505831a147c37f8504a6ef0f84288536584164d929bac3e501354d561f0843491bf1c0446f861f04ba22b43f3880926aa0a429b9c3e126e3068c38b85108e8b052c0db46538eba136a326c6530e8a19329b7c20b0a954db6104936b8ef60e129b4c7ab103d1f9606c82a085170e1414587e510394d9e30b86af0e6d4d9695c929b03714d8e3be8385250b4a142a55361819a106a9afc8b10ca14d760c581b8a6b71c2c28848b7904222da9acc77f10494d5e11085508f6f1edc40f535583ba0c6a9a9c54b26a3220c45a534f8c560a829a6c63505414d2e31182928f7f1ea43df534990ba20aa98dc72b260322e443e439186ee0e42979c82d0f994ba688590bb21fa1f6c7e152e584364a3202bc05500ae0802965c78b0f994af60f18890a577040432787ad116d4ab6314865ca54703340815287893a406293dcf231ebe09fc7a252739f9a454413f90c6a4d322c432752598c560a7a92bc13d0d120b6a927c7290afe1caa14dc37d053548de01e9258a4630e7c972522b8726495a905c57b245547be1be92f2a3d74c9c98d4fbf85023efa470c02b2559237e3b692bc91bb15fc93448db86de4a1a46cc02d25d1233e384927a919b0dd498045518a761542464c36f25750eb61c983ac918f0e4c95148c580664b2a3f9c5e30fe523060f59236917b0e5491848b3806a493a442c03324e50e1e1b7838685230dd41484261844e0982131c22704c5097e113825e87bf0e5c1ef48798426482a2a5c5330a950ee61ca83b8877f0e541df42f386e60bca11ac225046908c6112823084670894119429386ea0a4a1edc39707b50bbe1b982ee862f0dc418b42cd84520b32434c36f23d50e0e1b7838287030dbc1c043a987260ea2411c03323dd0e961c983a488db0e6423643bb872a0eea1dec39507790f061ca83c088d30e642344471873211c2235c39908d5140629a85008a0b14d4282441b8a72106a27fc53509fd1f2641187c89043208c41048139046204a403c823100d1fb641187ec8f5b208c3d641e3910a078a3e0c8850f8121264428848902b221443447ab910a1eaa3dbc8850f6d004640a80108f4720543d14799902a1e623fcc8150ff11e2e43c878a90eb21e443a485590f221523d0c8790f4122c645988b0908f22cc42347e591661f923fec8c50ff922e646788cc90cb233c432480b919e202a3f1c8cf0fc5223e46d888e8f1b236c3c6484591b62112404c8db10111ffe46d87fe915722ac45e4873915621ca431c8ab10c521c6460887090a32304428483f918220fa3f8c8c10fe11e7e460879e90c32324430484f9192213a3f7c8c90fdd222646388888eff231c3bf4859918e21623a9c8e10ea5224e46e87529123237c3a9488f91b21d4a33bc8b90ced158e4478562911b22342b1488b9116158a444c8890ac51f3e44985628f9b22442b141e38f9a078a3e5c7cb03c51f263e781e28f8b1f240f1478d8f8a078a008c78d00211e2e3c580108f0f1e1c00847838f0600423bfc77f00211eee10585330a9621f446787bb031606dc46687010e5221ec46d880905c60c629a3c3ef083e103a18ac37106290c661b8831886370dc418d45038a6a140a20ec53908390f661cb83d887bb0e5c1ee43d7872e0f5a237c39908dd47c625591f0a6430de499043b387360eca0b1c53d02c50e461118390a61b0de4986531387424c4a95cc21525714a0e3be9282a5ab178c96a52a78d124a9a924c39324914d1610e854ea4cb016c932527f86e249fa938c39524e14a2629e9288a45f0df4917429f86fa0a7a152c37d054910e62a084388a1714f428543ef873e0fba219c541086510c62a08430886f150421b42ff86f60bfa181c37b06050c161bd830489070e84241433386f20cca196c37906590cae1bc832a89170e842454485874212121e7c39d079d137629f84dc89b714fc26d44d98a7e136217ec37b05f90c061bd8300a40f0de490343cd873a0f321e4c39d07910f2e1ce83ca89130e8424444d58a7e135226bc53f09ad0e361bb838c87170ddc1c552098c524822289c53d0a25143e29e850e8a1b14f428645118a7a14422a6c53b0a990f461ce83d0a6230e8498852bf84364afa922c53f248949461bd9250a687161c35953418c56198a99fc0bf25811ed646287b4a67b)) (q (ReplayFast.packedGroup 6 0x50fe2ff872c93fb145c4fe543d8dfe237aa1dc13b18a213c4525413b89ca139c5294137827604dc100543988e61352a1bc4ed188d50d62758a48a867083ca18c34f119150be1bc8197040150b60cb8330803f007400f801b043202fc35d80d7022d50ae0cc83e70a2150a606083b1081d064e9ca81930049509e21e8c3a98ff31fc65a89e5087e320a63fd4270886110463f542793c210f44e354258c6a039421b53338b060ea49998698a6eb065406f9374a84707143c2542190162062a0dc091282d4fe69fc83a8a82f17ac13753b986c64ee2a01c9bb087e30ea9bfc19726194bf610992c30ef61f9c40b8386a58f063428e92c6a5731c1418d528b840e1eac3e0928aa4230334103843f0f974eb43e2d21102011ee63e5810081e311cc26c40ed83160dc410380f1036a03b407b87c50f6a0612078c7bd0f721ed43c680f103092346468819d05a945262c686b2846b013411a51438c6a505a468d27711a20b5a600c569259d2f9e2f9827097c306dc0ed818494eb1bfc39547298562193a37ec6fd0e523052468c6870a1d211e02b807c8f5b211c44041938326055c0e647298e322ef43d686b50e5227944e7869711a20d7c96289e10a4246f2468c9a111a2250a530c2c124fd248e160831891a31c0434b876d029a25b42ff872711a21d2e3fe82ea8e53481c394416d82da248a394c7ad251a1c6435a8bbd0e521824631830716760adc2ff8c470d2e453c8aa83fd225a125c8a4927717c243e2394c7ad251a1c6435a8bbd14ea1db439482b714c20c1c3a58c9518022f9c34b814d058243e45fe90288e971d2c2908c4697fb04c416a4acb82ee136a394cb5f169e2c7434b85210e021ca498092b894c329c453085210e9529d665a8a7509da326251fd3010e51248e29b83710d920b04403c2f1100e1d4a3d6d3450f5a26ea46fc76f26fd22b611c82a28f5b318c565928d11be481c3d6480fa6560a8a3d6d28d0eda30043808b5f0bfe2d7c15b8c0106ee2ef41838a7117ce0b040b4880f195a500c87b88ad03321eb2456cb5f18022e6c12e93a521711eb69ca8b5f056e248c3d691432835203e5af82b71802064493f831b101a203c5cd880311621eb445682f091bf110c28b8b3b056e17fc46f835f25fa444c200911a91bf2cec62c819908860adc2ff9143272a507c1bb83072836237c51f84e717fa5036a0684730eaa143a46fc2b70886237c5c5541f87420e7c28651438332055c23d941f039a450c286541f8332055c23d81cd07ea1432a0ec7570545506e29e932b0402506c3ab862f2816009413880610539506e15082a325f608e4286847302f1506616090e8a82f039415147ad887611045478c7e8637097496187ad0635450e1fd91429597505ca0c941b1596445aa0dc76d06be2d7c60082b70bfe1c0439588cb10120c1c6008bbd17ce0b0493f90f3280632b2a0ccb5f056e441aa0bc74b16755036239850d09b20fa49074a8f886a4bec96d46fd958226ec37e8a8f18c5502e1f481a10a21502600e815aa6371a5c0a7906e951f2a3c21d8c5f089e4e3c98d8c3b0c3a2cec3b682070bfe029c95d538f856e2cea5f0cbf505822f8298dc0cd187549a6288924183e21f625acc30725192b7e3e181b895970adc5af4a8f8c12317a3d6c80b0fd11bf63b7940d28121bf45748959088608545ac8a8f01960ac454387ad0e96145c56f871703464dcc2888acb07a64f0a5acc4430ede2a1c15b85ff0e96145c56f871703464d54920474b8bfe0adc221876f25724c6c440874b24d11bf637e89ba91ff15f41d446fda812503437e8c6291fb0134a0546fd977a149495c887d11721bf41059299271a220445887a910f61f9c9c784430ede2d649c5928b013e028c47e88ff15fa032c30f92c302060a4c328804d0c9e17842bc940b8b424b2a9c5c2b115f92d665de8525257221ec422938f0886502c5ac87172715502e9c78525257221f41059299031a502c0db538b83464d549c58b44a82b1f0c3945413807a030a3ddc5250f75502656089bb18c614943b78bbd08865022a06d40d158150460f88510a81b10ec3b78543177a082c29293ad0f7621f445c940d13ca26844b685ff0e561bfc4ed937308c1503e44b888aa81b10ec10593ad10fa4a645de8525281a2d8c05381bb029229d2a02c237053e0a743ae9404a81b4e3c59d540b82922832a04c7bb17e9501e11b82a3280b07dc181524195961444066861d07a64902a01c2d705aa04e4944540188e649129ffc5b500ca0f3a9a6c473079d4b6e072934c8dfb1a4437e92daa7fb0ea49fdc0ad0fc31e8c417478b84c201343c587e0a71b05149c653f98b864fde44b8826a7eb08bc2dc8258a7e702fc95453c186f24f029f8c03700ae00929f7c1f102394fb61a893d8a7d716c41e753778e164dda9f4d29903714f9e25e9214a6c7085c9b153e58262057a9f1c56704dd4f862c592cea7bf00e49eec59104594f6e9b49282a7b30e140dc93d78f82207a9eac0cd02014f4e06692ba848309041678024a7a3064c0ca86baa79f02ec95053cd8326065401247cb8f521f2a920c64f2482106a9dcc19725fd22b63a7864e9097064c0ab81ce8f5b187c065884b108a1eb43f688ad25864ee4080538ba71614429e5c60727931e8c45453c78e1a1cf29e2c6d30ed14f0e311841aa7831c4419786838d06) (q (ReplayFast.packedGroup 6 0x53e4548865f03fa07ac1238115048a396466885e10bbe34dc7548dc129aa3812754c64119d934de68b94d51a6d33b654882471bc603dc07d8ce119da0fc46754de3848a537ca778e2699a32a441228cd11bea37662bc8a910c82180c13c8285295a345a6eac59f1ba315e4a6b4cd19522091412394b1114e22843d088971baa33446fa85790c820a1466d8a912962339c6e880f729aa02b40428ea89bab15e468e8d310c82336e2cf85c099a3229c3d08a91048a020c13f80ad1bea091412380f719b522f602c88bd29f22a44a58876503fa07ac1238d111b8204546e58de319a2374468b80f707fa0fdc21b8dd90cc652cc6ea48bd80b253e454894b1048e22f474b8eb119f638546a683fd07ee532c13b80831dca3b34a6c84130bc61e6c41883da917b52d41fb83fd1522091ca5f88bca96b53a454848bd83fa07ac08a94f9152252c445e8cc71a7b347469e80fd296922f63b294f90cc62a44a588e55299601c43c887950f021e7ca6c82771c0638247028413117952fe548824703fa07ac08a94b129ca0fdca7583fd297d53ae663804f1a615396670804f1cfd52fe3b294f91522198c12394b11caa013c54894b11d5607f43b2843703d61824a394e5583fa1d9421b8ce719a633b4675864901f6104c4e24e45a4720f6a02cca91048e0e8ca7c8a911caa391467d8cd300b20ea4412882f104e48ec3d188970b8219043248d0119da34441f9840119a233ac66385e3011609dc05682b104bd3916a758a91074653e472a88c7104e225c4178799104a1e04a588e451c06013c45e859f00e217042208e0915220e8ca7c8e55118e20bc3cc8827112e52fa722d4e5152252c41228e44a9cb53ac54883a329f239544638827112e20bc3cc837d06ee013c2cf80710b820ac415c8b76a97f52fca7254eb95220e8ca7c8e55118e20a4451882f0f32209491d94b11d623854a568de3009e089c03880f701fa3534772840107ea3c3c76685e104f21fcc1588602a9cb2a44a58824529c952fe54883a329f2395420094bf29620914a7554f984922a42a7bc67d261153d66e594d51d0553ce01683ab254a01c2a78c183149d53be1bc837b1316267c1608994a81f19b4a0754e59c8a37d4691804f29c953b61238cdaa9d73964722859f29ad52b61bc837b06fa09b4a56826a9cab091472a857d29d309147215331896a4cc2a73c04f00e55206a408ba6a9cb03dc03854e38ae21acaa70c67d026612ec98454df86f20dec1be82d705aa15bca6ec01d0485536e1bc837b1d46526c71554d9810602b2a6bd4d31be90166a58837b06fa16642cf824300b2339a95dc2b7257553561bc837d0bea026413954d38c821702a68d40f0b85533e2f08888a99b178c1ed54cb81ee03e470454c989e23272a5cc57b05c652e2a63c3bf08da20de42e8836a98b139c65654c389d213c44e954c193aa250c27389e0a97f091472a54bd8a72034c0f154bba4521e0aa5cc66d291952de3c088bca96b1d9421d866303fa10dc6a68d311a6e3474a59c4130c922712a58c37b06fa52be2da8065048552b62b694ab8036090aa54d3d7036d0ee62cf83b8a94f18fc30154a58116178c1ee54a3810a02c2a50c82d0755523637284ad0d3936d61bc837b027a1a2416e4db18fda1d4a6d2c6631b43100432f4d9d86f20df4a454d99808e36562cb92149abf011c90a4d1186f20df49d24ccd88ba046a548c7651b2a357c5488db5199a36946ce8d99050634446d8865f0c822c2a688c2531b4133366ca8a91291a33343ad92cf0b2a1cda666cd99152236d43b281fd03d634441428da104a2094c66681151b62197c07b864112d552361bc837706d136ee2bc92609b3b0de41bd8d9c9523357c1bc837b291a36945488d9d85ca0b7c6dd8d9d293719fc16b4a91a93e34446af948d1b4a06b40f581f303960ddc5488a92a91b527c1bc81eb03e60ddca464a91a93e0de40f581f31b4a526c0e58a91067229e2a4fc591259d526e1bc833b06a22c025d2c33b174936569dd837b06f22ff46ce80430eb60df41bb822d0ace16441368db51b2a526ca4ec73706d1526e2fc8dbb0eb60de46d2873905c21c84a4cc3131749525e129865ea92b020c05854938042057aa48c7190d7151fe022947ea91f161c35b548d839a0d9a54dca9315220cf454d548b812209aa164c2c91111522636f830ea90f167c02783bea90b167c97a54838cea04ac236548196d20abc5dd4a378266057a518ca331462145c51b547f8b264f9aa3ec04524291ca630f8728a8f70dc4380888ea8f351e45d3833d174151e61a1834f17d551de3ff8816a8eb1dec10982b9270951cea399475186e11044db5475888610f44d85473937230e421f8c5ca8e32a545df8349174151be2ea865e8d071a1c341472b8e021caa22fc22108be1822a36c0d3278551ae3ae865e947f145c37f876f04164eb41ad8a3ea8d302fc10c81d0a8cf01340168073254a0e9aa32c1a30e2e143aa31c6ab0de9518606a80d70049517e9b48386a7ab085421f93d4a8bb087ca2dc30d251951669039392a8af0d7412e93a6a8ab0d741a48b1aa8a714940dc545190062032449c80b11254a060489280a89f1b04373544d8a3e147464b5427a84e318aa25c43d157d51260b494478d820bcaa22d1990dca4672a21ca4f25da3132a1ad43514a5510628b85251501) (ReplayFast.packedGroup 6 0x283c1418e18946307b4782853b0a7a27d44fe81f50282073478b84b314620b8c71c949f259e53ac78985970e3e13145314a318a7614f451849f59cae3c143ac81ff03da07d45368d8b13ea1cdca4f82511aa2073470c811519fe06bc07b892693eb29b46c58f0527a614ec0f681f50a7a16549678d51039a06bc4fb89f50a2a539435584e513f5539629d853d29c953ae29f853d296153a6010801d02624ac471c856d02560fbc27c8ed0a9cf0c741b34a73860a0c3a536c759293629a69dd87368f631ec434f49fd93fa29cc534852514d929ce28c851f14e5539652d8a5d0a3227caa6fc595277607b40fa92cf03994efe06993bea9b7185423054d7822a118264fcc9f0a95535630a865ea9974b240a854c189ea21864308826a97f12d424f8f1726223bdaa5bc77b0c3a084c2209351a6be0e1a64fd3510ca11c16382889314c131c629d853f0a7a150464e8c9f087a31c29e9c53f14954d7e9af881c9a4f349ca5b93d299a320bc3cc8cd129cd52861478232a7a735446ae84a90dca4f4aa25c13309154f4e2be944b113620b4a5083aa9a4f354468780330afa12ac1d58827112e20bc3cc8825242e4f4c69354b78b1a4edaa59c53f0a7a52caa5ac13125bd4c4633e9310a96704cc24254b187424a9a9e9c251048a347c6658d150b420134698c5c11a6201c2668c827112e20bc3cc88250f02167c6688de7009e1704038861d056e08349e94d359a6a0f4468a54a18066343ca4dc591276d523602d83caa89715f429f8541290a34d41e892131a294f663b7872ca7472b5c9bcc517159d4bbe38b81a3066148e63b886ff27453c3e22c937c9dd319cc38082cc9dcb512c55a49fd93ea27f44fb4ed3896e0eca766c3a51d7f4fdc2e04eb583ca4de2758d4c329813aae2bd948c9d53014c11948078d82201a751c80b06313a46a3283ee9d0f1bc43ae865c9cff1c2c2854e55810a02b2702c0810efd380e2d0804d0465378e0428de29bcf167c02783bc9bc7177c1ed4dd98bc209fc9774dd58e1a1ce211ac5a10469374690e87829b6b0bd416c47f184660aec3f887d49ab31df42a54d53a75e1e3440b4d4d84124f62095c12b0cea11ba448d4bd1121350e2c686b89a7b060c0394d37801e0b32698c2b10465348e2f086069a3b0cf45814d17a5ea226c685c82d0749340616687f98ff21f3a043c777070d0146112808700a20042676c4f908dd1e3e3c7882e99d752843eb4cc79a02229c303427386f20dec67d82d70ad209cc9678d5884e70de41bd82d70ad233ac13992cf1a1509ce1bc837b05aa0b5c2b4857106fa008413986671a3a33b466392cf1a55331e25a92cf072600241128d231a2e094412985e1198e353446c85a125e5347667d8d311a6e34746a9837906f6300416b4d1d872636d40048d11293e350c68b849d1a4609441298cc71a9a347402688d90b420a3c4129217046533b667685830afe34de695949f1d3933b61bc837b19da1604a4d8d319ab2527c78c4d01905a492267dc37906f6526a676c2bf29b533ae1bc837b17f9339e2f088dc99c3021427c83dc99a3167c02785c100e211041de4a918b3e22f631f85c080b301c498285c0801353e45488059001222f46a68247005233ea45eca91048e016400488bd152252c466880291a6209142cf8d1d1ba222644518dd90bc2177c69b4cd1952201640048ce1198e0914a588ce7074622f42fc94f90eca07f40f581150cbe334c3208dd51132228c6ec85df19d9002602c8009005a378c54840099a0222f42fc94f9152252c43b281fd03d6334400483f907ea182474384370cba0474a394cd1a9f207f40f58e9707fe04746688e148013340445e8a91296207f40f58d3d001239fc1ff811d19d6380a69ec1fd03d63a0c1ff811d19d63812004c8bd0bbe167c6808059004e002469e83ff1d2237f42bc86410b82226445186010e3e4b8c7514d3d83fa07ac08e8ceb1c1100262098009247248ca680c247152122f602c8a91048e22f46808d3d19c3338401680291a5533866708031198d34f6548824729f252c43b283fd07ee4a743318d3d19f639546634d3da9f22a44a5880291a7934066a980291a0122f600194f9152252c445e83ff07f2100c7748ed31e1e3ad42099233106a20fc1ed85e3295a379a45eca91117a00b46f1c24529d922f654894f929621d940fe8e7f1d2e3a741fd840108723a0c74384131d56198c3248c3880b32a4402c88bd1d523aaca748a91048e53e43b281fd03d60ffc201865d1dd204747878d010c9203f46f14eab9bfa100c70e4ea9917a0164a7c8a9129623aa412382451c2a380c6fe8cd307fe0fe40278dd51c12381444a8413296d3aa62fc88bd00b253e4548876503fa07ac32f824719d60474a5683ff1d2e372c3208279167133ae3b294f90bf2197c548824719a219047548de30bc2177ca7a83ff07f23afc07e8cea99a353e474b8cd107f23b32754ca91048a091c3b294f90bf2197ca5885790c82378c75486031142225ca7483ff1baa3aac07e8ce69d530df41bb8b7b85520acc5bd4cd18eca2a44a5881fd07a610e4a7c85f90cbe3a5c7588cfb07fe3b94322841301fa271245ec05929f22a44a58876503fa07ac45e8247022a197c6688e971d6233ec70a8f0f1a9a013c07b82851bc6191477283f11d9a02140568e598f3a1e4c0384cd18eca)))) (q (q (ReplayFast.packedGroup 6 0x16842cf8d519b5e0f4475749f59aa23aba3d7c7af277627d26a8c0490a7e15041e54cff8bd6186256cc09d29361032540c53b188527d6988809d03da07d429e8d871afa07346c184f913ea123c56749f59afa361c9888d8309f2027429d853d036635cc4fa8c8b0a4a324439a840d0b26357a4fad311091e360a3d7c09d01a207b40fa848d2776361c6be81cd010a1ebc6c789f5150212dc6bb857d00620eac412882f0f4602c40d98ad91ae52a066c3809d03da07d40e68d8309f214ec29e8a8116ae06cca208d730e6a2d6a4fad3bb1b0e35f43d78d8f01a233fc4128d87013a07b40fa81cd0f5e363c0688d510e6a1634246836b13ea360c6c58d6b063a358c71cc2771ad1362e27c812b10b620fc6708557045a009c02383ab1aed33fe67f8d519ae60a046b44cff813a07b40fa81cd1afa361c56cc73510b220c4246836b13ea360c27c8ce10256178c6b5831d1ac527d639a858d091a1d6429f81f50a7a0e8495384b70cfa0ccc6bb92cd0bd615f401883ab0dbe15d430c88270b3218e4409c8970b791ebe29f853d0f5e395c6c147af8bbe0e5c2468ce11062209496b8d770b26541a297c67f076704c416d40d181a2204c1d98cff0a5e27d429d853f03da07d429e8141039a2b642738adc876733fc3d78e9b0a5e354401883b3091a03440d28eb11b1612ec96f8ef7026238e41d3934902553ac62978d51035e3c1267fccff1e0939de2ca8c7099ff33fc068853f0a7a13e477b8e578cfa122c6f2c01725c533fe3d78e9b0a5e354401883b3091a034429f853d0a823b44a808de5010633fc77b84bb0cfa362c2458f05035e00841d383ef105e17a43d18f1304fe02c267fced11e0a14bc6a895011bca020c3d78e9b00620ecc24683a7104a20bc3d18cff1b16526c789858104fe1784058851f245533fe2978d510106089c3d78e9b00620e4c06889f5035e049ca4a80ab0efe09fc0358f1319fe33162c68c71807208b2572c27f292a1f841d64a6d8a7614fc435cc4d087a313a433c82b074d14be78283b3091a034429e854110d6209442c88670a5e29b425d803d1dee132c75994e902b529b629789f510ce139c2748d8b076603444fa853b0a7a29b40a48bbd0d562f3c28f8bd494db0ecc068853b15ca1ab4967452f93ea219c273886b105621cc1d9848d01a20694295852f14da362c0c18cff006a4b8a536c3b301a212ec0e48ef71cee13e43928ed107f63c4a433c86727760342435c7af1d360ecc24683a50b02527c78948678a7a1ebc1d984c10a7e034433e848b003a27d46c5818319fe00d4925853f0a763b9c2a28c4c8f5f0ecc06889f50ec612dc25e8f051dee362c0c18cff291a3acc26587af07f2100c1ff8ed10cba3b9c27c8c708f5f0ecc06884b71dee27d425e8d8b030633fca468eb309963c1429f81ed03ea35440e681af15710ece06887af1d36164ca8580d10f5e3a6c2c989f503060ecc67f47af81a21ebca5f8813a776362a3e4c0530b460ef23d7c9f50a7614fc34ecc3f09ce310a068c69d01a23a6c78b87590a7614fc3d7840307fe204a3d7c75f0de227d429d92ec8d3b27d429d875f0de24bb478b80d11d361a746a887c929921ebc76887590a7614fc1f883f710273c147738f130e6e151438f8ca68f5f3c14042948d1d660e541cd853f0a7a13e477b92a72a1238e46c5822905c6049401781af02aa395c3d7877f00a6092c6d947c98f923b440688e9b0ebe1bc41f88cff1aa227d40ff853b0a7e07b4773811701f23ac23e4ccff01a23a6c78289f52992060c27c8d8b2a123bda34ecf170d3a12b46c547878f0e20fc6f1469d9e2e54242498ef681a33c5c34e848d01a11a7634e8e57005a094467f469d9e2e160c1d189f5075620ac45594c91026118c3358867028221ac34c869d02923c5c29d8f05098a145c38f87c915a121ae78b881310ce27d433585830756209442c812709d211b2433cf17102619ac2c183ab105622ac6c5886b10ce1a7a435c86b1b163c5c40984630b060eac415887307461a4c7828a6d0a5e069425f815c94db13c44fa486b9b163c5c409866b0b060eac41588ab0d32219e5368f049027532478b8583075620ac4558825023e20bc4fa8cc50a7e14c429e8ef707424a9c71c80511b1604cc2458569276d1f26a7a8f1280a319b43d9858307260b8c44281250d3e1a74102818d1dd20b34165851f0a060d240b4886710d6200c40987c9289201449d355178a7614fc29e84e9193953264fa853b0a7e1d7c29e86f12992531465054c98a7614fc29e84e92991545641d83acaa27177c42d885d107e20ac1ee80030759034625a849d01a2362aa88c71f1921543e2b49214aa1b12dc988548d8a7e1504a4647898f1220aaa85d47d1b15542625c94b2aa0f011c1164ce784fe339aa82c53b0a7a2b5c6488519192d540e00d92e6aa0314f42a094ff813217d41f754fd8cfe0b6aa7dd42718bd53e600d80c281a352cc77b40cf819e03443bf54b791561a62518c2b9296d27d65188f050a7614f44fa94df13f94e7e9cf8726a9eb07b40fa94efa93653b6a4f81cca7a716549674e198bd609c4531c015045928c67828f171462362c5318a6d8e3e526c7894a6394c628c46c5949b1e263c1429d853d13ea27f40e48d511c320a145074a639e0a27d478b853b0a7a27f40f681f51cee0744391949f1e26) (ReplayFast.packedGroup 6 0x724946836c8d3307b4946863b8d321c7c3918d570c7639ea34ccd4b1e121c84739863b83920db22b0c131270e4eda27dc467083207ec3b1865f008603443af92e309f61bcc6fb85610c8239722b0ca6b197113ee02192e30ec607fc12293b7054615dc2b385690b2e094448d84fb1e12384c7868daf1d2a33e47798641009a12745b28b9f055253ca27dc1ff0ec60a8c29d853d09f63c7471286410ac218ec38d44fb83fe1d8c151853b0a7a1a6427d86bf0ac21c6c32086491aae16741fa8eec8e3735e457546bf9c3e38046cd8e0f072612bc1d282250b4219ac41288271112225c2fe85c08d3307fc3b182a30c76347c70f8e011b36383c0e480b9072616843358dfb04de4c2c6e2463b8a7a15042b0863b2a020fbc0498d571a36190413c8b648c7707b4206859d039202fc320838f16ca279c1598c2e8b3b3b5c27c8efa8ac32d6c65982ab172d119e6c384191b1e119c6c9871f0eb21cdc0fd8d0f0ac2167428c863b017e363c068876303fe07b46b4865f0c822d944f382b3055230bc5cf928d048a0a8a31dcd8f01a21d8c6b4865f0c822baa2cecd8f01a21d8c29e8d690cbe190465945619b1e03443b1853b1ad2197c3208cb689f714ec29e8d731511119e0fd93d31a1d10660fd949b293e343a0fdc0d108ce54040fd83f307ee526c6b18d811aee15f401883a9105e1e8c71c94d901f635a20fdc1fb013a034429d81ed03ea1d7c27d8d930de21b946c381cd083113ee0fd87af08ce54046b180d115b215e41e98d8709f6360c98884b71aee00c431d93f889f71ebc0fd8d8708ce03443b1853b08c613ec26083f10cba360431f854518b913ee24787af03f6165423395011ac6178413f80d115b215e427d83f11aee00c46dc922b0cce524227dc0d10ec614ec32e8d810c7e151464941fb8f5e07ec2334399a7ee4bd20fdcca101a2540435f81fb1b9e00c42bc853f0a820ea4413889727f252142d08dd307a2365a0fdc6bf194203442bc822703f615842af866712360e647478d8b10650e662af857900624fe20fdc6bf194203442bc87590ebe07ec39b86f1073213ec34c8d5e89f70e4c2f082271b722224786882509524b5a1ccc5e104fe089c2bc84fb1d2a3a9c38f892524c507ee2f082270af207ec48d83990bc209fc04185790a6200c46f5859b0b3a16846af84a3075248ac3ed8825105e20a438e871b06e248ec3d188a30ea6097ca6c92610fda23320fdc5e1044e15e4a8087670ec607fc0fd875f0a7a15042b785710cfa19fc1f7801b25620e646f585a10b3e37626f5c3930bc2089c2bc888b112e4bd21ccce8f09f60e64a684dd99b520a849734db980620e4c2f0827f044e223444492630f3e2094a4a852725ad1afe6508db88c77178413f8083006215e429d85310a7a15049158deb07521c7438d86bf104a20bc414923b0f46228c6ec825f292a5364a53860306e2147c29280cb0c7631e49cd93c29b73034437280d12a024eec6dc4deb8bc2089c2bc8393075220944148889114616ec3014db98af23a9c6f78031075209fc2f08829114649847124ca1aa020274068876303fe07b43af947f0de232846f78db914d60914150865f1c4a36fc1288641051e342408a80f712f936e678683f101a21d8c29d865d1de218fc2a28cb49943027406886e50ebe51fc37887590e6e03443b1865f07e207fc29d81ed0a82046c63f8ee31c1a1c7c3208cb88f5f03446c780430f5e15dc2be857b1d424f9c78e47af81a21ebc23395011bd63284000803100523a8468283f11dda091c70f8db904ee03ec324828f0fe1328606884671b1e32841d48ea1195b165c9db4ca1904e225c65083f11dda1ebc2e086491c3d32866c78ca11d42209c44b8cac8f5f14fc2a085a10b3e1eba6c5c5e1247622246ec86750cd60c44716852f1d4d35e628c8cb69ae72d8428c8b5a9ad718541b64d618262056a656c53f0a821b9497a94850b421eba650d3bb1e39323e2be80f727f9204e40988268f5f3ae41e88db88a9317ac1384467813a07b40fa87af08ce361c0e6854895b314fc2a085a10b3e35841e88d788a93364c068853b0ebe1bc437284198832151e560851918bd119e3d784670ebe1bc42a3446788ce1ebc56c85492a120344372853b0a7a3bfc27c8c550a7e14f42728c4a94d71b94730454981a23b6c2a486e50a8d15263af86f08a8f14ec29f8c5f0276314227dc53f0a8216842cf84cd9b4e0f4474044198a7614fc29e8ca1195a139c53544178a7614fc298853d0a8230ec62f8c5918a2106420b85490a8e13f427d84cf099a4af234cc0310afa14ec29e855f0b42167c4fa8699095e12fc1d58c8f192a20ac28b94b68d3300c429f8541296612341d5882b11561a6438f8d6b07a2526c75c4d6ba93636e24fac53f0a8236fc1e88ebc923714fc29e944a88cf3b2c3d780851236034478689f508ce2b62644c5910c31119e0688f0d0af61d7ca848ef30de21b946af83970a7614fc29e85411912132c75783d1291a36bc67c8225009a170c44a889b0efe1e5c23394c500e5322629f8c5093eb12346af8001000a00c40148e9519f25424a468ef31d5e19ac26594c69237246c01380311b2a3a5248dcf0d29663bcc33580d11abe15ec7658085072e14fc3af853d29363c242ef86f109261b946448c8f1236119c26587cf13ea00426afc53f0a82)) (q (ReplayFast.packedGroup 6 0x23622a8c21f0aa11fce11387f290d31df44344a6b889e29aa6d9c53d24190efe1df8db29bef07940f8811a9bdf0da46f5c36d032e0cca6ecc0192639374e2be88c69b9f165c9674dc58106178412f4dbf89560eaa6dcc583075536d69c9826a9b5b1e140b04dab87ca037c2194da9806e057a565c6db1595369e2d285a70ed1368e36082f09b3f162c12c4d9b812202341504d9788e635e26c5cc55136a10fc61a4d798332143a6bbc03b00f9358e3878d629ae7018c1e54d6983de079c0e64d63833211fc2874d5f8bda0fba69dc5e50b0a15d269ac5ad0799349e3b2875d0a7e05d426d8d1580be0802687c23d060533ce6308ced989213b452a4ce9855a0e0494f88cc999f086406b820099830adc15c8b20997f16841194cbd8a82036c1004cb3873a16d494b4ca58412084c1078926990f1b7ca214c7590e2216a521c5330a6e32924fdc9fb029a2b52515cc7514562ea40a48a429457053c0a58a2a98eb27bc549814d155531b6106821113c129c6232851d20d5299e5338a7114ce138c6524b97a93e1992536c62d0ae929ae1f0860903ca07a42888a698eae1f6251fc20b0efa4fb246dc77d11b523be2ff876d0c9d107606684410c3a10723e3c2230a9d1ebe04882708a031d5c39b44fb84324fca1dbc18d076d133e10581b6876f082c0dc42cb8cda0b2a037c06f2a1a0edc7798051099616e420c83b7077e091c29f8cf90306292a1dbc051099e01bc2dc84fb091e132c29d853f03da07d42808ab9039a050425e81fb076e321c27c85451a760fc46a04501899614ec29f853d1896146462644fb899e01bca8683bf03da07d42dc8d4703f606bc0a081cd09f6092c72644fb99e6060c4f844cf80de543402883f90ec614fc2a085b908060ffc32e84cf1dc63bcc7658f090c7e104c2658c74899f133c3b185b90cba0ed429f854109f6132c27c8c3314da3b0a267c53f0a7a133c2658c4a899f1d8c2dc865d0a7614f477d8edf0c7e151465543b78a7e14f4265848f1909054e0938cec80df16e4037841882a307240489412819f19f4245406f94d60efc0378183048a3372037c0510b7229a43d7857d00660eac41787b3104a0efc29d853f0ebe14f42a08a4b149229345238a4f11de0edc5cb806f019e048409381251c6604ec33f8db50ded033e1db839502a2033c3bf820b031a0f5429884cf099633043e3850080df14ec5278541148e14f45268a490a7e292c01983ab105e1e643d9868b0cfa122c67c8121027601bc0a981510d5610fc51f8a54972f050429f853d0a3213040a8867d0242122a534c53b0a7e14f453487af14d633940c18a4b14922934527813b0d56295428b8e9494d7091c1df4925806a492a48dd3a315a1151e6368c93087e273220bc5950d6d0efe028853b0a7e1d7c2dc83bf1b4e10643d78417199e060c5278a491496132c09d8dad096e1bc21dfc5b9083236bc2dc891b00a215f43d783ab104a1e040a088330a7614fc0f681f50a7a151c6258c4d077e1464024804f1572333c0e680c1017e01f22a3c5b9123601442be87af075620ac455882f0f6605041d1853f0a7a132c6d683a1254e151c6cf84c7024a4f4c0a0853b03da07d468a81cd035e2af42738150923700cc20c45478a7e14f42dc83a1254e4c446cf8419297236fa20bc7af028214ec29f81ed03ea1d7c29e85b91b5e105c6d583f91a2a07340d78ab715722af455d84e50a2e151c56187db8d561bc220bc051197a050429f81ed03ea36bc20b8dbf0b261f6c7698d15039a36b40d784cb1571105e3af85b90d161b9437884168fb70fe46d5853f0a7a164c6d78ed31b5a132c27c8c4a8f5f13343d784ab095a3a9a3d7c495091a4c446d682451c9913362468d9880a301442be84cd0aee541a028c05107a3011c9134051997e1234492891b0b721064015853f0a8213341c988d9105e1ecc3ed83d100a216546d781830f5d01462a0853f0fb60f442668393197e1234492891b11b220ac455882f104a16e420c802b00a236ba4fac18302a101464fa87b3023e13342468a6b028232cc29f85310a7a13141d08463254e33a45cb82e3110a4cd40a9869f00a21494a8b47db8fb636a23d7ca6b0f5e054265fc5b90832343c6cc8cbf0999343e2dc8419124a343c48d4d1b8dbe4bd2687c1831491133629f8541099929ae09381251a1e29ac3448b969a1f14fc29e8121024e122c5354ce98a7e14f4335866d14d64a9c5cb47db848a1f6a5cbc53f0a822e5a65fc4b5093e27d49888a6a996714fc2a08cbf07a232f256cc6ab06d920ce56c859f0b42166412288331b5132860a0841898fb20a44518600972f38bc1e88d9e95b316842cf87da94d714fc2a08dad07a23ab2534c5b908311ebe0d792cf0f5d2496a4682471b51246e29f854119d20f4466748338a7e15041e447db8a7e150472383d11b451ebe29f85411a691d9e90b87908e3b1c6430c84010cc51c6e048826e8d7f31a42908c7c8d33349c697463b8a7a150404983ee89f7150477d8edf1d8e3ab431f84131871119e1138579299d10663ac841908ce29a4233841903f613ec34c871b0e3a010c0f692e30d7e0e3c31d471d8ec61d640ff81f503924b3c12282a306da0dac2b38569060e4b7c901802127011c6e6a58d570e3e4eec6ae46bf9e3a3c343928e7c8d334eec34c81ed1aba3c7478687251cfa) (q (ReplayFast.packedGroup 6 0x48362788b6099a32c3459682af05720d34668896f1512479e06c91c3843202fc08a519f8b1642ac39291e6a157162c8558b3ca1c704840ad50aba382424638f91b8928f08c42ca89470b1646624a3c231128e42427b7c757071e4cbc18381e5043e030c9c4832e9527036414e498d8d262c0a4a3c7570e72162c11591e9128e0a0413a898d1ff6439415a82b715260e3c997821f24492a4e5498baf135e0d5c05f8ab295270d741ac8a93017e260a4a3c58b04a23e4411582450ad21d943ab8763150a251c7c090ab055e0ae466890e305323dbc586896f069a0b941708a8920e2459c0cb821924060bdc1004f6f869e0d544af8f6f017e29e2871c33103e20a72668caed069e2bfa4a3c38f265e087c66892251ff603dc4b7894706b6257a668c1e903ca42d43ab829d21ca0cc41478cd115e20d0c57f50ab965a2c0c17282e10d2641c48b38b2b0616480a848c58b237d08c6855823121c6165c13c8283050a19042b3857722da3f54866809104de0a3414b8aeb2121438e2ca90e295f70ab457d50e38c8216e43ab875d0e721bcc5b28b63150a190486bcb0b0d2645da855c595215608c43ab8739071a45d44c682b5174e42c61ac8c16a15708c42ca87570e720e348ba90a3960a2c841a78b3c9f1b0a5c31b4f8199a22c7e7c0834f066e2c7a7c0cb1506862cb27bcc01b00f93dbe93a80d9160604541aa821914f13d0e0f281f102293c4e17b8f05826a0b62668cb0d16020cf41a48b03265e29e25d6c02d009a380c3e9c76700e108c611887d30ace15dc2cb8595048a094477b8285050609e45d68f050b423c4c7b690d31d7a024444a8cd104dd3c4e32485670aee34c45758f47051a1c6a782c6490aee425c8518f411ba6209c44b86e50b8d3bde3248b388fa719243e94d0b80b60f32575c5a115d51f4e2bb87570b2e165412887390fa626345424aeb8b82225444d9217105a48fc1d446478cda049416642319dee08c43238285050609e42bb85970b2a09141288aeb175b3f8c7d78d311e4d2bae32085670aee0fd45758bad1eda46a48d1919f21a61c7c2ef80910c0209bc44f8cd1851a485c7014bad8c82159c2bb8d311ef23dbc7b98f051e8e12bc2ef80910c0209bc44f88a7051a485c416923f07592bae84b8f411e2642646e985df18f9191e77b82310aee1d5c2cb8595048a094439c87d3050226343238ff31f66489c797498d931a0d641a9835d15324cbc5d6498d97ae0d5c1a58aeb265e30ba323c5770b2e09443e9827505021d5c2ca8739045609142b382b50c8e0adc1558cd11a1647548ee90e10e4602443d78f43131a2ebc088838e9e8715ac2b487650ec60b84172916320b20c9c9018131060e0bdc012815b199e26ba685c5670aee489c7ca8f4b1f1a12bc048826f0c6a3d0c68587d69e8732fc02480531a6a3e02668c5670aee42dc7a190a920f642c42578dd3005a024466894f304de42ac02486351a691f4e8d387d31a623dda118d0e30462190454250b380623e3e75f83a8950b1d5c2ca8739150908c67c7823121c542be229863684631d5c2cb8595048a094439c8230a0d7109469a4d318b4234c2118c5670aca10342108637051a470c1188ff31efe47548ee80f703661c8c4b790af151108c62d082311ecb374c3c78e02846315a42bb90d71e5e48347ca8f8d161a12bc1708e731eca2094901921705da08c27c7d0e30eae0ffc39e922b0c822d9439087250b2a091412891d7216641ac7c7522b8eae1cf487185690b2a0914128803f150a0ffc8e19231244e48347ca8b0d05ca0b8479d922b1ec948c68ea91dd0e462c3417282e120b2458c915c13124060c1c596815b057202fc4b75227809a00b46e98825105e485c3cc8e03056201c28e1d0b721621c8c59e50e3a1c646ee3208b38a1c7165c87151ad8b421702871c577234e46ec2ca82510fa6470c7bb85a1095e374c0268825104e53cc90b889721c6380c65f8f7700a646b490fc42524c948367ca87231f1947360428c8ea1af3cbc7ca8f7f1e7600c425a9249035a0b9441787b30f46055400780b0a15f03647fbc21902290b2e09282ca9e27427438f90a29e0b3de438f8f729def159c86b8f1305063bdc7fb920d052e1c6a542cb651e0a2c2c1a7835b1652481c5424f13a1ae3c4c122920d0c822d9439085970b2a09448e690af1f1241ae6e985a120d53c165b28b1b1e0a0cf49978b28a41b15dc85685a10b2e09448e58f871a6300b46e9804d104a20bc41392170f32225c69850e38562170286bc5772366165c12282512342426c7b885a1118e41ae9fb8ebc9fef41ac14182811fed41ae7f3828523653c5e14b826c9e271d5c2ca87389e0b2a14a2a8b649def3bdc141827521c53bde8d9827921ad323e0188c8e9dd315f49fc48ad81c222b2773c2b127613b4e10993849da317b49184ec78b0248aa674c21319d122f62bc88bc9d8700c41d44ebd8af2534a75cc51728793ace3b6943e9d63082ca294ead8a4e4c6a3ddc3430f753a6e2548db89a77169469d4a67a63e299a1dbc519076d054e24d81529d0315f499e4e7d86f249b2739c03107552a462bc8a909cc3160490f4e5d8af2497a72bc3752979391e28c944c9c7313c4a1b4dc585724bf2687c27f1b8905ce0b98d0e89f7114c27d4e338b263b4a717c209275d387e10593ac9bf70e4c96b48d98726) (ReplayFast.packedGroup 6 0x181c7c185e11e9202647688f8b09ee13c42944ff1a46a487c79c82e31ec52bf657e8a049f631a543498a0726ce283a57ec389061a0c1c4a3822b048a259c57e8fb1163b2c744b14fb1851a258c2c5859501ee01ac0368ffd1fe23ec43498e9b104a485c119855d1d8d2bf691a858b0c8a16542cb818320ca41cc82b8693005a3a6c41488a31cc20fd482f496789e21f1c58446438d2a1a4c8489367244d0b9e118822b04a209142ca875d15fa1b7c173864314060abc90d89fe8c870b9c1188595048a09441158afd0dbe159c2b2875d16420abc32192fd023218dc22a84f115f1190e2b585670aca1d5c3b1922b0c6e036c8f042e784621654214824504a208ac57e86df233e190c2cb82e721692586048829c85cf1b7c19a875d061e258415c820f0706206c3fe91bb05ce0afc182817709d2259a8ddc141029a131c8484961998225828cfc75d239a2c0c157921b15d92bf61158251048a162c2ca91bb233e2bf2918c2191ef12bf63ae8b2b055e2bf490dd22b25f946ee3ae86f1168942d650182b912513e461b082da962746ec214c58b046210a48cc8b39162603a42c582511f22091485a804d243615dc668522b8ad61d5c3b180d923c31cdc95351678eca1d8c0e492229627162c1288f91048a42d4026822b0b2a47a490d85690aee1d5c5898ffb01ee257c8b3830d12da1a4c39b896ea2cf47a47c08b450d2a53ca589d1e923c20c1c91a9071243e459c1718b12a43f0b5c16c835f25d92c4e0c18a00928f2c4c5de8635128d47868f487571f022d1491591cd92be0ae4581509192ca0ae45914f79a12233ae0fb8114885310a459c4cbfa52a323e08e898d81b618da46bd30500e110a62c585950b2e08c42bb875d0c9210a4379898d16ce235c1238b051676462c590921f021e0abc8c18fdf22fe467484a805300621a546758cbe91af26345b388d725ae367c2cb8297191d235e2ca898d16ce15a46cf92d70eae235a5b3c21f251926362cb898d1ef20e445b38247239a2cdc2788a04a39b45fc84a8fdf00623ffe2d08ee89a63013c6684b678b2e16542c5898d1b3e3de4946821b03ca0e443ae86f30c9215a42b385650a020dac5b3918b1ffe18dc99e84211a621a4c7b58fdf01ee25ba7ffc757046e0a5c199840d05b249dc01094651da12d9e5438b6716be14948cb4f798b2a162c3ae86f30eae1cdc5a2922716420ae44af86932339323e8bf8f6b219e3f7c0418c8e9a6347747ff8f95239a47825a2cb2b057225b24c6c58b0b2a1d74379803f168a26349468f79116526363ab8737066a0db491381c7131a46725a2c58b0b2a1d74379803f0ad2367c5a2928d03ca071c06180211a620b6411b9445162534c601f92250b2a1d5c199873706d52d163ab925f11af08dc39b829b852e1d5c3b1875d06d20db40cb81c724c20a6a214c2310ace1594128923107124a7c46b9275023204542148636963b0ac457a4b13a71625b24a3c37f066a25b45068b13168a4c6c0b4853906ca0d8454389471639235e186838906fe094412285950b2e0cd42bb85012636235c99e8d310d262bfc158896ea67b2bb4158895e91af0cd41bf85950a024c6c2cb828d0dca235a98dc6fd16cd4a7e1189231061a0e241bf931b061a0e241158251048a16542b385650a024a7c98f8637266b036c229811ca63f0e242ca85970ad615a42b387650eae1d8c54980d9252a1ebc048832304020d7c911920f07ea14442638483264e2c1c5a88693169d4c6e1288245066a1654280929f167a1bf43498b04a46b072491a52ed8042030a918c23104a209142ca85970eba48c48cf92ed25ae4bf654980d9022a0c3c0f3821929ce0c12976c75724be0a3446b92ed0572257c915896ca5db1d5c5818b2b24571a4c91552bd84324ac2918c231045609142ca919f24624af496bcaf5055e2c82953c36906da02d495352bd8ad6159c3ab8763152603643d78091254e4ac639b836ca54f071ca17816f061d48c612882450b2a0cd4918871906da071c94f898d931a257c349896c931b0ae44c686fca53f16542cb85771a63477485b8d311f2949b639b85690ace1d943ab836906da065c0e38cbd016a09bc930cf050665497e92f82b1055e258292fcaf305722572925c501247f02fc1b652318eae48ae39b9227965a470615c896ea33f16542c58f818eba1bc24a3c14901d9235e8ee90b71ffe3e5407b8bac846308c44a388d71f020a0c8cf4f818462251c46b8f80a1af08dc1814f818eae1d742ca858b0e721bcc7c08b6516c647042ca90d69f0316542c5838d0ad61d5c8cf9227165a0abc15c8b0d1f02466c57f896f069a0b941708a892072456ca168131052e099435d8d9ea44f16542c5919f23831c848cd519f8b1645ca46bc59511ad42ae0a68a7ea123159c2b287651e86045465e80d90c6d3dbe3cf87d4816703dc4b140af8166000c0574cd1805a3342617c1a30a252a1602d930291af1d5c39c85690ace15dc2cb858b048a09445428285050609e47f591c1234a427c7ba90d9005a013404887af1ede235c8488c2f05663342848c283212133460388c2ba54a231a46bc283050a3fac2b3827921b21ebc3ab8645056a0adc2ff91b1135e02fc22d83f523722acc615851911ae309a542c7570e7209448558a85233e1c84668519fa15609448cf8cd199a20c349628b67141e))))) (q (q (q (ReplayFast.packedGroup 6 0x232e0c68adf14e91cb60a4818488db1a4c3b687bd0f82230c46a92f90e5a1d24236487f88e65192423c2070a4a387c373887f10fa03dc3da929917c120e646587268f77149470f93011d651b9e2928e1f253606ea236c6410dcd0b9e3b787ba85370f34070829c846308c4173846d053620e45b383910ace165c2ca858b048e211c4d7898b249a260c230498b935e159c5cf8fdb185a456c3ae86f30aee0a3431a8c7f13163ab407d8fdd1fae2bac7d6498b9786262c21f8bd2930718d4137484796ce211a41cc29b08da0b9c118883913051f5e2d180530fae08ca4c1c595048e260c4c6810b02262dec4d7856b08522c4a7f8cc15056a318a589c7650ec614041b68369039a0994589498d9fe2159c2b292c113193fc63ab92bc985b09bc04c84089307162c3ae85950de6260c78b8c2c9fb73f6c142918a90730a6c236883904613de615a82b7134d20e601a856b0ace15942cb85950b16091c4238079021e041c08688390c6e3de40e0808f06ce3e0e0cd86ba9ef315ac2b287650ec608047bc817702de0f3c04984329ef31d5c9364839820e043401a9167021e1d74379856b0eca1d8c54980910d762e7c09b8c630c12130c41c4f17a2b6511437282851fb90a6e23682e704620a6c7bc928d03ce367c78b89ae973b2e7415489e49e2f159c2b287650eba0a5c8c88f169ef3367c2b385650eca1d747f88f7903ce08641b38f83135e464618e950304dd3fc64bb8f83852e26be7f88fdf04ee433a4c1c757056a0adc4c189ad22b61a4c34a8f83135d456e7f0828523393fc614282791f6d0a6e23682e704620a6c2c58d9f16ce4a3410d81e5072215a42b387570eba165401f86f3216a14041b58333243e08dc4d5ccb1056e0aac4bd892b09e225fa4a4c949125605244b8429b88da0b9c14d823092ef26ac15a82b7055625da14dc5951b3e0a6c11b8b7a85372dec53787570e6e0a6a5cfd201231619048c4446d84a211b24c6c98d0235279e5cf82a913cd29be5378ff0997f023c65f50b58f5e0d7c9124c2d93ca0acc6164847a49a00d465f924d0eca1d8c01a88b3108d42be0ca819f06d542461088eb8a0cf2e1c832cb8b09e228625bdcb7b056a0aac5bb505f94a2139c6274f7d83460cca79cd2a500ed3cb663184f118b93ab63ab86950d2627349b389e692c303744b047d18b42380c3e885c0928f1ddc1078946997301346684a6f856e0ad44d24839907229bc2758a5e907313c42778c9288db20e43e3846c885307c4214829c8dfb1bf465c4cb792820aa45124b6d93160aa45b64cb193720aa45c44a71863e0b6a236c8391e5a0b9c2368ff090733cb411885950b2e0b9c2b38565048a08ac82f88391efa0e241868a71215d29de2788c6294e33de408491670ad615a42b387650eae1d8c5498f390f5e02441fa836106461444100920f098e120c5388a76995338e4a1a4a7797a62b8c6498ead196d29c6263906514e227e453b8ead14bd29c62788ae9195232c45388c98a0cb28d42768bc8907308c41738f2d20be3df41c488389efb08c417385951e5a3df482f4b7b98260a9c5c449ab96f626ac153897ca0bf3fc4186905798c631747fec4f114a13fc64dc82b318253e2e23984be9f0b19048e54f83a6ce269a7a4cf631e913cb611882e7045609142c585950b2e3e0c7c283891f1620e422d88390ace159485788391ef204248b382ab056e15ac2b485670eca1d5c3b18a931e721ebc19182650a020fd41008511241e131c2418f2d1f293ec66438c949e5b3ec47968cf29f63294c5608c5918a2311c538c14914e13e565de8bb909e228b27c5c2ab056e3e2a7c9c2c11b453e2e2c585950b2e26143ab89bb1e5a1cdc4de4f2d8bfe1a4c7968f95216e2eb48ee4f859f0608c417382ab056e0ad44d28b77045609142ca875d24353e0e2ca830d04620b9c15a82b7134a3df63ab8f3925613d8e324864520e13d26833864120c93ce610c80bf1ef13cb62ff869323d1398600994f89bf7119c44a4cc187fe047265fc1c10185323e01e92349073159c2b28cbe8faf1f5c41c9270968b00b4763429b8ad20db414d923096271e149f84afd884a01941e64a879982258a4b3c0652605251ea2494770705190e22d92ae88db116c11085670aca4abc64744298646025c9c942e796722c4c214858b0b2a165c118875d05ce1bcc3218391251a2d9c10d822b08da251c4b387571f62466a4b3d19b0d26140490649478c8a4cf431a8461231111b65de8b5f141a2a1c0a4919b22fa40e491a815b02ba3f740908131026612346fd915b23222094336885909ce11b2321c2e708522c4c2c585950b2e08c4321894701d21d5c582919b22fa1a549258fdd1bf620bc3d180af034a4ac24a3c58b0b2a1d743798b3a8c87162c2ca875d0de61d5c5a291cd0c86466a173c4290c8a2c4c2c58595046215a4128822b05ce0e241868307128e3de44b38f931f0a04248b38f3915fa3cb47b182e31cc22802796c7650ec60b6416b831f026a0802730cf8509e2116c5844afd977a28340a482e3150e3d8c1af82d692cf2814128830d045609141c48f790b1616542b38565266a18dc06c8a9322ce1ebc0c18361263e41ca4a3c307061a0e2411582510b1616542cb8757128e2bf47c989671f6228024b3cf7d0ad215dc4b386950d263fc47968dfb105620a443988a31cc2) (ReplayFast.packedGroup 6 0x18ac37e846d14a11bf6685846d86fe04ec315846d138632d49628223066a275c95f93570df9275e315813b08da270c65a8391258a088c31a8c830a7208c457489d713c74b3c128927493af0cd41bf89e511822fa45de86fd02d205241b080ed1809270e4e19357027611b462f49c3855a0adc4dd846d8f8e11b24c9c36117e511b609d862b08da3172403cbf118c22f7461b8371100d24560a4814d153d11b648a935708d9262623c9464922b04ec11889150c6618d43ae890d25e24f9c643491582761c162778c4288db0ab415b813b0c6a11b446093450e09239615b898e88db04ec46087c7055a0adc31a823111ca11b49784705a65e0cd495f87731386264c4c489e30a721b042ff870488db0ab415b861b0eba270c4c9898912aa14e4102814909de530c4e5847509b207bc0f3838f08da4a244eb48f1887a291a09dc231122a18cc31a875d11e24bc4654813b27ce292a685c2ad056e24d248ac4f10c56318c27882ad056a305427886350c6608c43ae891525e2436c6858ca902764e6c62850dba4da08c486d526d89e249b2a48c07b0459436e967927491f300fc91248f791ee0a0c13a90ce91ef433413c917488bf436c7dc42ada9220ab422f82310baa23dc3ae86a50de1117ea4894b711f2117c59b52c7869a4b1aa5ec5d5271152de59894a789da281247bc6270c4a23da47cc8f9055a524457d85d5061a4e263ae86f691ef23dc2ba4b259092207a57ec5ad15f92c76104834d07050ab650282ad16752bee9c48b2091e715bc2b88636855b50fca5382ad26ae2bec47c82312712189c314875d11e64c7427493e716490ab6a53943f11f24d5c2778b2315ee0ab44b24afb963a23e457d935712d5529e3e3943ea5f34f9c98e47c3836e1f0c97c5491963a2ce2a42c67f261951de0cf826e941b1d5c506543fa87e2812a2ac1f70239514e0fb811aa89b117408c54458c2a5112a20c34d164103b61a080eca74711d426c4ead83324a22506c6150e6d23ee47d8ead141923ee9d188fb16954b5e9fc8258963b281447c92d72882517458e54458eae1a9c39b47f788f20f84285479780e21e5c3fb5441a87e4d5c58e543f967613c459b543d807a056aa1bc5e50c313ab67568b5ea86b17bc38d53fd8eae1cea9fcc5a50bad2c0e58182af15d94fde1838b6694db18c45364b1d963a23e647c862b167129ee1ad8a7a950f088ca2d48f991f24d5c54353f3967628142778b30950f2a1c3e388f991f22cda9f6c2370616096247cca05275e18bc319863504621d7447c84ed0aea2cc49f3c47527b3136426a817507994f0e1d0839d09a94ec696781188d130e843448574a75f139c59948c1860e2d6411b88c0a75b004c11649eb966e10f459748fba7463ab450348f987420e7447d84d509ce23e241cc8391402281c0a789eaa74f483c26d53a389de13ac504539b88ea13529c7d38f054e4e029c7cb77055226929c4caf5055a258a9c3c01304854e163099334a70325e41598b7691270b04449535d86c61ce291ac4db246a135299ec09504dd4cd622e866491930f4ca36484786a62322118c8470462184c2c58664a63f200c1784847908e117411853098b2e16548ee53018d5e1402423d301108e08c44b1862b26114c6e49582a712654c264d282a712f14c0642382310c564c0459082ad15e94c0615982a916ed4bf61b0896e908f211c49a88470462174497e89bb0b2a4a6a97ec5d117c213c44db48478462174498088469533052454c4847908e0aa4118862b143208c42e88be1108e0aa43158b87046217445f08847055218ac97e821b28b6419a97ec2310ba2211c315820d05522da454580a702922a645c692fd09e22e2a423c2310ba2211c980c43b0c2619925f0c61308b21992423c8471409201e29c8701058205a44034847846217443098665160a116459b884714fa086ca2d8be0908f08c42e886130cca116459b8847167a13c497e8b3a908f05241ad8846a5fb1aa494d52bd82ee0c12855c4590aa52a661ad86e68f770d5c3dd4a7992c24e4a3ddc6930f75267653c899d153129e60a4814b179126760a68ad2907320e48558a78907305240a58b068e0b186c90392bf133a278c380947b0d2620e2236c6c10ee60cd40c68373133a0d844f1851f08da06da1b9c3730e094ac65ce8b6293bf277c5ae497185560adc4b852a786121bca7c9c4f115a12e667c982a916e22e645b94f93932a267c5ccc1691f252a3645c93d893bf277c1548b9892af255c1548a8ca53f016c219529b8eba0c34379528585560adc4bf497385560adc4b94b1d963a2be615582b712f125ee4bd82b705622be24bdc97b055625a2936d38f137527ee0a489faa4c30794287524b98c613bc622489391260c5a91ac171091148c60f78304a45705a46d1522780e2487e3c98782a437082c1a2935ca41b1444285819d261147863be928510d108c62c88230a39b25dc92f896b15f72bec59451bb96f6467e96b8b38a323280c4ff82af1415459e52882b514813f6e0278fad91ae336a759c4f118293ab62768ea989e22d3a63fc13904010f062d183c0985b28145f0c4f116752f0e44a9217135d2c4e0bb830295bf03f44b14a75871a4a3410d836a94e31d5c1b1873c931b29bc4c649af8b463aa24c6ca871671262e09c8a7093071d9c70148d586aa2322432c8651031)) (q (ReplayFast.packedGroup 6 0x4d7c9b647ad8f5a51b219dc97f06a20cec58b497f94fa0ce455148ed932e23b24bec97d12fe311c2718c5097a71d742d693d912752e6e10b820f149d133e0c68519099d2df66088b7d18252e666548373149d2e463bd8386971f1dec3274b8ba50e40825bec43d1811192e3bd864a96b3060c8154ae9916e4daa553d32128ee4c3253bc1e703ee045a53acabd09e227c24fbc997041e08244fb45038dfe063428f850283b7368c0ed831894cf10fc604480188b2103a3a5c74b10351d16293874481db05240b482c1031603b4915874d1d462002514c1e70a9d289e1a083431565289606680cb171d288e486892a8f870d6c3e141bb829206ea4a6c20f040a2532510c44f0aa5287e3eb90b6943b4624372918c93d327a40124a1b826250f21e0c0530781201601a807c80cf0f1403347058caa20121b9cca90e0a0dca50bc133097d14be92b852f098128561a18aa294274a340f383029423463481982e522e127b622e840891e323c452749e98eca1d8c09a8c7e93c3067c7c149dfa36619048d849db8eea1ddc61449d58b0232e24e3c5811a6126b60308316934311dc26c4997842e082c10889ee93132efc5dc8517176d25fe27784e9187d25f65248a4b09c2294a4bbc5190a4631024acc51d18492516565892a9287161c9fc49418b124fe249ec02105b524ee2d683c8926f079c67549318036004c11e816f00cd24be8bb902b05c6455a448c891155105de0ba8177062d24aea1d9442921b4f0c9d34903866e0d341a78aa69203079ca2a48ed948a081455748eb94ce238e6548fb08e5730443958c5c91271ddc3bd8c6291232afc1578a8a902331141578b8083770d3458e93d7037515ce0988572900b16149fc45738ae651823b5c58119a115ce2b982d8862f1d943ab8763062d1cae1578b868dfb3b4420646e78cfe4b42272c08f011a080223cc05f079911b62f7826e873f025c10043178b66090a0b2d3ad048504ee156816502760c5c1cdc2ab14310c5e0b2831714a10c560f293ee82cb0c5c156813b16f6059418b846d062a4d5c53b8cb485a71304263867d0d65008e01182d326390dce71c8c5e862f059422e8165046208b4967807b0231007e10c80bf003e37dc08d80d503260e7c1cd8406862b05942a886fc854f0d5c1ae8bae82db079ca29416582760ab411882a7062a05b415482ab1286238c4a0931d02ca0dcc2759445127105960b682a7055a0aa415589410462238c98e894302760c544a28317124e05941b9d0ab127d0c5e4a2876b0c5224dc29c83750c36481c9978931066a24b453a870104ba24bc360889282cb0a9c156816d0552250c3b582ab128218a449b85390462238c98e837502760c5430d875d04160c5c4988ae9125e1b0427584e5127224ec4c4847509b224f40b2818d0dfe224218bc52528ae1cac40882850f82486a0b6c13b054e0ab418a8a2712560adc512816d2156288a0b6c23111da0ab449582b7144a4c7418a816d09d6511450e416d8c52286c3ba853911da4c7430d8a29062e27b4903932f142a0cd45088a750e02284c0b686c1143e0dcc6b18a20862f08543148a1b087e0334476931d0eae186c1ae80a71c3e1b9c43d887d108a4a6420d83b71d620f4c51081870a2611e4508814f14390c5698d82a90566285a153c13b08da0a9c48092b1215608c418a813b054e24041568805055211b495888eb263a27a431489c70c3631b44f0876f12062564903932f13420cd45de8a750e0209744cb816d02d20b044ea83171ac620444ed81911cad240e18a813b054e24041568805055227a44f0846d2562240c27689ce92070ab415489e10c52500c481472b86ba515c902872a92070ab41ae82310552278463688eb263a387c43d880928ae26844c48bbd13b62a641428eb8900b04ec23682a712024ac4855813b20cd0a9e156880505520a9c4d24805a7020ab218ac805055a04ec18a9380900b0ab409d8315100a25dc15482a709e226a4405c4590a992016402897f05662df2402c2a9054e26b218ac46d02760c54958880510162e6c1188903263a13b4a228b9090170c5415682a91375201609d846d062a42ac9584315a57e11b409d82ad0dfa4b141c8833506c242ac5b68957060e08140a48b99100a20043e0880b121a0aa44cf899504ba062c1608314921b2dcc4be818b014e06d2480c6fd21560ab448082a908da26e2480c46d027608c45c486270c521d7448684e912024be45c1490d89de2e0237ec4f10dfa08c431386290eba13bc64393d9121a310c23a931c924306340f1480794c609ba37ec807257e0ab437e846d0276248495b833506c213c45718bd317fe4fdc12e818b17ca0b0491594510629248627889de900f2d6437e84f117164adc11893f71242481c5dc8c610c52186c3b5880692430dac6308bb9066a2af43ab820502921f0c5f483a1073e30bc4904be9a63a1c144c48c548f871bfc28f818d0f852e2e15682a9136d29d61838ae914e92d662368f2c95d31d7418382d113cb4a340f383008dfb04ec37e49e39bb208b24ebc21b16b111b609d82ad055611b45c549c38bde09b2236c9c302764d5c23649c382760ab415586fd89e22e1a236caf9055904ee09d93570df904ee236813b0c563172236c2ad056a11b409d86fd26ae304237ec2ad08da18ac537446d846211b44f18b6688db) (q (ReplayFast.packedGroup 6 0x12d424e8d89146e3bd277ec5390a660e94413884f088a191470b485f8a6a14cc42f4d91893a364272fc58b0b223c426c8c3ab269211a629a85370cd611a263ac5390a66111ca1583a4913714d429b866b0932226c63a8468913714d4299871f093214a242fc71f0a51215e29b85330306125427a846b10b2217a001c0031cbd00ee04680930fb1000e001803a90ab14e429a85df07ad00ee77e94c51e29000e00182451b79000e77e8f1510aa226c42b87990006364401d8d070056531c752804d0b4201c445e80f9297d3bf60018d910076341c01585390a6609347118dbd01fa013422380710f32215a01dd4c9299a215444d94c71d4a00ec0018d911dfa3c6c31f85790b8216841258dbc877314e429b83b8a99b5314a64c2571e29531e0018d910a6e14cc25588231056218c27a81831cbe094468354c3810a0f62871c1af0a5511ae29a8537024e11aa77ec5390a6a14cc2c78403242a356c1fb848d1e163b640d780850a5623fe1ec8005906221b2001cefd1e36000c75280051db2530c42685390a66111c20188ff1ab53bf60018ea5298e3c542c480051db2011490a85390a6a177c1eb884110ba530c43680450a6e14cc24684b91e163bf4295846b034a438aa63c0031d4a001476c94c3109a531629c8533088a192471154c38a7214d441883d707b2177c04294bf9e36100c6ad40058a7214cc00283e108e230da989c781290d48ce29c8e3f8a6630da238c43b0a99001621d854d000a3c2c0018ea50a6a14cc6458045091e3bf4a879312800b000c75284b9000a5194225c5350a6610ec2a68c54800b000c75284b91dfa12342388f1b0a7214cc1fc8d5b000a38fc47f844a9c7f191471148ff81f6388a002c84d10b20012428c04f077511c600183f71d49001629a853708d611a409581210cce0b6c71f40038a7214d429b8533008623fc6ad94bf1e2a15f44288d071c461924222884d109e1e044188859104e0ea4001800524660f6475d8ed9073a016c0498025026604c477e8e3f0cea11c2a5fc25510a2341a47fc8511a0e00c429c85331c4603ec223884f04aa209c47f8f1490a300b429c8533297e2144038804d1b7a111c42788271ba6092478a48518a7214cc3ca8851088d52fe07e8e2287bb177c1ee54b7805201c28f0c21723c151de35186a914d9517e1bd86d10ed11af635e875d05e608bc15145b580ca16d22e7c5cf0b9215d2a2bc6cf0de547ce8f982428b6b16d41e654558d262ceaa29c6d709b52f9e1928be6a88718ac9179443053d514634286810ed1511636987690d0a1372a1ec62b287a507aa21c0dd04e150f61298390a8771134a15c8511051507e22c86628cf319ec33c8768a81b081c1ae80a70371500e2ca86b88fef1c3c3fb53ef8e1a0cca9ebc15702b24caa9a5c0d326954f2e1aa84cea74f16142eb53a38d9a1b2c2ba539d8c3e23329c8d32d0d961a8c379464f8c3a1104327537f84264dfa9c0c6cf0de14dfea2f8102a6d70ae45c8535f8c52198a269c6a30de101de2698063079d01d636784da800301dc0008074a6b3160c442866d0f6148d62b2856927b248d4244801d07994d4e8a784a322594c9e2f483eea63716c43b453179b4e175a7bcd4791ef14c26883910b0e3e443297cc44f2849033e26380cf098147b610983849ef3305c19b8bf69b6309748f642938a720dd43118db10525307ea2f8100963315bc35b405f80be10c24e6c67d0905269e891913f0962407a19fc33f183e0ae41598b4c867f27344d34339867e0ce4583833716310ce61a5833917450cfe591833f175127364e682b512c9307e5918f79183d428e85190b1a1622e9c1a98bbea1630d2c85852cb8ade11e2892c4b1224934762b2856d0c312c7e220947480bf0f3c02f87d8961b2c7c5808d1d16194ac68939147093e408a465c20706ba029c46552a98bce1862943c7570cbd49b63ab91eb0cbd486e8fa9112a40b173c2e49296a3db4efca3688490fd547ae2e585d1252d01be03780d09f5b013c32085791f5946ce94681e9245d464e0d781b3202d2ab62918515155936fe0158dbea31b15f476151818b023b0a2d7c5ef0b5d2536106894ca2f71b4c9d149db8ee6276a8bbc5912611455e31193909d3700b474d50db8e164dea589c6db16254326389942aa16f0d8c9bf4d0184523402855d41f281941b6a0f939ca0cf317462b8519157d3ec6110860898db31b425484ab205118de2d286369f1b47ac99384ab092241b260dcc1d1556146460d4f83a5f6101a3dbc7b707013ce60f7850e9d6314a4628c87110512e2e6288b8b262d3a8e1048b8e9c73088422a92a89bb3036408a464b8c962e426d1c77926a6193a5c7cb8f172116be2d78f8c93d727ac59c4d319642236c59b48b78b5a109431b464b916e192a685cb8f26d533ae25783aa91e323c45284b8f916e2e3a65ac08b2999327e0929358990f014c9654c83851e2eb263fd02d207a127481a44a1894212d424f919289434604250917a98db44b4256901898a34c5c25084b5224930fe6228c31087a310a617c901062a047465e847889c731342718a4e98531de464f4c25852e11b2602c42b25212ffe463802d1e712fae027804d21092fa62f0827f01064f2c0564345a97649c219dc33b15522c841a28bea97cb42f413f911a93ef09ec8f690c891db27dc476497f8ef6) (ReplayFast.packedGroup 6 0xdf40c0826d0ae20dec135802105ba38ac1ea8e9d1b3a34ac14292fb1d060e5c2ec8009044a1d9474b865f0b4236ec2bc8b1116360b2444f47b99bfa0f5474e81811b3a34ac14281fd03d60df41bb87b90c82497c74b825702291ee61bb8dfd07aa3a740c08d9d1a560a143b2949716510cf61be8dfd07aa3a740c08d9d1a560a141bd8aef06f209b42b8826b00420b7471587ff15e106061ea8e9d1bfa372c0c08279067a398c1bd837d15de0de457887b91c561ffe1608aec8f731d6c1bc837719f6527219ec37d06f22bc41bb8af30eb60cd419e831315fe38ac67d873887ab37f41bc837d06ee0f546888dcb030209d45798af1066e2bb2298c021002a056a1eace6306f207ac0f98377293653b41b3418180120a3c6e541278f0a36a2037c20f042624fa029d1931f3206c47e240518302222c20c802b0ffe01a409380d11066014421d876303fe07b429e85411c26198c08e864901fa271447388e900e227643c887990efe20bc44e83d51ba63af46a88eca80a33b8c037888b0832014474a848d0952127c0298f0c80df01bc0c0ccf904a2394a037cee300a23a5444580d10afa106401983a9104a049c1c987ff00de3b2ca8083f51bc2352c044c22701061dfa037c7ff1dc6014474a888b01a215f420c80330752209c44b8825242e049c4198393198614c44fa806f044a519c119877f19a217040bd81810196021404482b10f7127d641787b300a23a5444584190066049c4fa888b08321ffc417879900a23a540198c87029201ca643cf0d197620ac455888b08323aac068488b84a6394a1a2c58b276d014e9888ef280a30ffc1f883fd1a963b2c7848397010a177c02880d100a600a41a24053808e365470b8eaf11163c34a8684bd1de6361c0938053049236ba445ce171d5e15fc65d82491b5e08942d186751116049c9148d872a123bcc3e7c4cb24e10d1612a8cf880a30ff478483f11d96177c1ff8d4b010a0e5c2dc88330af21064093802f00a233e4a468eaf068a3c3465d8675048e36ba33ac225190d0d16a468eaf0b721064093950d00de3bcc029c22500a6132c1a2405187fe352c2dc8419005e049c1fe8f090af220cc1f88ecb0bbe02141cb853f0a7a15043ff8e5f1d5e014411283c907961e0c008856f003a48743e7848b046a3bcc176867505b238d272fc3ff1a9616e420c802f07fa3c2470980f71f59385e29f854114c935c620186609adb4fec4634d519d2a0fdc78447ff8a7e1504026804f1aa1049e09381250ffd32ee336866b0fff38d4a758ef28e031d8c32f83fd0cc511be335846e83b70b04380869303b61fec17441db8ffe20240ed4c2383ce4a325e6c6ad0d4a15d25d5c37d0c661da256dd31d0cc529962d483c8800710ec2a6800288ff068423f4a439ce239942588d708007000c919449d843e0e2a001c4712986127423880030a6610ec1f0924108e6310a48fc3e124d1127623894cc87d71c3c2ba83eb0a2110be0f4928c800710ec2a68002873b19ec33e8d78800710bc36f848d00061ad41ce8003087614d42998537193a1c2c24683e1241a19f4920444b83461c5c197442f885e0e7429b853314ca0e742178a430a6a14cc29b8c9d0006112c56d8bcd029a12746538db329c232ec48f449d8e3214dc2178533073a000c5218bcd029a112c56d8535193a123424e86b90cf64e5a24ec0030a6e14cc21d85930b1a161c24e8ca317563a7c6c694e11df2125c7834bab8c8a18fc70b444b8a6e14cc5e685370a66112c611837702960694246868b0e9a077c0ec874702ba247c653835b0e89247e29b8533123e14d464e85310e1651dc5d5444b8296069429b8533123e14d464e848d0e9a14c40ef81d90e8e0dfc2258ca70e1651dc0ae8cbb175735b4375876888971a2c3a2835b06aa2eaa217ca6b1cbe0e761ce85350a66315422581e9087618221cec42f089607c49bb81fd0a62000c33c848d073a1654358439d885e10ec1f0843107860e7422581fd0a62000c33c86cf0ed21c4c53484050b1a15d2217c44b03ee1d7421784da8e8b149ca0a874494d3164c2ba444b889610eca6494c7000610ec534867d0eba4f0c53654c78b2a000a534c75d298e13642158512800710ec2a6800288ff067401240038a7214cc0018c36874311fc36993d88007112c001843b14d20e84a66847f14da533c1e1870f0aea0fac93454cf94da10c421b83eb03ee514c2ba54cd8a6e14cc6264a6988960f8421d92410895144e0f781f714d2144aa64c3e10fb1531e26b84d503ee1d7421b53a1a7420e0a26ec43108661d740fb84dca82310c4219875728214906285850d0eae4902a62c1e90c111c3e38787130ae936462c18d90a98714d42998c54a97f18a49fc52ad808a12e490a4efd807e030a77ac1af10823a66439852a8083010490a4cfd90760ea21efc5390a6a022c2f183de868f14dc2998bfb16a60d1c6534853a93635d2002c855000a217a41ec84f1079127629c85370a664ab463940038b2e1274001858b1d31000e24e88530005286e0e48a1a90a73a4c42985911d3d214e29c85330c7e11144298873094a217a24ec003093a15dc67e4e5f8a6a14dc6254d8990560e9267ec5370a6612a437283a510c213ca63ac5390a6a530a24ec003093a162c2bb8cfd1e0612bc63a80fd1c2d127600185771cbe162c01c8efd091a)))) (q (q (ReplayFast.packedGroup 6 0x2e41f484069a2b018c68a48cb8a3e232a9b7c77926dd543615a8d0aaa17029ca84c2b31da5541e9e681ccaa0702642fa826ea9f3038c01254ed86a24d8aa74c4d515961b4c16c47dd84ee1f7468754e78cbe538e3ae86f2a8ef153c0f380f0808b011409984b902bd171e2d58587248619e42f985748b8b171c2aa85c49a7b00ac69e531b8b5a4c6a51ac19920da0f8406084068033006451a4f0980323c2274ac0191d293c3600c8f0c901f00644074d878032361a473c01911cd2f3600c8bcc94d3006453443eb80320faa387c0190e1d0f5600c83d488ff006423f4adb80322b6a936c01924d94f5e00c93d6a79f00649e753cd80324f328f5c01923d5481600c9204a72300649c853a380324e8aa30c01928ed173e00c85ce93d300644f449e1803227829e8c01927a124c600c893094db00645364d3b803234ea9f8c01928c1064e00c8192a503006494052f180324bc2120c01904814cb600c93f0a567006499651ef803247ba950c01925654a5e00c92a083ab00640ea528580324a5a0b7c01902dd483e00c920e8d77006435d4025803200922bac0190ae92a1640d8817100620245424b9da50a2e72a70c019248617cc5e646058e3e18123f0c0310fc20eaa680c1250cda3402a69c7570cc5124e2528492a483187c920490386fe240aa68c031074d2bce1aa8af2874315bc1d053e78d964f9a40ec62b103933ee2c18cfa80df085c037536b84264daa269c6cb09a5097e316825e9aff000c6bf4e0b8006382a744c0031d1133be0018cee9dc3000c7704ddb8006376a69fc0031a7d3bae0018eea9d83000c7604edd80063b72777c0031ddd4cae00c932a81db0d0407641bb841e06ea9f3c56f27cd2a661028a98a99f185440052c784124b1a300c5810c014ae60c892b8a22b445424b910e9dcf036c3ec47c58ef23b9a2a5c7c50a955336186838ca9974fbc1b354c7819a4dfa751c61d1d4531fe1098c7ea9534a6440c8380a93b10ec20542fd98460bf2a4bc76d0bfe1c9a542ca8505e1523631782a498fb157463e542b8cae19e2a10cc61157a147c62a518f8962127c8c753c580664f12a0acb1120454fee36685b6a78b532c1d551cf9772236c5d346758b4619d2249c4a90926473a8e8c4a50946123c8e853298a3a149c2918cae80a7014c99453c39fce46bc0d79044a6d3082c104820713514d466528380a67f1dec9a84ee7842a110c773533b88721182993c5d50de5354e1b7818d1aa54c7e10c933e985700b4615531d8eaa1cea90fd21f00e54c4e15c8b8ea5a70acc9ea52bd8afa3a042cf92f2a51f04ec32f480da63e203224ac495239d31fe30e8c7ea0a7123c82952698ee24dfa920c77b055e1942914d4a923d94876104818d036d353615980a71a99289e0cb832a9207289c48147b98da21ee290cd313104948362c088c6a3d3160413f860324a6231a615cc2b00e546a63aa86f4a327100408e46218436516a2b5ce1f05ce188200cc56b003208b2827c1ef03ce073a823c0e524313efea4f81d29f5b508493f4f85a086412427c904686130c24368830103ce4a3a786c5650ade17241ea4ba59d662902513c355144d240e5138903174934d68a18d3505453c262c68a349de750ac2244ee3a8a21222546d4fd0609235629288d506aa2a3440c4ecb8bca179c3b44dd19ba20e3a75fc58d1d5f19f435c4a35a5e215d42f582a093f326744fc814f1469142628484069d5717942f587e49d3b159ca714e9797ce1da24d0c6cf1341097e06f825e9d2b1a8c35485749d073a0c3248f849d07472432291d89ccb399481f84a9209d399625584ad2351277e8fa89de9cc74f4c2634e5fa0b6129482a4e538bb209ba721c26f04d617cc1974e35874a168475f4e2ba7761be270bc6cf09b1384e151922f1bfb08c4a1b43ed8bd60fb26f0c1f7054537460f482a29a6f00cc1d442cd8cda0b32575c57d15d5155e2be85a11f1d09861898d3704c10fb62a4826d012a0a8a12fc3ed0fb102b607d8031010602b43cd87a3247620bc12f85570751372e01984b1267536be8a284a9224536a606c82a29b2b17ac3d74d87979a4e026a8c615266d27de19a8fb91f7e27da6a5c2ad0cbd34ae36d92bc87330e646e947dd8fba1fbc15d4aa1883e16d2490c56f0ad2175a19ec28f0679207611b82a28c9f46f425a91a288370334104836f0a724dac518881f12422074458881f10921eac15c877b0426193c30e80cd0af2106c08085df014e027c303922107b92a6e9b480fe86930abc5c741b983160d240dc46b3a5a61aca513ca9b1206289c5504cfb895e39ca67cc28f1c05333629f93c49987086405f8ccc997724ac8bd8b98990f12340ae8c6c98ff0ae42208d0a88f70b9c5de419d833a11ec2864b1f8f0a057a58dd0bb21ce0c4c87d41d78432073a082c58d045903fe07f81d702092c4625384a520512bce3b8818d0a3e3532578c0cd163d2bbe31484510cc52a163a4831893eb0aa4065810093b316d456549c58afa53ca1a1c5650ade1ae20edc34303b50e7e1358095073d24fe36886f68f4b081c3d244a1894231fa474c7550601239e2e685d30ae91f863f080aa913b101c993840e911716042be858323d11ffe2b685670bad1ee62ea830b0ded0f5698e865e867b374411942dd883e2a12164c0f7015906067218253067a37f43dc82af06f2) (ReplayFast.packedGroup 6 0x3a43c4857929e638043208c650e3e3a9a3c4cf1d1d4215eca7941fb84a61d8c128853d1942106435983bf044a1c04015863b0802197c0fd471d85c64d6231dd49f0ec6198c0ff81ed023a14ec2a084052a0218ec2ec94731de23a2c7068eed1bba1c7c5634701994204ac26294eb01a220cc20c848d0ec634246728cd90af60e4c0198e81118a0b8c33688251056332c3c48889115634142ec869f0b221c72359c0d103fe14ec0f685410e021acc4aa83ff29ad25560ff853b03da150408e947319e11ace3ac81ff0a7607b42a086b307fe100c08e873728e63bc47068eed0e3e190463246b383fe14ec0f681f50a82073408a846128e6350470681af01ee253a29ec253083232841df80d104a207fc29d81ed03ea14f42a093d3039a045454086b30e021184a3989fd030633c2359c1ed03fe4f4c08a8595025612344aa8ce51d02209c44b8ce51066346c359495583ea07b40e6812b091a254c0c1946692a714ec29e8e011a5e06bc07b895b12a6145c4aa4ad588c2103a563c2791d8d2a0609586ab13a314ec29f892a939b165433f891d85b2167600b822c89c351cc706448389ce314a095c59d09061384095853b0a7e247420c814915a2139c56644e1825613840ae891d04aa14ec29f88eb0dde35bc0c18cdc923b167409594e48d7f013469e461d992631aa2cec48f09c24c44095859d1d1e12c40ae8d828b3b13849888593094e51f46c144e18eb213842ce873689c304ac30e84e12a09187629d853d2652187428a851b15cd187629e853b26522b842908adc8b3b04ac29d853d0b3a187435f891d2652148c30a8caa923b14f455d46bf8a2a146c28e8ae70c2a2b8a30ec59d0a7614f430e851d0a46315230ec59d0c3a04ac29d86bf087a2af235fc53b0a7a15045648515158d187648e861d296612946c98ef109621afa48ec499092e3bc435fc3fd1d4d187677f8edf095e0ff4747459d8bf204ac3ac853b03da14f42a084e12a0a1cec30a83350b3a2b445628ad314fe10f430e950d1836516c5248f9315a9167654085190a7a14fc64284e714b51386095853b0a7a13849bc8ad089c314ec29e85250a3e322a241c12b0a7614f45e38bc50a322a5a095c12b29be120c76d8b470ec61d6472594f504a61cdc76b80d11c0e197c38f86411935120e0fa81ed2a620734060863b06cb159c116412b83ea07b4a9881cd27a607d40f69531039a030429f853d09c2120c5a381f503da54c40e680bf013a04ac3b187590a7a1504a7a92cf0e6e162c35f836509f231a44e48c91042a1dbc4e6865f19190d960fa81ed2a620734967858b01a220cc2bb875929ea1cdc6e78b47072e0d9405f812b1dfe3bec747871f0bbe492448e8bcb13a2209c41687cd1c1e225c34782b70b7d120e5a383d303ea07b4a9881cd0eb214ec29e8c8b09f2537c2418eff29ea167439b871f192d120e29f853d1802120a5a3c4a706c927767d68380939b033430e85ff25750d960fa81ed2a6207349e99531139a360c1b281f503da073405f87590a7614f42a08d9313ba35f427c8c8b18d2272421f8d810802363c39b951093bb54c46c9836503ea07b40e680bf0eb214ec1fd83f51b1e1cdc6c0871f0d7e325a4e6c1f503da54c40e680c10a7e14f4270c48308cb15a41164365aa6214fc29e848f1b0627342528d9283f714ec2a08460825707ec4ee8b490a362d1c09583350eb214ec0f681f50a82073404e80bf12d22d0c5b0846506ca2c9c5788b5d0c2a1cdc98884a71b0507ee5a389dd025605040e494b308ca351c0fd8e4d0a7614fc5a984e116be1bbc2528efe96932d1c29d853d16ad2d1e4ee85150a7a2cd24eec53b169614fc5a384e7140d04ae29e953513ba04ac5ad8b510a2e2d225adc5210a2a2d6a095c1f503da07440e780c12a6a329c4ee812b1c52148428a81ed0a7a2f441a5838f184d38a60fa81ed03a2073c0609535194e27740958e290a2e2f2c1a5838f184138a629e8c9106b22f12095d4b31cde39b41ff83f50802399c7358e7b092e13e4a89812b27ca38a24eecca703ea07b40e8853b0a7a54dc23289dd1cda0ffc1fa8e672a6639aa232c53b0a7e14f45a98b5708ca2d2a4eed5352a6e277429d83592a72146c5e355398a7614f45e75537994e54d40f681f5039e52cc0e8853b1cde3b7ca9d83ff07ea1004747859d0e4a325c25793bb1dfd329ea9a81ed03ea073ca5994690a761afc6538e6f2a7654e45a59537192d54ee29d853d16ae32bc1ac8bceaa7314ec28d8c60994f54d40fa94690d7e14ec6538c42aa6f0d645e34ca78d7e277429d853d0a82146c6c549dd8a7614fc29e8ca7195e119464b46bf8a821afc28a851718de10fc4e846bf8a7a15044ee843f0d7d27764e4852113b954d60f681f5039e1d649dd873aaa6713e424b8c8a9a170abc6855531a76e162c650550d842e5432836c6ab263128d60cc906d076228d2a97c60d0c2615d2a96c60f0c2e4e8a649c43f0882324aa95c37728a154a661984e7148d549e0e39224917700cc1d342618cda15fc39085e10d3e22ec91d811f04c11e262c184af0e3e1e241d654e9a9d205c426b55258df60cca3e5c0a70f95548e36786f4aa3b485c44b823505da5472a90c207014e1efa82ad1f120a9547e10a8100aa3b52242e1540da5325032a8dc5870d7154666a186f10b9e545e2c28618aa1f)) (q (ReplayFast.packedGroup 6 0x3d1a7c7d0d304f2469a790c2a3101e07dc04a938304e139ee7a08f211cf639ba7a0cf77050a3c9a790c9830aaa00a47f14e6f9fd6235c7f14e4b84ea0a047d48fbd1e42235c7dd4e0d9c1a4c323f0cf411f5e427c8029097213a426407b857d096206bc04287e08d3f39bc725869f13053b8e7718fe6930701342aa807113064692725cf751eda392c7b84e6f9e823ebc84d909f1cde425a4aac28305023cbc7fd8fb31fe6235e4aa82ab11ad3c7683c827921413c267d782852141023e04780c28d3f3b8c34f4effa0f209dc7d74efb8c663a3a778cf4704ee3c9a776c6d10de53b8e07d80f71ee13b7e2c88cfe9db7197c118813b13c61a8ca714e7b850a03dc7bb469f81fa3f9a333c2811d1e16447578fdd1e4a3f5c7cd829519fe15f446380191cf61c6441586671fc222ac25a82e50d3d3afe75f828305023f7a76bce2d0c313abe757827505023eda5accb591ed13b2e11780090d060bec64685749d7f3f5414291749d5f3f5413b90cc9d4f3da48b9916d205615f48c794f29d4308bc004820102de300274bc231259d36fe3be81ba95af160477988c6839f07c40f481ce854f1d54379424184820a9c554424186a60d4456141799b7e0d4c1a88ad680bb03641be80bb032e42dc525824100ba483c0bc4dbf98420d74555400d8956060c6df93c5105e00343cc8d3c80c3024403094128003060c41192a500013a3e3ae823102761794a1b8e950de53a2e0198e069c27384c1518757027618cc74a873a9cfb26f415b8c649cf70df433c8f089c9b16142f58e4c9cdf15f407b86491d862ffc4138897109e1714278844c92ab235c15b8bac80c302444aa81c300c22742736d2f7131939ae60582b31365399e02680709bd7184464b872f1bd5350674d86e51a82209a726c6191c770df414b85ab1c75392e3248aea9c77175c716d3a312a537461c6830d02763742707ce0f08c138a62cf8e069c4b51cc707d2c51319383617c8d6e8aab013401680710f221e6490b882f046615544634e078afa3e3a46bc04d0b4200b42be88d69c0315941214df38afa42ca46bc7d10b820aa446b4059809a168402c4dad8caa36b23dcc5d525ba1ee42d982429bd716cc2ba4ddd8dee1be42c693a29b5b172c2c2895b0ae9252e38f87252239015602a929e925b164c25b8eae924f36b44a5892d029e249a4a5c14b029a252a6d6c939130e05244a84d8f9fda5362585d037205e363c8184b0396062c2a6c1c43b1b05364e6c9896288ff11fc2874da78e1e142a0bcc13502f1364e597843f166d363e209843b1b1d26c620989b09b1f15142a68c369b0717542a694728c0b19143024d8190c613ca6bec7610de935c6010880e9adf1a0c16c4bd98be20fba4c7c98f087e2f62533ca67134935764de8c3d087e3182446c70f0a21158e92b93712961003e2bf85df072e13e4335888d0ac620fc42e800e9aaf0fa42864d4797762ec421e8bb8833f149428b8aba8337067c0cd80249a83225c2e242c980520b223d6c7ad1c3d34be2ea9336865b37ac1964d1f81be03542304d1b8432292a68ac30d0baa4c9c94d86cd0d9654bca374409a62a17ac2044d0984ca067c9d482a09a0b0c7492b4cf1a6560a9202ec06100ba0802095c02d025533962588e8099bb15ec90942cb85c60b2a442c4b5110a4b246dc4cd98e1a0d8439d4ccf812e0802665c6d1254d1cb6104872c994f12ec75f405180a254aa650c0511a29171e02885c69937014498d4c9780a250aa649c05129c132360288eca990b01447714c6980a23a5a58fc051163d0e7e028839e975701445d5412780a2049a613c0512889306e028931689cb01442724c0d80a2514233cc0510cf1300602891f296b70144a2f4b4980a236b25a3c051199d2b8e0288da6958f014473e468380a21a0a540c0512845292e028942e93a30144940413780a204da4aec0512659256e02893c080af014402b495580a248da467c051119d16ce02885b292a70144950483780a2490a419c051248d1f3e028927c8f130144911478580a21e123b4c0510ed1080602882008ec708241a694a9258d1d7e9d186f48eb301440de92228e03014468a83cc8d670144397860f0b6615d234cd50326e118ee2ae83da8a830d548f044e3912e336a26fc4e309be13b4525453f981a139c520446f8b0611ba19ec397044a022c19e453d8e36159c967453b8b1a07d2270c0f712b9132e9528d3c81a3004ca04405181a201420f6c4cb149503460f680d10a7614fc3af86f7125511be171933083ff132c3e78837290507b60f685d513a107b612481ff0ec60a8c0f680d1251a1d7c12a89d10dea13848e6846e89c307fc0f693d3022911be29d854108c2138220cc0bf23990f761ff8d70877f31842418a5483f715144db40d1848a03420fac5eb0e6a1862095c0f91ad9003e1ee800f08dd0346095848d03fe07b4129825101a20efc6508419044a14f43598701009a07ec08a81f51d4e38946ae857d01ee53ca0fac0d10832328409584c529d607d40f681cd0c761d6434c81af0f12380471680f705c6252a3c4c57b02561234a7988c501ee37ca3accea11aae231471d463b906604ac24687590bf21cdc4a98e81104e225c75e8e251be6231468f41fb84a6106412883bf044a14f465087630d661c04015804d0256034424687590c76100439b865f03f6) (q (ReplayFast.packedGroup 6 0x3a9c142918322fe3dac271919898d31f848ad4a1f87a23abc47b837d04ea0914186813b1b5223e450f867925a20d844f64a1f9d5e09d41be830d0276091415180dd18d22f9c6d488f9115a450c12883d1118223dc1468f09050a383c2aa88d700864edc6b885650ad20d8436e87e10992287a46bceff1df63cec46b90589e133abc13a837d061a04ec12282a301ba31a46d488f9115a09441e888c111ee3c242aa8ef19de23bfa784c27502760a8c06e8be703ee450c1be92df276e04cc2b285690dba383c26b443d937e10f44e54e8b9e7a417482d8e8b20e53bee7d2828520e135c61168567046235c41384ef19e3e3e7c46b8fa49bc34fb436a813b1bc20c12757ca6f04ea03641418ef11d5e0d8c7fb89b5936a4b3a757cef101b20a0c47b837d04ea0d9c13383251df6010c01f822b1e12096411d82970aea38b433c8eae9e13036447b8245054604ec6e885009dff3e5c14290069df73bc447b822d0b2a09d41b383250e6d3bc606c8ef1050700e4123828304593bc606c82751d7f470c1b64eaf9e2e294c755ceab050a3d02755d2eb1e493a9e7eb8fdd1e4a3f64745c88b09c539f67cd8285207523de13a88f71cda39bc77d8e7b885e0a82736c59114c639b2737c245061a04ec14f4e6d9dbe0d842a44277a02209dc7d24e4b9f3e09dc8074e259fc209dc8684e13895612b425391d69c1b3e6c13b900a91ef23dc7068efb0fca2632706c8f7048a2a4c4c648f78b220f4413a93df29363b7c0fa8e0d1df6096411d88f70cce13144c6935717313836706898c9c1f326c1e64e0d848a09d42c881f51b523e0409d46d58db21b542ba45558aaa37540a48abf056e253a50fca1f23bd375649a82b714a11f863f085550d2639f24ccc35f257e23963f088e50aaa39f40ed8bf3056e2662271c04f11b253cc41382b709c537463758bab1d2917c62f887689b5b1a8c1b649eda5f610324dac5670f5d26763758768930712d425991d492b70fb414f49558bd615d215acc11056a3172472c8e517bd23de1be85eb052e3b5a3f0c9bb056e318a3e8c389215e09940e6836a86470c8c04b85488d3f0c8c100466786fa183c30b8c0d0ae914fe29f8c108aab2eec15b898488bf26744fc8a4888af1ccc3b4428384620a8a140c9bd136e3ae44da427585060a0413a845f2a060f4422b82530aaa0e344f6938e8aab09d4141845f0502115c2c5822d002a09bc2b6846d04a62dec2eb849d0fa1115e14082750506117ca8183d108ae00e4128822d0ace09bc2aa938f13da2dea2aac49d2499115e140828308ae09142aa8665071a11749c7455588ae0914140855488af0a0c13a83d11cdd0a0e14182530b2208b401c828104ea155432d838d02324e3a141c2810b2208b400a9417007209d41e882831fbe3bc47de88d71dfe09143338639071a4e3c074811908ae3ebc7dd4667850609d41408591045a0054a0b83d11fbe3ef401c8ef111ae3bfc1228555871a2dea141c2810b2208b400a9417007209d41e88e4b048a3aba140c27505060a041298ebe85030a0c13a8ebf05060a04146827507a209141288e7b1e110a0e2c8822d002a155412489550aaa092414186668d1311441e6455584ea0a0c75782750b2208b400a80390506096411d85550c5618e4140837d07a217ac2a485750e223f5466693ff22de45cc7b4916d01ee3eba2aac2831df60e342c8822d0072096411d801529360a0413a83d1131a03a43f281191e863aac2a48edf261a114c34485b51d4d0a0e2c8822d0072009ca4d8281051a09d41e88253048a0a0c3159259245e0fb40f886390d3e0fcc4ad87e12a5e166474585551eda37cc7ba455581ee260a141c2452286094c2c8822d00720a041e885551c1e389484d91b12342235c7b8428184ea0a0475f8591045a0054141824911ee255692c922f0bd615240f88dac91ef0a0c12482810ccf0e344c6855581b23aac709428385060a041c6861521610a0e1408591045a00e412c823b293609d41e88666850309d41e88253048a09444aa824506fa16441168017050218ac92c922f07da07c40f4838f21623834563428187a209d4141828104a6091412885551ba226322aac28d01d236a406c862f1c263fcc7fd8fb3175a3cba13ad2cf293e159c2aa871b04ea23da3e8d46f071a473213ad2cf0ace155438d858b293e0f44122825104ea3d2c7c78f1d11ae3d1a2aad2cf0462162ca4f865f1baa4b3c1188d9b007e030ca4f85770b161554736828d048a09448a18e251c1e46c484d8f7113be1f422aad2cf0462162ca4f865f0506375496782311b3600fc0618e6d259e3754146858b0aee527c1e8824504a2450c7128e0f23c63e1c85685550fa1375696782310b1636a41178245046e37549c292cf093a162c9e9949f0df245d48b9864118262f7c631894714a13756967856704621f943d78da9048a12749e9949f1baa42c27f1c11d03fa30ba745cfeb1f3a3a2c7f14fbb8b6a3eea7efcfe304ee434a7decfeb04ee43627ddcfe504ee43523d8c7650cbd05563d881549f6f483c6b949e193c20cc27d7c02d0afa3f6a753cea722de013c7b44fad988625dc55b4fa9a7461bca7bbc0a715513d0681d81831ed5155615b85551d0539be4aa8f411e1239bc14291bf11ae469a7a5d0d904f246fa13ac275050641ec8728f4b11ae43827a3cf7704f2) (ReplayFast.packedGroup 6 0x49449ff4165807625242fc83650c72014413a83350c2618542b7843b0802195c1fe83f308b223949468259293608b410181e504360054013836b282e4dc417d828102ca0aa42cc8a1916d22a2c0a4823c91cb014401d89490ade0ddc18686570c2a2394a4d845907fa01da2b7c61315b6198c2b7813b061a34540b2867f0611255e1f287d8929301441b2938e8dbb2fc45ee86dd17711f866a88d6e86cb00eca2680bf00764cd401d944d0076185401d836500a2506c13a836b043e11749c280b7017a198c08e802301ae00921b2c2751ad600ea15bc45d270a4ec2155c2ab133e0aa45b942ab856e0aac4ba426b84d609b400a836484ef25cc4ca40e793ce0adc1558980807735c401d89d701cd04be9db81bf143d039e3f08d7104ea266401dc0510fc200ec6b88377025e088c073830704b24a3411f81e704ee0a1473e48e99bca53f22bbc97116d90a169db94b502ba23a49b3427784ea185c30787331d1e31a2073c0510fc2088c01d827701ce096473e93b701a23802073cd7100a21f8413b83d1048a039c0288d71061a0a122aac3d1081d088e4a4822284ef35c4097827500a20ddc399827704b216cc0b242779ae209d41c4854f025e185c6b8827500a21cd43078285061a3ea211ece4b1c0e09da097c7e100a235c42aa830714a609d41b5803b0aee010c9db94b502b6159c010812d025e09bc5d2833281cf039c11e422396da32dc0a4895681cf088c1bb8a2101cd15566b887c700a21f8401d8d7113560c345b885551c5639f24d5c0510fc226aa5b8cd1d02c9294e6b88307007637f42c8949b1dbe18649548b5b00a22e7474e8e0d1292279c5b686931c4926564ca82a916e1252615b82ab1291059612c859102c9239633c92d081cf010c3c4815b01a2039a3f0c03b0232116c6b8805128ba0a1674b828507373ff463142858556419211ec03b00a239bc757828502920e6c528403b9ae200ec18392e51ae200ec13a80510fc24f4c665813b007e32fc1838259047a08fc1bb92251dfa23940108401259e15a417d836b05b64c6461192e685f70ddc94681e7174a1da417d833291cb1f8477e949f0126373c20247e19ae24fdc01d47bb859e4fc201dcdcf1ae201449e987bb00764afc9678efd0aca006c1218259061a09d464787c700ef131c5cc403b80a21eec6b892cf0aca00ec186862114a6096201dc2750f7635c401d835f11c900ee0288275259e08c42b287bb191e527c9e98d7106ee3bf400d824304b20e2427287e1079a01dc01d844f09862e623f0c051173a37543f0855509de3a2a529d4ab1df91eee6b887bb259e159ca2e949f257e087c9e9803f06ee02dc9ab926b14a6042422987892632131c617d23511d5294e6b8821f06ee240418a8cbd07de10123ddcc2f08b610ec0288d7128ba02fc04e8e6f1d5e22b474b8a9914a61eec5284e97970e0aac62e4c2f80a209d496785670e3615946b8945d017e0daca4f821f007e0ddc18a8c2f1cde3a5c7578ea714a215447964eaf96d20aac5dd4ea780a20aac7a4814914313a5e05b827514360ccc2a88e7b8eaa288a073c02101cd39be54582ab157d3866009801b27c608b26f0c219039935c60288b7a9aa30bec17c82588ae7010c2b94ccda9ba0b62661c11102120802642c60b0c221ccc634c6d50ed12e963aa832106010cb61b482d106591f6e83687da943f15943804947845e251a141d27729d101461418a1f00a249649a781e9048a4a3250fc283266e287c14182750c2a0da2537c1e903e253ba50fc28300a2496411d934f03e218ac1be8a1f27de4cdc34192b2943f287c99b8282943f0144141934f03d207c413a94ef06d9238e2f388d78e2215d2456cc6107db0fb463347d1999a1b5c2ba43ed89e22952028c051050618ac01c8247101e4c9400e925a864b15c41384051850618ac13a83250cbe164402883611c31014631586630cbe526c2c8943d06fa0ff41f6928d236607a411d801900a2325c2628d151f1a311c62184f114910fb631586630cbe16441f9845108020ff4a4d943d06fa091418687d1245e0fb411688ad17ce07dc9b880171c1e235c64b92cc91af235c2638c8509ae238a46bc48d190a3e32192c2831aa20a0c13a88d70c560df4a3785910bd64e8c3b4832506d1235e1419337050609d42f5836d06d23c3c18e88d704b20a5466184e3056611f2271c4e3136d235e122830f1bc2164499b46dd83b6317a271c93509e226ea23ecba5182108461088932827f0df41328325004a1da409f847708fa1b72141c2750506287c27188d714de23044ccc621133109e68688279233929be1418a1f09c629bc46bca1f01b21f9474b8ff6850b3bc414288d6943f00e4123829f046208b2271c28304ea138c7378259047631a4a2d81e503d20a8411894e325e2287c96c836a98d304ec73d44e3850609d41b684e304b208ec50f87e514dd287e09d862f11ef3a54a7144e384ea0db41b3870d050623dc122829f027618cc3178e950e6d0a0e13a8eaf05060d7c2718039048e35c2271ceaf04ea0a0c1af89b524ea188495f88c111c90a0e50f84e304b20a0c06c80e124b5138e7578a1f11ee2d9c47c84e3277615da271ceaf143e2d9c47c88f709c615de2aa8e7c89c73abc50f824716ce23e41e888f704ea4edc0ae85770ace123496f802104e20d84634945727fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12d487e4b119dca2af224fd0fd202a127c8824acda6a612a4252912693e72b4456684e713e512b65889415095a453a731c5690c31397e88486e52219395653684369c974bc41514e259f8e00bc80c4e1388a63b9a409c57d10260eaa706c6eb191a2f32030d4ad00c11ace30b86b29c030d44a854a3588a228d2130c2e104c1354e1048d529bfb07247314349841e0d2251fc03b147d29ee01d9272856f0adc53d48858066221245dc4b11175352e01d8d4a8e3b12d438e4ae580622b926ddc03b24bd23be01d88ee9aaf00ec6dd428980760a2215ec03b05790aee01d82ba834306846ab4d0981ba34224d0c44126c105c60b889a0927b0c742b48567127a09c22d9c22f0b6537ae10392288837110420d4745840a1d126b6c02d1ad9354e29a8d529a9b17848f443498c3e0d223f8c03b0fe123561a88d4c8417082c46a49f9891a27e2156c03b0559275e25189d69bab384c72f4dad87ce033a4ebc4a913ad10262b884089ae346d48d084b520890a0610282809207240c6b8430182de0c026b8d479182d35be5208149155135ae02191f69aa33a5437a4d1b8272080268ace5527924972633ca9518ce2b02665c20919951f7614787dc99971dc49d046dd8dba318265dd20f09b132de239850c99633c3432f86251d2a3e02633caa31586076c54e447b98ce2b0423d8bf4984f2a545d38355177d1ec62ea8c270f6232c45b947b18f6232da613c663184e199265bd46b1e1a539c4678e94996308bc00486110c1637ac7d44c278c4e4e425b9d3df04b10ad6117800905691f463e8876894f72dcc53d8b2c98474e8c028872f0ed130361b68d1b06d11c5e0ba871697cb0db487d4ba59662529c59b4b9d8cf2523a5bdc70b0ed12dce1a7834d15112dc69cf838495f328149d78b3695c3532c1b64ad5a8ca121c1b245b3801216ca011c36500461212559c7570cb927de88b8511033f50840cf8ac30a32316a4ecc1d103a600dc9e646b18b1a1ac2149c0d30525267e2928ab6822f02fc10c929d14ee3ad408b8981968e26024cac2d91bdd262e61394530ae91b4e907890d28a61b4ca97497586f208024b8c51515c1235ea1d8ec2907b3bcc95a46838826112441e8cb48ceb262c18245d1872a19d22e5c9d91a5515de49589450b6a34aa250cfc322160a1c87d435993ee00ec5f28fb8856b08fc15a4323a93e046215bc34b06ae0d6455942b58c1618449428c6884eb0ad415b899904e90ad613a810f04aa2e5a13ad44d27be09d4a2642aba17e3f1c13f912a855315f42bc912a84ef00ec93d427584aa4cd2111c5990b42167c1e6908481cf00ec070d0bb221609fc7e1403b855200ec124825301c20a740f4928d04ed038615480e704ea526c01d825301c20ad48e6837708ba18844ba82231c190aa613a82b501ce0384736898c84ef038413b42798bd21f62070c03b04a600ec07380e1251a079c1c885cb0baa161413c8cbb0ae904fe26884c081c3039ca4d8af900760384124925881c309d401d80e715f20aa432a837d0b0a172c2f585750d060c8c2ea82530492011c6cc895b245e3c840fb80e1027d0aa601d85cb15f20df407386550b0a094c124895b24b2099c2ba8679181a128457c837d01ce00ec32a82b5132a39aa13cc60d01cf0aac15482b501ce0c344c640e78aee09e41c883d10076039c1249143056a0aa456a45778076235c155c03b04a60aaa17ec4f1178d0ace36a8304855704ec073803b04920a8c0f4928d04f30aa413bc2b51319039e01d825504ee0aa415a91cd01ce00ec2e9830d0c424edc2e8427792e2039e01d825305520ad41598b9d239a00ec13a858b04924edc4cf92bf06be039c2bb826b05561a4c0ed827904ee1b9c17e499f856a17461118e7c856700ec129803b049226aa154c03b04aa00ec12982a9056600ec12491b2856700ec129899f0076174415993b71d550ace15a8a41056624d2154c03b04aa0aa25b6c6db12550aa601d899f04a617449db8eab056a24d41548a1895f30ad49c74a53812e09c250fc25502310ad650f8b670569287e129803a93cf09246d449d79c2641ba4d5cd9f259d267e01d89998ba24b3a4cac679181a130a0fac5eb03ea1d7a22ec585274e34743998c1a856b00ec12a82b512ea00ec13a845d01b23fdc2e98253049236a43ae92f11b5a1bd24c0c0d503251f3e22d892a88bb11745bd469f8eba1bd215ac7cf0d3e046422d82b48f9f00ec12a87ce8e2b1c4438a88e692eb4f8401d47cf92e21f3a4b9c50112a525c601d88d78ba64b3a3e7c45d056a116c9578b7a856b11747f882b509e2459a330c3790ed21f3c46b445d92e202fc13a8d6b08ba00ec2ea813b0cc117de3aa85f692e3513434fc25500750cb634f839e80a34e8c378403b865a00ec028825100724b8ca73928e92931cd42c688e5991a186238bc0b5279d014638b805115f20144658471791ca1c5a2fbc5f70da92396128803a8f870d84187471796ce35c22b7c0b7241d0d9638b8f7c865b4f7c01d43178b1a325c35c43098b42167c84942fb8b1a3a7430c42318c2e183c36a41658cf2452201dc05100760d940b282311db6197c2b7813a846300ec0b2836500a209d417d865f046215bc4f186250eae538c33f822d04b2004c00a831704de0c24196412f838a04ba2b7c30d271d0bee01d8165251d0a060a487c2847b) (ReplayFast.packedGroup 6 0x3dc7f44a5794ae297c22089388a8f151c5e88bd50a362f3a3acc1f30eb11f2e01d87ca84c309f41304b7b81724dd23dfc35f277917be1bb8b7a853317bc14c405d816a017224cc2070f7d008e2438022801f1264007475983ca1d62145c03b05152b761718d0092e30e5495e491b805a381a30ec91b12e22b722a3d007178d10f62a3861d08792d969b8870b28161522596cb2d23822d9257fc03b15fe25bc1588b64a31f4ff4a1b4c278076309a8c1c2a312b607c4986461d888618728bacd1d1cc600628b9cf73234642747b291b8a2df05640ab80249f4717a4a8b4eab9f463aaa593d16f06ae0d34593516f95060d2c557516d855a256c8e64aa78bd62a9c9d24ea9a64217ac5534b4b9d522d2a14cc2992679459e11b8b1289d713ac5d9515ba5e20a82471c8e30661449687d910d05c2439a88ed0fb221a0b9480a511b826a0b52889d4c5086506560ca809aa0ab41545dd50e58b664e1a55ccabd1572139c4f850c3a0c629b43ec4fb59e8a3ed407c90c29f473e8c9e14f93a2321b9488e48119022302a68bc57d1a2d0be617c83210ed127ee0a48f9313f5255e012906312ad41ae41386e520d543667fa93ea824f049c0e5509786ee0df48e6429b853652ba50bc4bf142e122a14dd2db212e16d42b2829aa1ab4aac7a950d383d2153a868c0fd01f63ca263ec1c318f9333e65a8f4497f3333c5fc4f478b0a3d1c2eb4fa3836206cc7d150cd8e5e306a50bca17098d0b4636a82d124624c3217ec2fd177942ce1719160a163131c25f813325bd3996246815d1cc942be32489b889374ac424d91248017002c6b650ad84760a5c7164ffd9ffa3122850cbbb174e0ae44c2509f91e61ada84dd3ff248a52ba84cd00d207e412c79a8c8320092fb65d48bed06822aaa84bd2db0b6a47bc965829c9f0f44647a8910f1f0e42023c7c78f0469424e7988f531e9a22147b0507b85660c3a83cc1f103d2072a838d05302be05bc0988304942b51c48388a15158541c61ad834117ed41b66098c6506aa2afa835c89719b941961e18acaa0c7037ca7c48b7991a22dc3b4406380c645ea82ecff109b141564c284431771414e00a949295a74a1439d468797fa480c343942c958b2b4c555895118fe2b12808c16f0609403e0f2854e8927474424950079796145c5e24bd18a2a14845e84ffd8a2e3102249c49323ae12448f2464f8c9e4122573c1990a192b76573851b15b93fee1f9933a9feb1d543ae87d09fe31d543ae87610fa104e609c82d89fbf110c62146039fbe180a7f6cabd087e2ad22e0c04d0b4217027cbc03b1f851f2e10a87ca9eef3ddc9b18f969ac743246b185749e4f109c3804ee3806600b479a4ccf9dc603ec07e8f2695f700ec57d4bf99f8a444c07c8f50812b02546674b93802e4bb2196d33d065926665c9825d17f1132e2658258900312bc38f85d489972004265865b0a9920064cc880109953fae8f587369f4b1b347d24f779eee2692071c7d91baa038c1e74b718ee22dc27f3d50308193f9688e911b0e3e445a033c17500cd3f8601d8fe08bab17541d64fe1a04e402413f8f98984f3f0c85d827b21f5019e0718066856f0adc6134a6794ce30427efd25307513f760f493d703993f6638683669faf074c9dd873e8b6f16dc3304c7d82ae06f465080248d430ea463e8e068bab494c30044cb8996175412c44cb84b2132c2c28b99091a50fc01d90fd1e9e41fc9db92e128cd132e6cf82590baa2e64246943f00764edc87e8f4f221641fc80a85810d420eac02684ca9f7b0f1401245c1a60e1702519c6a70d5e15d234ec9b3188610fc61844df89be1a72275cbbd09d613bc5194fbb8bfe31226b9c5b51ae5128601d84a09f7312f42064c939926254a7d9cae30ae93ebe36a83029ae72c4c1e48d730b620c0a7cfc6351f3d3e9636783ce8d1309d473086889f3f03941524f97936e029c55e4d81807644ac88782871f8d1a8601680331e651a6e41586e51b01156635085590d35232e2ff876d11953e3e1078b909f0f16841cc49538dd2254c33c951a9efb09d44c24f7981b24cf27bac13505b53756536843092e34ca42908970984330842928aaa892b47c424a84a720a512568f8849520a9275e4eb8dd49ee33c8444e4e638ae2398a7b6cc171822145c6074c4b989a314c28b8c4a9ed751e47bc8bbe94ff14542908c5a863f0bdc18f820082f305e45a88b2306aa29fa7b4c72f18d13d2e7a091089e93071c0e082008bef1d742fb4f478aca4ce268dd017223a0b8c8744135826a346a7a0c63f22153ceea978f2f8c4e16da790c1991bc13c7e2c68c8d0e5e186278ec2310e5e0ab43b44497a032125c8104f17a04a454c17190f492eb47fc33f8139827204d44ba82d69e1b405488682e321cd3c26a51901c9dff2b9485d4efb8e6a0e32779ca491766052455b4ef18b2a1be2479c8f30cf117c62f685f08d3b1a745244e259c4a00cc0188f989b1f17846c74ee58292408a76dc4d325e2308a325c61f0c9539be35489528be717cc2f7899c92cb39bc4b2498b8ca6262a761cb33140a13a459d4eaf80ea2be2634c37b18d13aae8d78ff5035a418a753d2db25f6411a204c56d0ace102274ec03b16713a5e01d943e9d1f148c2908ac29d17016c8354e7d8eaa1bc2737cb4b08862d32736d11d202e12d488747c9a4ce1f22735d10d202a)) (q (ReplayFast.packedGroup 6 0x94c1be89df06530ca43f0876893bf0f44122922f03d20e3ca4d9079288618ac1288253051a460c22582b708b2277c582819f179d277e01d91731a362622168c59119fe1c34a4d949f07fa09141288253051a08b400b82d113f21cec4ef8f512232443c7b2908085a31c34684949f048a0944129949b0bd616448de927505a2374418749f983a610ec8a185f908c24b1439d89df00a63a8c7cf8a9493bf0df478e82ad23fe460a4c0c2532681256659c896308862cda481c3c309b507fe0ff8f5c90d72afc4a78ab518fe2aa233acc45181630c463f89b281a730dc0698b8689f729d456041ff83064092068c0b5293613ec068857304323d0c0e840d184a615cc08c8453016e02d40ae80d125be05c41e581330ae652d412284fb28ba07fc1f890b083ff24dc7a1815d0e7e4d5c246850d23be240c0cf81fe89f7094c05b84fb26321bc227dc0b50cea13ec2b980b728ba0da40218cad045a0cb451b840d0ace414c748472b986e4efc5c34675a36e02da2b9c0b728ba02d405f857322c21cfc15b82530dbe09d48d98245195a3a747c340b784a602da2b9c03d017e277a2a8c86b18650cb649b8f43043226047fb4193856e3aa419d40b7816a526c05b811908b62e642a892b7016e154410f811501ae3d0c06a9275032602d42b98937065a159c9db45738aa202dc08c845b043e045406d80d51e860c1c05a80430ae632b41168b4d0aca0dac38089f88aa302dc08c845b173202d418780b7126e3d0c4ac811908a6116ca5a8576816f1cac10f838f017e02d4395803d043e1e2406c80b71ac207c40fb81090aa208b42b3871b0aca32b433a836b1fc627e673d83328e5702fc05a803d04ea03a49ab89f9120235840ae830f091a0914656822d060a1d543ae93671b520db415b91a3236600ec8c88b630e5527e605f80b5007a277e08481110f1125665a38ff701aa45ba471c5df198d02d612980b482df05bc18748918aca15a466646999a3a33fc471464f8e664272272caad12b1120613a942709e223c21b2c5ad18090bd66098abf18ae2bcc63240598c7e016209cc2f50271025e17b809704010bf634c8364816b46f4a4f80b483af4d6c68e888c816b02d495b82fd091a02d48de824501d2120418a83d109ca468c0eb873f056d139601f822d0ace0c5413a82ad1b521c6c272801f00762c0c15b889125fe0d041a68b1489cb00ec13a89df1671120617e848d016a46f401f824501d20424088848107a208b42b3856909ca1c6c3d780911b521d5c15691a3056e065c525832f02de3c12272c48d01d22a4c27291a3017e0ada272c5690076139415b8b0d144e3c4c52544e584ea00ec581919101d242640a480bf1121120605a873e85fb02d495b80b5237a00fc1228481062a1cfc0eb83d1045a159c13a82b705fa13946b8871b23ea36a44fc82ad202d139613a80e905fa35c48fa89f92132405a240c0b5237a09146cc873f08b602fc15b82fd190e193c01d8a8285fb03a457b91a2816b46f46e784c705fa240418a80b5237a4b3c2b38dcf007e48fc10f9295023a0cb465e93f1017e13941b5840507de2b54240946485fb46f46e784c705f9076e5828b3d161e076c58b42fda37a044408480b5259e15a46e7923f28b60c1c09c87c717b231b452482fd017e0dac1fa9371033d0bf65a582fc97b300ec47d4af784ea2bda05ad1bd1b9e131c8de8dcf016a0c544808cc10ceb087c2728cbd17b2101205ad1bd259e159c12285011b521c6c98c8569007e1bc405a87c70bde114c61740b5861e02d40f78674816b330c17b816f016a2b82660c0bf1981252e391894b22a947868a68721229d477e19787551cfa29ca8c8c03b04ea46428edc1ad1fe5475e1e884c6a37b0f448de51d1872a013c91351c1805200bc79851bf8afe15e48a951bd898e46f25a6cbd908190b46a0b85eb0a9236a416892f095ef00ec1568b23169a36a41578af6a37b46f408c86f10d9e116c26f51bd823246e622d8b9897b349ac5ec8736a36f51748b051b594162d745b1c4f116c546ce4ef921a9d4729f459c8b211d462cba8d8cc0b11b6310a8d7c03b166146ae2f08cc695130d345834a839506148c2908a8888cb0b5416b801708c946965d98f9f16612d86032802495072d842938a8296331cdc7ec873e955f159458c4097812e0c9c1928f7492b32564557488b911646948ed857f23b146962bc857b23b9468e7a89081009a443c7a889c52231331e2bf8cc6a3433e7ca208a7ca3331aac39f4f9f86960d5c5544f1f8a3228fa553caa719fd2f5e1f4840c92774ffc1528f9f12752ebe3aa8f1e96df2dbc5eb82af175d1c4ea3292fb04e21c4c285516186da33061b3870d0e6d29166608114842300ec88b406f80de08424d4c06f148a08344d44885a256455487b8885204d29160378211148943ce87080831fe542ce2d092f488ef008423b8cba85072b2c1414ba9960e00ec5d44fe99fd225b25e3c57d07492ea65d488db178d427630787d0a00f0ab48e6837d0ed13fe65f594f29fd300ec9c58b629f13206c9a84211842a08427b9d08f20020b8c83e4b4ba04643cc171914e940f2d2c5034ca59ea603e47e346d98db22eaa4f7cca513dd31ce29985370a7231ca680cf891ff203dc8a24bd5807a057a5e8c5b304852f3e82490b3237907fe8b091b7235607fc84e4a5f9ee6) (q (ReplayFast.packedGroup 6 0x1edc39644318992094414690ff0fae091c83f43c381b201e41238d3486f30de43ba877718210de662f877d18290c4e4c280a715290a5631887d903d210c41e18ee7086a0a548e6945b00763b0a14ac631086216a433141fba4b60962059c1fb062641d4814829520e602cc1bc4313a93e40f41898f3d205200ec7d380f704a646f44b143bd8afa0ef2059d03d04a602cc0fdc3131e7902ce81481fb1f4e02cc07e843c816741cc0fd8fa7080641d4320803b179e02cc4dc443d87fe41a20fdd073013a03dc0fd907507fa01a4059906907bb046485741fb8c8215e407b8029013a00ec03480b31a2a41841f88119137102ce31c83131e7a02cc83a9029007607ec7d3802901ee0a5483986650af207e482d83f11a2a41821dec00b19a10a56129903c83f740a41898f3d052a0ffc83480fd04ea41bc40581fa852b02cc83a829520c2177c814803b06263cf431c905b005a180a1bcc1f920b50a56059829507ea199214ac3f9052902ce814803b06263cf413a80b315be41a2059c0b308023e9a059c3131e7a09d4059433f88063012189d029055a00ec12a831316724f7c32f4313a0520954839864127be41d2059d029007602ca139c2950cc9098602794bb290d095e07c8cb88387074c6c98eab14f906f60f881e90399065e9288ecb162505d64188781009e104c31d83bc82af1d5c6bc8d5e825b3f944a591e080c34eec1a293b70ace065c47c871b00c2055c12881c3039206f43d7809103d600f40ba8131025a481c8ef4175a6560094407945919423e045b14157832e4edc2b3871b11f2070c0e481bd0f5e02442b48345293e0f449dd81eb007a055c4ae932b17aa009410084bf18fa24c40ba848b2406112a0abc73f026204cc0ab8785065e112c24980e50a9e4bdc943833f087a44942a341db83b62cea0cbc19717264b7a0cbd3b70ad20d14a4f83d12776072439f80b9032e09849a2825684c30f4436f8f810df20914128830d053e297c7b58f8684af02e401e826104ad065e0e481eb007a289c977819727ca285c63e8aca84c3483c49542578172070c0e481bd276e159c1a2949f07a24eec0f5803d04022e64425916f20c624ac6938f8b07de101432f846083fb2094a8e882683f300b448d41f3861e091483841eb83fa4d5c04e81f903e64eec0f581fd0c123674139818107ba0df41bb8401239a37e47108df11c22370470e84af04c107f604e81f904e606041ee93bb06fa0ddc6ce81f303fa47343ad873b06f20df47108df11c2237046fc84af0e460c4c1308c031346301c3e28b7483fb07cc6ce809d03f209cc1ee93bb01d207f49f0875b0e760de412b8e211be237046fc82e10e46526212bc1810012095c71b8e271b8e320c1288cd683e702740fc827303e5095e0c0875b0e76136412b87230e4a526c78c44d98012372473a8e411906094466f425786fa0ddc12b8ded05c22dba12bc00906f20df4147831316e907f60fc818127c200247088d9d1bbe0a3c0748f01175a33d41288e4e83f307ac2a781f909b20f749dd876503fa07ac3b086f107fe095c1fc8a450fb2360c84b8e0889b34eec6be81f903d60ffc30441f9973207e40f58761097213642a7892a87bb1d946d2876507ba0a520f9cd9d03e60ddc0e48ae09ba3163432a90cc94a70a0c24341cb8f5e294c0e54ae5a11a41dc7d58ae521051a1e25584a3204510ce875901905c644b20cbc1970d0e0caa14cc431053210ca6b8d1db20b135467c684c3188d346e1e8829499e33fd426a4ccd97de2cc44d98b8104ba00ec7da4ccba2f624aa663c021002a09946784cc3809a03a43b54cc18e6a0bea643c58d255250dc4ce82fa98a3013ca5b4c2f8c82155a5f3cbe722bd30161ff866480b303e402c4be797ce43e41288f67293e3f4c07b803b1c7a2f244b14be7980a45ac129916904a23d9c0168be6980b0f448b24be7923643e2301c5810c05246e32085790076246c2ae860297b300ec77b4bcf84ea2ce25e4c25101a12f160e38f271e912ea6a2a8b3c95370ae454d936a82030404a8f89a8852b094c14a4ba38d460f5249dc93b208d2dae39f873d155e16549424b6392620c3a56ac73715aa2d36384870711cd261e583898716d62f145e492b917452d1e22794fe962b31441d54b0da2163f0c77f90fc9607072439f4ad5854e1cda38bc71723f92b06a4a93c91a45151e2a38ba8955b46c47fe8c4295070dac97283688cab161c397860b0caa19e47d948d1a4ee51944684a758e7e2f9c39b4a5f855a51bc8e648c5845e002473747b1a20e40547e190fd21ce23148864759818a48220aac66d024a055235ac30d0f610c960848759198502de1bb945d0d6a02da007c5a1001d0b5616a82d700420c9217fc2ff0cfe15d2157c2af15d24902525d52d0c1e35424fcd35b26e20daa4efc659106e2e724c0c5851c5a4e9a265c47328ee153c3aa9260852b092412a84ca80c30a5403046479376029c560432985c6191a168c2b714fa2cf46658b2082cb16441298251048a527c0b283d1045a005400b854905a2260419492f10cfe463a194c37d065126068a1844b11390596122922f03d20e3ca4f949b20f217aca21862b04ea0944129859106fa0f44116801713024d04194918308960adc0b284590dbe3e1c01d819f14be258a4c0c9810b2208b400b82450bd6510c315949f04a2) (ReplayFast.packedGroup 6 0x2cc003901281171c6c045425d866a00ec04e82cf16d22ec45d0934b04ba1fa43f18288811704840454573801207a40f88c010aca4b3a045c08b1ebe3d747ac8f551ec23d347a291bf0bc20e545488229281d022e881808b0b7a15cc80c9027138e406a2ded155226e271c8964573a1fa16f48734531a2a6409487a846f2251022e1fc85312276409489a90c7011600ac11391d08a633d0485d90ff0d06440213ec449007609f412290fa84fb112412280d90a7a00ec885827d2175121689385812299112601f92e306fb041c967858b06f700245e4825886ef02142ef88fc867b0e5c0428786830312144a689ee80130f442248df504a21124004833d0b4206041bd837719a652241cc433d86fa0ddc2b7833d1c2911261be83770add0cf61298df485c32b8c37b41cf81d2235c2248543082205b20a2c04d1a7a1b9417040a984a64764122825121523dfc02685a1028a00ac0e780a9051a1f4c11940a9867a43840e782511efe05140158141048a42a4026912b007602a48d3853d1fe635c43b3433d839e09447bf814504a6476412290a90b420134895803b0152469c12d828f19f21fc43ea8e830fbe1fcc8e291d503621ecc1fa8ff2839f05140a0825323b2091485485a104a23dfc026912b007602a407480f701fa3fcc8e581cf0a7a0cf20e7d0a922560a3411987d50fbe14c487088f9055a073c1514531851a44ac01d893a867b43841478cf90faa1f7c49d4145828a4162170d30519b90516895803b04a23dfc05491a703024edc9dd856922ee2f240308ff301ee257c170916324060c2c4b686930e7e25ba054c181015206940a28ff3067a09447bf912b007603dc2b99059276e4eec2b39177179245844af830d0a6225b4138869325f915ce0a28ff3015206bc8ea433d867a09447bf433d867a0914854433d828a3fcc129912b23b2013401490e101ee1f4c67c4145815206940c0825323b24f4c01f824504a22f24061912b21523dfc03088f90126258401d804d0b42416487091c500560a3c19e814515d902a60c0825323b20914128912b21523dfc01d80a91fe64f4c2b98c8f055a29f48ee90591bfa1b944708983169e0a7c1868a5e8153013401d80f700521ecca5b87910f2a485c3cf8e0301520a340429503238924ee3f983f523892386967853d136a24f4146831122c6380c3fa83288f6700a407b809d007643848798cf91ede02a23b3ce59015d176e07b88e10ece3142237c18308dd16f6924882f0f66176a2aec55d0b79238602785a32941176e09288e082ab00ac0aa459b8b36176c93149339a0203e407e8fd09263190407b8d14920700bc481491b881e103422894fe920700ac0198f2891e34204425c57d1c69180e8a9866d21e906ae13a8962834f405c13e9008825750fc3678af8824705241a682ea81133d3c87e90ff221248646e9404b8106160409583930bc206ac0d380291d8e180c4638d6d0eda2094075923b1a1e187c32888b503c6048c0258088901f0dec78e48079a36377202ec21900b91f862c0925c8faf15f466d47c581ca24ea23bc01708ed07ae0f589d08f6f0dfc2b7477586c24f1a36bc6d7120501be4d4854300dd059613a81648ecb05344fd46a18af21a82071ca6d01c51d862c389528eb702fc7b8472d86fa3b6a395c75d0fc11c962c38c928d8316347b4466787c229ac51a8ae718ba18ee239905e8c6f07a49ca9062803f10ec00f460987a614122d7c6ab0e6d15be57d82752375154668d8662892b2ee45d88d47087e3df204ac09504dd124e94387370d4e0f52245cf611fa2432c8968d4d22a912161028207041224ca145c3d1080d07d6053828a819f34442a781e91dbe153422780cf03ea3934a0e82530c2e306c5718a4a83eb34442f593a50c6e1c345718980819f3b7c2a683f316ca113c1fe86170a9e08740f387c71a2217ac0fa8edb27ba010c0098015002e15243868e0f1316033c4be41f59a2205942f585f904de4e9400d80210a621c34707898b019e121424a91a50ce905969ab93df0bd6122c2b785eb1ef216bc2a881e7181a185c688816501a207d424992d71b51124e2f58f790ade16bc2a881e7181a185c0b28d1101a207d410c8367063a0a5c11d8667293e4f7402183d121621ec4249803b140d16be10f85508adf3b7c30b84d90bd634440b2856f215a4f7402183d100ed15be8c78da88aa3464c08a45479b2a3e0a29dd1f90aea08fc16c44d98bd6122e137801527b912069fe8da882cb05942c69490887b01ec97141659dbe1cbc0b285eb1a222b8c74a8dd082cb10f429d858d0bd60594403443d8b1a33fc29d8481087a1004a0d8d95062a521497844818b1a33fc68886790d6617ac7b4853b1b522a9c137802105b110f62c68cff0232114c21e85af04b110f668886790d660962218c0d91c95066e050877e82db094421e843b03361b3c03d816d09b601e4240419b887a066c1e1cd731595066e13a8b6716fa27ac01d94fb13b601ec03c843d03360f0c218419b84ea23c4107836f070e206c40b8803033512061e6856518e1066e3f3827529f623c4001943f09023cb45c3872b0c3e2f7412e825b0d8248ac5f8888f057e066ca92416d8ade05b221ec275087a1364588443d84ea122c5be806913d623c42a8816b007610f46a344d98876007c26f448ba8ba24aa21ec20f069a)))) (q (q (ReplayFast.packedGroup 6 0x2dc5c040378f4a00dc01e8114816f302c10f80b704a22d9a05bc0b716cd087e5b392b706c2036410f8251022a091453c498384aa03424c0d2e1140925ce15682a1239925be22c8a0d0cc525b61898985174e2eec5788bb092bf1cdc3e3873f268a3f6218cd27f0632062c567495d981631044ee8bee85c34d140ae400980120b824a9c0091ba125360048bc4929700245e4432580120c9232ac0090ca925260048cf08e2f002438b464f8012193a05ac0090169034600480d0812f002404b431f80120c7a196c009065924ee00489de9203002484f48fd801225ca479c00922350be600482f891cb002464248e180124362093c009024d22de00488b6919f00245ce476180121d8245ec0091ee91c960048724826b002409a483780122392419c009175d17ce00485f28be300242f847f9801223ca3f8c0091291115e00484568fd30024706431780120c5a3e8c0090fa11f8e0048c228e570024395412f801204ba22ec00908b91f7e0048e0e8fbb00244ce47d7801238b23eac0091dad1ee600487b88e03002438047d38012326a3d9c009192d1ebe0048c8c8f4b002458f439f80120e7a3cfc009183519e600486788f2f0024600479580122d223c8c00915c51e260048a80826f002409b47878012257202bc00900ad1e1600492e68ed3002494b4767801220da38dc0090f111ace00487848d0b00243b4420180120802341c18d1e3d1a0607884731e71171e0048737119e28ca14bc009052e171a30ec61d1c8e4ca464885251915180e4d98c4517de2adc3d28b808b7b522c7f3444988922ce22b9cb17014e2a8a14cc2991365156e01d8af512c60ac459c454182922812226c7af13d911260538abe888f2a2c5518db115690f7600486b2871714942a0437d8d9e03c2180c017059e0c02195c00915c616cc12c4299956e029c59842958012069404e8c43052a09d418a8901187e2cc49bb8cbd18823eb410f818d147e302a14acc4313661a742218c450c2a48f2142c9cf1932110c64a427d8012161437485cd191a3a544724221a84a540c14c41c3a7fe05c45b04175896e02ca038c07107a240fa038c1751e6a091c80b81751e6a40140e1904b0442410401c805b00e201f2110c5a100924134320803b04fa1f5c146828f1132403445187e1208617d438d8df31f39070e0ba82551e6905d6024904d202e05d40fc904a82eb094c8154071a02e0ab401d8049209a0f4481f858100e2411407481751e6a0954087824720963e746d490050c8200c43ee8d15201a540c8214175a02e0f4481f8049209a07e48258049209a03a43b5804d04924012038c2750092413480b80558076191459c4049850a01c40049017050a100c7ce80552096095479a80490b1e00ec21d811902ea10441fb9043052a0214164879b10620f6c1ec85d91f0a15d43408685106625620bac43b03850156142805504a240aa02ad01708063e7479a80f7007606ac02a807187fa411202ac43b07b901261428403202e4b141fe804904424b042b74049850a0fdc82184031f3a405c1fe904501f6012479a8d7700b601544d8904080930a142018f9d07ee410c042901707fa411407d8543007600a4164879b0f3a1e4c4278447089a05d420886492082412c038804926050a16142832b04ea18e4824901700762cdc30a8b3d0a2e14842928b35166229f433381d31b261004822432ba02e0ab414282899a36507a142d017050a4b1414482cb855a26343f2856e8513405c14292c502ca2632056c03b01590a1680b803b050a0a244ac904485130a1481f9049202e00ec20083f308c23e740e990430822021453e828907b2146459b4289a086021480b803b108620c43d18825059233ec79a8cc501650a16004903f2092405c01d80e902ca4034142840107e63e740e99043006253643cd87a3247620c441787f3294a33ec14784f71f0a02cc802867d0d66067a142d017208a0a2412a82848513411480b803b02320fec1568e1313d50a165ec904a84fb2f0c3eb425da3422c145d38351152902560048094839330c42208c4482a70dbc1ba8b78827b0024643413199ca4d240a941078dde250a045c009020e4f4c068800927a6022c01f93f1000e03640f481f104ea4f846e792cf06fa15946008131027a4a348cf4131800e2c12045c27d039209f4003808b007e4fc409880d903e214f41958b0104ba2c6a13ed3bb0012041c068408b8012041c04593bb01a1022e045825d83d207241c580d90add072606c853d007e4fc409881f103920972045c08b27760df2045c0d9007e4fc409881f703d207c49dd8009259e1594600928d01164492003c0d903e200ec01f93f108920914124827d27a615cc0038dcf0a7a04f40e48a1b04bb2d9c570413d9e1a04f47768e5f1aa1001e06d84490b6a0364224827d0ae609140fb81e9251a001c045c1c9050a0db2003c0e90212036406d8107007600fc9f8844904fa15cc122822f0492097417693d3000e022c7ae859f1ea9022e074808b22a6409489a90f500560b2c02787968117167c87f40078492091404585d9051208a42ad90ed21ea43c40038f4c851316f41448f5f1eb23d547b08f4d237e2a441ca940e85130a2488145bda2a2454c3019025226a43d48df82cb072a1fe2144c289237e15ec8aa4289a1fe001e885863f117a3f6c44a802b023e) (ReplayFast.packedGroup 6 0x11469f8ee1076e06c477582cd07f200147604045808a0b340d88eeb1dc21c7c2d183d11d1101161eb8045059a0f6417f44698a7214cc621844f18610f66018857f075620ac439885f0af63c0c1298e50808b0f5c17f82cd07b2129423483f11d921c7c42f887310ea229445f8ce71bae01142698ecf04a63922269c6e52972156471882e51a0a39a2022c3d9094a0fc423480451af511a61ec83d705fe0b342698ec508d2216c438885f1d91134e1f884a5859a0bfc25283d91d0a0f5c17f81b1059a14e429b8e930e3e217c43988a519ce37342698b4724d60f8463b847318dd134ea6183e1099b14e42998c7308e631aa252ce8d11363a4a1ecc3d7059a0bfc29c8de3108221cc42f83d11d250f5e166848d076e12a46cc8e92878314e429b83c0879314d4299923307770f8462a43b7894a0b3217fc1b105fe3a7c26683b684e3021429c853511fe09c21dbc1b105fe3a7c1f88ed50b2e02140d882ff1d3e0b3429c853507b2210442e887308d23be49568d8d04e23c1a17fc1b1059a160c01884a905fe134c7888ed5076e3adc1dd8d911df10ede0d882cd05fe3c4425483b71b710eee29c85350b52107c1e48c3508e630c21dbc8250f020edc12a8d0285ff12a421e41b1877606c42c782ff059a0f5c2c888530b0612a42698d490af6353c32d87f11d360954664457b8a6e14cc37284f310c22f1a1ebcd3f1d12160c25484d2877706c41dd949b1af506c62c783bb05fe0b3429a853303620f5c74284b50de510f629b853308790f5e16682ff0776163c0d8869b0af618443eb869b0af606c4308879484e314d429990e2836314e429a85331a5a34e425a92491a922094415811f106221cc1ef83d907ae14ac68c807f0bb206c41388d2906220c741948d208d371a6c3f187b71a5a34e46a785850cb649246a487f1904a20ac418887307be120468c871919fd1ede3f185350a661edc74286f3a4923b24379882a8fc712d43ebc4b31d251ede3ca858309a51e5629a853318ea3bd474946f3835e3a6234dcd3f1d823a242c18611896a134a2c7c3bb05fe0b341fe858f1a7e3b0477085350a6631d4420885d10e618446bf84b321c51846a3e84b9091a11a476e43bb85fe0b341f98d3f07760fdc74443bb9dc214d42998cfb095e20ac439852b035e0eea2d1c5350a6633ec2578eb089a731d441d8e72877336e493383b8887b1a6c6dc42ff859a0bfc21e44818a6a14cc294443d88020fec2018ddb1d823a241ef8831104a49241ddd49b1afd0d4625784b51b090bfe2008e0b00761004a0d85390a6a0fec21a8b4126e23652166c2cd1e363bbc1fe8ea51c4600ec1668f1b1dde10041f98f0b1ab63b64042803118ea210c3d180b1035e526c05942cd9c460bfc77783511db2107c2fc8539059a341c74582551e2a190432f8c38859b3bbc17f83511db20fc475282cd1ab603dc4ea8aa11b790b361a882cd1db10d4677785df1c4600ec1a88ea507fe356c42a8085108620c43d1889f0592355c68382551e290d46711803b10aa0d444188641104a3c5490682551a0d0d4642a92210fc10bfe75d82ff1a0e095417f8d0706a21e0444a83bb1b7a168c78a8ebd1c450eee17f82471a0d0d4629b9271077236f41278f1485ff14e429b804f07761e04412920d06a2356c17f8eee86a314e429b804f07761e044128835107e3bbc0148de31db24ad41a843b78a7214dc428435187e23a9219cc28d0f6d0bfe1ff8ea4859b0fd47774295a6d62c9420e41358426307a093c4630a050476308860b0fc5043609d8550817700eca764007800e047205bc2bf1a55017605b8b8100ba46bc21e868b01b20dfc13a8c4514922cc47c7881b1032200c45c80bb17b605a435e810d061e1bbc5d9834b024e08bc11d82f30e92525c62484d30d524bc4462412781b203a46d486330c5e4f4c1e88e95126e30348d1410d887a02ec5ed8275188a29247c7881b1186200c3bd868b021a311ca2493f5289d043606c8275188a29247c7881b100610f405d8bdb02d21af459881270c6618bc0868e95026a43ea093c275188a1f946d481650476442c4628fba821b2cc462286330c5e1fc474a8fbb221502ee11b8da90eba18cc31780bb0616367c17f40bb9492311c9ab84f1188501765c0812726ae01748d781190176450c0b6894b220502ee123811880bb02dc5c0810d235e017405d812726ae034414a8275187e440a14ac37f11da03a496d8165086a0fe4208809d0702440c7a7910b21fa207c56b87c1156e310c5989355052a17fc1db8c5a821b02dc5c09357024e02ec06c837f00f201ec0868795048e450c6d48af71a6a29e44b0816d13d20c4435d9087228a43c4898901f02420b8c16687f5135d049e22d894b17321be434f89e6817702ec06c837f024e0ce46d4829d02ca14041b4433981b2091c8e141cb82ca0fcc0ca41278176086406c8037024e36a414e862f0395049e10c80d9006e02ec02e823711e64c7c09380d1125e2eca093c21927a2043c09340bb81b2470c123821901b236a414e875d04ca02ec12a807900f61da44a586f312f902ee7fb80d10176367c116405d866a0174240813480bb0dfc19c8351066a342402e8135826a0d2c1a98bca826b2d441a78b0680bb086406c805d216e3fdc09a86ba86a31f5c1a88a888faf29f43d2c34b152d087e47b87d6816f)) (q (ReplayFast.packedGroup 6 0x6cc1b681ef28022ae20f7ca9514fa00ec13a894f11a22a7422594190ae5077e13a894f25a654243ac8ab483b331844db8abd18222cdc3b881c19c02077446a41b38366318455e8527188506ce747899f189106c601d8f76835b527c3548ba282a31a74556411183822532002c23d0535000e00193d3000904264a9872f0ecd00f669d8587274e00f42ba4003800604440848151035a132c23441ad8362000a0a8c109049e000a088c151022212ac0f7404992a63d1a001c5350a66315400185390212114471f4003821204441d180050366000c9b983e108a610342c6883303ae502c28581f10a9219f45368439008a0124268883680931d340ef85370a662fec1a389d319461f1418d8b94808b163430787d30ae9000e0d9803b0006042402285390a662b2452c804907e60fa40ec827f04e213343898dc2809314e42998003159229640d6811107460014345874d03be1d1c206804910661cd42858c810e8a1332138c03b02a2052c6b341b38366042429c853308a630da0d9c003021204441d180050a6e14cc23083e1081a163453e8b53106606b428580490cfa11cc39a86b10c321b3c3d7404982a204441d180451cd2012452182711ce106b60a88045035a06cc6c241d982a201146c681af1e0d000e084800503b21144166858d07e6000c0cc81d68007001416681510212074c39a83350bf20764228868b00061d443a685350e8e14cc6558caf0e4e234c45888ef16ad0b360ec8111074614d429983bb0819076629a85330a7231e4639815102220e8c0ec847309810766299853902a2044463581d903df128c6c241d98a6614e46358a59029a2f020a8c1d9000a0b740a881110746329c20641d9800a0b7433e81ef261e0b340ec815102220e8c29c85330e1610342c6860f0fa229b461b42dd82a20b340f781110746001473f850b081a19ec6a141ef859a07640a88109000a12ec285850d0eaa07bc0788c7308a220cc7dc42cda9860766084844f05c2076426581b083b30b8429c8535000a1f1c60c81510212000c3a881d91f72116c22c85f913824c4c63d415182a205749a283c882a3042400285350a6612ec0a882cd05ba107c26a84d70eaa07bc2878c5485bb042400284bb02a248cc166c5390a6a0b3420f84cb18690b3651484d682a305440d8c1090a7214dc0d841518a6a14dc2998c7307c23272084c151021235fa0a8c045022200c429a85331dc212c40d7852b10e6219a088c1110a7214dc2998151189a06c62278c3282a304241e88d75008a06c40a88e92843b2af4621814f177106c608881090a7214d4166821d039a06640d842cd821235a400285390a6a14cc62a8c37073a06642ca86d707d5093e29c85350363113c61a4111821201147448d7f02223b840a8c1af0a7214d42998ab5157a29ac55d41119dc206946bf84a702a233bc0d8886d022106c6002885908d638cc76e4151a6fa35fc25380050a66060c42b8edd096e2972088c0050a6a14cc295852d091e1c644968edc82134eec0024045800a01149dd8d0c808b04446aa81091a5a01142468d490282001429b8533098219f445d882b10c621cc27984810dbe1c648a44111821234b40198045091a14dc29983ad1056218c27a8183199209446924109808a123400284b71a8a11ac42d883f021234e469f885507fa3552084c3f11a7d01166a484a708d234fa01ec5e70ecd001602281091a92011408481111a1a06c46aa803d05fe0b34259800507e234e2088c109008a04446a281b11aaa0b3444d8d48822300f425c8d990079042601e83ff05fd00f602282cd007a04240888d2d1d2612cc0308d748223042401e8045059a12bc1a880611a9104260888109005a134c01e824f05fe06c41fa81511e0e0f5c7644151859a160c1d5882b10e6209441881b10a6a14cc25a85291daa1c8c1ef8e7902a237a2127c111021200b416683d903620b346c284b51b19044617f804503620b346968e9f049e3a4a084c2ff008a06c416681091a5a3a7c7498111049f00141fa8e84822304241db8e9282130b342548109007a044412780611b09093e0d88f0705fe00cc1eb8596822304240d882cd022200cc25a8d0303620b3401984b5007a0b74788824f1b6e00d41928eb70ab20f02192c03d27690b7601a82cd006612d40d883b9276a3ada088c109007a06c408880611b190446166858310be21cc6c44109859a0bfc02281b11aaa352466484af10be21b43c0883110aa34e41238d13078234cc2bd82dd1a9d00f6166803d094a042419284af02210c9617f85390a66043c66a803b08b6114c5a14111808a0b3466482550af6353a084c2ff008a35240878cf6807b115417f804503620b3429b843d1a5a3a7c7498d750222042438f803d1bfe1acc01d871b24de0c9439f871716a910f621e858e8b2f0fd476444b58b0612d221ec2cd095200b41668e9b087a20ac439885f1ca2260c781458f805a06c41668f07095e10f478882531cb51566933924889a70b342c18045036235546a484b5962a217a22ac14105fe14e429989d7098e11542298c6a894b0bfc0228d2d021e338a22ac45518610f6625a85370a663a6c0c194c087af545442a42ff859a06c4775857f008a34fc77083b705fe3a2444d885f1dba21b44398831105621541d592491d8200b46bf809319de018409986ba85ff) (q (ReplayFast.packedGroup 6 0x6bc24290c517d245320e2d3d3081d06fe227854c826306bc80f411b9fda253a070c4c101b64b8452440dd819604d2025c0dd00961cd49dd8fbe81ab2db4187404b81ba4f4c0e281bf02de04c408d855501aa4d1423080dd0d561abc95f83d11fae10341b1873107c64bec634830f01c1000e001804a856b000ca3d41e38006078a14dc0030f1909c60018752846f000c44741fd8e621a120e2d34501ba04c4355943e837f4afc0b780d5131905be08d8d1b0cbd04c608d80dd026251bc467865e8263046c06e80d5268a4f4c2ca83d11fae1cc434281d5081a103c1f184608237046c06a9345026205bc32c846082df155408d85a501ba161c3ab875d02de1aac2e3879e82df04c408d85a501ba161c3ab875d01aa4d1405c816f037e10142f88d5f073a15d20dfc587008105be49d84608263037408d858728c252fa08dc0dd026218c43168a33023605bc82981bf1b6651fc37e41bf81ba19f45368635037e42dc4e1859316f64e6437e41bf94e2495a0b7c0dd026205bc33f859514d905be06e811b1ad204c431894610c6a1d7495f8595045a004c0b7878514e505be08d816e826303749e9813102df03742ca93bb055a1d5c3ae81a514e235a473b92e307a20cac12c8013002a005c61294fd0f0a4bc433e849f161904c63ae80dd257e046c53881310d560c3c9dd824525c635a400b8a8c82630374971811b14e2037400b94fd002a1d7495f93bb07a209146b4840d060a17c40ab830f1d2a53dc2d6945282374f4c06e411180ae201206ec16f0222037406a92bf0e32069409881bf0e7e14041e88363023611948e690fd221a405438e90e6837f0f44088816f038a04c406e81bf293e11943d841bf8222035495f8615239904c60b7811101ba035495f81310b220f440df91cd055a0ad430588e5209e3eba0e2d3b906c6506c0e941bf82de04c49ef80dd034a43f488690151e9e160c006413182de044406e80d5257e1c640d2873f0a020f441b1811b04d647340df93e121fa42ec883910d202a442c88485e100661c7440090e70c7e495c881910507ea19ac0989100837f31b40d28b0c82df044406e80d5257e4d140b781bf239a07f20dfd49b0e7e07140df83631606044406e83d1276e08ac135840f081a15945bd84230f123a843c38d9e8463016c12c416f9a362834a6a41118222037415686350c5603549a2816e83fb11840fe416f82de07f6a39910282df18d43158460822305bc08881fd24da1cda0fec16f0c2a04420b7c0dd280e08dc98c931d06c6256a088c0dd01aa4afc9a2816f06c607f411881110ffe09c42309473131a440a138d2db228611342c48e3a822309c454792db1d4e4bec1e8914327fe103411d81111b360304907427188c251cc8c591892206190401d91b4846307f40b793450c2e193c49541fd82de037456a952d08ad05be39f80dd01aa4afc9a2816f08020746a4d81d282df05bc01d90a112b245642b08a1082df440c82a949b2239057e315855082373fac32f40dd82360374129815f141a197a0afc0d5268a1144a6d411b81ba0f4430a827281bb0f4412280dd02be035495f934502361cfc98c8501066a0d8c0e88405081e4bec01f829f02de1064636806f061e0c1415f92571b6613144ae41f38c7e00b435041d183a24afc08d82450e7e0d8c1e8815f1ad24c6406e9345098e0c3c1829257248a23aa0e8c11b0e7e0d8c19a850126320f4412280dd02be035495f9345007e26d41fa829f21b61064636816f098e01bc1878305057e25720b7c0b902dd05562d081fc8237035406e92bf07a24f7400a8591293e0914128815f0c1e074c6b48a6f06c64e4c6da916d18da046c66684c524ae41ea08dd34501ba4afc1e8815f048a527c0e9836327ba005453793930e6635a43078591061e08c41828c69116e495c32984c509bd037606e82530b22183c02840dd82360f440e8830b0dbe057c06a92bf0e320694128824508ca037452f8c6d1116424c0aa81f30a61055680c912d21d610cc0aa41f39a2e00b42af85a12666423a06ec501053e0a8c06e8a7483a31c349ae415fa9364c640af811b0de1057ea4d873f06c64c6458192bf195a0c3c02193b7048a07cc2b484bf076634ac8088bd72895046e2e985cd0dda23f206ac0bf01a9036e24d8497256103561e8821901aa47ec0e893d11fed035606a836304ea4afc9a280db081a4bec16540db855a00ec095845681ab046c06d8ff701b2035c06a91fb06c629bc0af41cb9d5e50fa0afc93700860d1497193b71ad60dec98c85650f09036e03c821913b201ec08d80db02161e240af848d037e0d8c0d2878704a2072c20692fb1619046e6f093d11e85036e10c80bf1bee073410c80bf0236035408c807b1bee015c1e880db22de28dc6d9889c849f1be45cc423d8b3e42120f7c4f1125102d60f784ed007625a401d814b091a0694156815d161213bc5af830d164e01c4128836d06ce02d438687dc83df00ec5048523091a00ec494827514161de49b788871042280458e8a03061a23ea0efc2ad0aa106c69b481b10176305c4d28e1f0f9621f40ee93e883670adc13a819f036631844db8abd18222cdc05387712a1203140669209186d06ce0cf82b704ea06cc2928b3d137a305c053877d2a1203140669209187906ce15b819f14fa2aa4561876f132e211c40f87ab03be) (ReplayFast.packedGroup 6 0x3ec81c8041206640541fa90310bbe00ec12a8f33168a1c7c9e980b281f740dc056902d094640ec2c083a51052228c80a8041206600ec3208326815b01041ff9032809f39146f34041809e40b407d8f9b00820fe48184041809e40b407e858901f63e6c020804f205a0aec81a84b7016640dc07d8f9b080640ec38f843b01fa16242a280ad0822104c81785a914ca13442a688fd18c102b6027902d057640d425b80b3206e03ec7cd8403207602b442788a104564052056c04f205a03ec7cd90370a8a100c81d80ad08890aee81b80fb1f36013c81680fd0a8a13e423183d30b1210ec201903b05760d1c2d4854d1b4e02b46554347a06e15141e9843b1616444ca088c548577346c07e41ab89fa395a07ed015009e40b421d81aa81f7013c816843b01f606ac80a40fb81f6095479940fb809e40b407e83f701f640e421d809d143e405407c903b0c8a10ec17f89b881fb40c480a803b010a0b243ce879301f640e407c824920060134a5b40fb809e40b421d85b905764052027c04f01f640e4324901481f703ec81d949f068e03ec81d93df1e663e6c07c843b143e258a07dc04f015b191480a404f815a3ccc027903b074609541238351207102b6027903b202a03f40fc89d5073e40e2027c04f293e3e6a027c3631e6603e407d90390062027421d90150232013c81780ad20160dec81d883d13aa10444b39002815b02b4147839e86f700ec1ce861512d5013e1b18f3301f640e480a843b013a046401d80f9009e0dec81d83990b0602cc1d9900b073a19544b543b386c63ccc80a80fb2072176c1cfc24920050e7668d8ede873303e4668437b813a0e8c21d85f9081d0d8e04e83a308764f7c20740fb86c64f7c07d903a86c73ccc07c9015039f00ec1de40fb81f63ccc0fc901481f746342fc8827109e15f42dc81cf0876405433280fa86a340b431f90030b420d446f98f9a86a3400c2d0902d0c7e405475e8aeb11320a3414788a32016355c0488e52868f00ec80a433984aa40e2193c7e107ea40c2192c2bd205a00c481d9039048e40546179002857b40e481d857907e240c481b85df048e405480186411aae168444f88a11062225c67085bf206a38cc37280b283570aec79990392066192415e81ab0cca0c941fc80fb1f350c9681d85792066192401d90311cba228444b91ad048e400a07dc0fb137106ae81c90330c9200ec2018f9b01f606ac4dc42bda07209d45ec9032857740e481982bb0cca2f6215dd039206603f4324803b08060fdc7cd9031010a0b243ce87ef05760ce415e42cd8076281211fc04b1631047608e8cb083fb1bac0fe86a30d524bc2118c231059a27c20cbcb13047e065a18dcd1b0c2a197c980849285ff346c33242f78e2a4b7216ec487162649da169cb31014e26ca10fc6170c1e087a167c1650fc90b360a5814f145908c60a5814d152905860219403009605820b1c50f02c60d0c387422b80761812083c275020e162c9fc410784aa041c068869e83db02fc1964107820e07b42f285ed27a6103201bc15d043200da0f6c5a504aa09d44a1858708b64f4c2ba867d179a24dc82e84de820f169413a89410456041c5e68d98820f18bc13a894128ba15bc13a845b0456041c12a894108a616941ff8f430b120fc4446947f1bc21d749708047242a518c25b89fd17a64f6489981ed228d08ae3ae82751282095406886f484034f4c68d949f28d61bc20b7c687094e40620adc6ad07a904e62bb830e825f16c41e38477004903765c380dd136d018e5cc83d100c61654263813900c6346c2c8946b125619942288b9904ea11dc94383d10b2a3e2ca1f822b0ad201840ad891b06b205bc0978945132904e60318d1b0b2251ac495866508a22e6413a8477287e00ec9438f9507a216547c5822b091a18e499b865f26ce08044a28139121a0a0c26d89ad003622b411880611236122c13b8a7b0d261a4411183990b8a244c8958dfb217d08062c88d1b0cbe199422885950ad2159424682750c7249942da83cd1b3e006c1838d5f05b20804118c4331e2e212c7b9420180c21032031cb991256346c10082cd250e199422887df00c60f520fdcd1b04ea08c40fd42cd87a22e6430a949b05a508065cc892b1a36080412282cd0c1a3fc44a484751e750b36a35939b07a9080668d83d1125604e4264943f0076022209cc275249a00e4369946b1219044622c8b98821b11640864035806a493465f88b30221025e2c18cea812b165404a867f0e1a025a05ec149069a01c204ac09501c21cf204ac09503ca038433f872f02ca0cc404bcde505b50256070867f012a1cbc0b280970662167416d409782ca07c445e89e123263d0a04ac67f01c202544ba88bd05ee1c34100832713c24b3c7a1409583e2038404a92ff11d102560fb83d10cfe04e407092b72a0602542f9830f012e02f4206413ba59e0d6209cc43101b204e204bc2f7073e1eec04b40e182761aa439889cd16b619fc53687350b5e36649dd82ad18e20c2c6b98a5301c104ee4e6859507a204ec3988c690cfe1adc0fe82cd0e6a14bc18e82cf0bee4edc6d6413b8cfe1654978813b059a29b44f1873505ba4f4c0258335057e1a2c11693b7002a005c2368f911d8625b47f082e91ade1ff47c442dd859a4d5c49542cd8cfe105c33f873115961b6c0fe86af14da1f7c00992e28597))))) (q (q (q (ReplayFast.packedGroup 6 0xeae01683aa873f131c62441d38682074a1cec02d0aad00263668008873300ec53e43018d5649aa010c02106010e561e894ce86f7046466643778f5e5462130c39504c10dce2be8ecc86c709fc560435184fe363a0ced0d11949017e21d947307c250440ce8565075e101c02f8757272e142c730934c80bf0f84a64805f03e232da0cec3e1033a1fdc53690c3123e0ec43878d1d08090476239811c868f1f643ab937a86731f2c70f81dd281a21f2196c8831c3e20543e08205099e0634282817d082a078a003c00702310c9e7d286f0864b0da4025836685cf1184a3981308533319c36e8f9505320b9a18fc0370add07be18f803b236a07bc4bd431f80763fa20f7c03b03de0ac427889fe862f1b342e48f2e85970f8c21c4297aa5a1a12126d1a925ba17343b040578d0a4b7439286f48037006c00988b300f232fc02b4239a20232d485d41059f2e039c01d8c27220e16449db800b035e04141fe803b21fa16449db800b0472330473b827d1e9e44242be800c847300ec87e8591276e002c886858327be00347a74105984e039c01d86390cb6442402081052219010632d87b30081041601d83d127be43f46a08f4e8083041400992cd16e601043dc41eb82762d9a086c03b16762814278810d166d017601d805d03970c34a1f40b580960b2a02ec98d006f00dc9ab8e96806f00ec502935700ba02d49498dd907fe02d406c82ad00ba37646cd8da904721f9401b803f004a04dc0f584c0816b02d40f382ad1b5200ec229814b8b6a072a05ac03700ba079c1568da90232366c01d803f0386072a02ec2ad1b52094412a803704761f9401d805d0d7605c457c405d84d20a5a01bc0d9006e0a3402e82ad1b5208e4167803b062e479c53e814b049a190c01d8a7d029602d418f424d849a002a05ac0e91ec602d4005431f84ea13b45ae431784ea00ec12a807b04a22ce40058b9f0296044c087950714f90bb63bb877316510b2e01d8b2c82db4f4c4a5413b84a20c1c186894b02da16549e9822d02323d0c93a8015002e116c8ff82cb1c8604eca1f42cb84a2252c9e9811908a6116c21d8595045a009c0099275277605b4186824507a2094c13a80e90ff22404968848d065a1c641b08731081a16f43ef83d3287e00ec53d8fe104ee111c1548ff905963f1a173ca3b09e22fd214cc54305ce22b20e9c18b1245064e490934282db0344186827519824ada0b0c16d28e5051601d8131826236640b041338cfe038435c413185323d64099901f030605148a2913f03a627c49e9813082c30a640998160828b04cc80f82991eb2440c1298245228205148434133995a04cc14c8daf062d04ce0c9813305d90886014857906ed04ce14c83a30442123424881332279012668d804882c3269c18b4133826619f40b043178442064e0c9914085db51fc891429984a2440a110cf590532407c18b90f12206010c89188d90afa09148438221009a055417689c517fa03a46b080610f7d0c5e14c901f22463d6446c8827112e20bc3cc857d005a440c18b9145048a0c7c843804d2166055403986df0aa60dca18bd12311b2209c44b86e519ba0c5a18fd10311b2209c44b882f0f32209442c802d048a12ec843913d009a42cca4184e900e50a660a0829922050c5e12290868533407c7ac818322463d641229467210d08863c788d88327094c88141098212064c22787350c2e0e3c0f48ffb062e29b2084c193089e185c30781090d461a9c33e894911d5042630b860f14da15d41ee86c102124fec1878b7283271cd4025872f0c2e183c2088221284a0c7c8e681930aea0f7472a8dd50f2207c41fb83fb25fe0cec88791111f8a446484087c92319064ea12831f0d461a9c33e81932226137447541938cfe19f435391cd0e6a012c1fb83fb0326445c7e2911505310c7e39a86170f8e0e3c0f484371caa0c5ea3086a717310b467fd8436859319e41ee420b937a253c4db8985134a26ec349820a81f7161407d42bd82ba002c118c2311de50aee15b8be48573057441c800a852f2f3437c4059805215e402c422b8cd2119a108c92714560ae422f41f98b0e0a5c352915a826304c47e441d38422475c6b481d326fa407c0d2822b03f24f7c1e886a51eb2448c203800d0bd215f44739140845750a49714211a7a6475a0fccccb2599073e2b6856701f505d60ae8070823b3ad428740fd863e22f2022c8330cf2011207dcd1b0bad02b668d80418c564cdc056933700821834403404180824cdc30987e90c1a0142020d3370ada201c3668bab0df601043158663087617e408e941f061a03de15b836d03660844168404181f64cdc309805101ee2f34a4f8041047648ba07dc60d266d03de99b862b015b183408e86630c260c5c028404183e23f72007c225001d002e80a80ad1f3640dc02090330076002c07b903b07e240c404285df01f609546cc8f3305921e6c3d188311152338446e8175206903ee020903307e240c481d803b20720af42bc8f33005224c207bc0fb001702b47cd902d00164f7c79980f7039e40e412480ad1f3600ec00593df1e6640b4020903307e640c404282c90f3a1e4c07b80311cce400a005d02d207616040568f9b007603f479980f700161daa07ec339207602b47cd8041206616e40fc83251e6503ee02083fd206502b60209033080202b481690372076) (ReplayFast.packedGroup 6 0xc92024d49f0516009e122819d02be010406d84510cae184c3068d1b004e0be436a8d2b079616da013c0f70082114420080db0c26346c531804f033a481c0af83f3009618341fe8657027a0c3c36f93a30d0a19842db83210e2216641e5832706ee04bc8b780270ade012477490191f8e43ac8909083217e020c1148125072e094486a8f53009a487a0cec15f00320c920afc40103a2013a09ec4d901ef03dc20080410c56013c122949b037a0a8a07bc15f0081036e00993dc80a308ec8a1404f8082185400c804f0082195c68d941f0082013c32b80510d0a1bec21d85f901ed014606d8041009e04f430993a3021a014209ec0410cae0a2206dc60d008101460208275009e10ec0d8404f8082346c13a86390bf20f4402880db00320db415b813b0616077c88791191f8a00c41058557009d04ee68d86390aa2057c156910f22323f140188e070aae167c84094af2221036e047804080a3010404780410aa20ab41e88d1b0c7204c42a18553056e0db488791191f8a00c42be855711ae013e840824b17f101169b8937b06cd01061e880db00a201044c6813b009e0b9ca4f813d008a101a09dc041009e01444c682530b220f44122825129364b3c098813b20023cc48128f99203215f412b413b80a201044c6804f0b224b3c1e8949b1c4a094c128824518da04ec26389b2827704c40ce813b10463d747b0906b1e7d04ee098819d126603e42c183a91f9a05547d540d587b23222027c25104a6010406d804f07fa07bc2c880d5106d013e06d805108c204ec20883f307fa10041fd81d5208e473426c804f1f9a3f1c79182b3104a374a027c04f218e454c89d8f5d225232d4014858319f9013e159882505c2374c89090bf223e02142f1804e85c33d847ad8cfb1ea50ace3c088310566379c6678f56856744bc65a90c083ab036c028860f08c204ec1fd861707fa1094213824503aa25cc02593ad11c2115c12e82859f263e1a0eac24501b60144230914309b104ee0288285027901464a5825102ca0754200813d0c1e02540c9858d07fa04ec1228a93126e0acc028830e83ab05b4128811881b74d5c20285f908264d1439a87c70a9a100422780db0d560c3c407949b00a6097443540db8a9a113c200841307a2183c3e39345080a20cc2c682e103aa401c06d81ef0d6d036e39a867d0bf2036c0298b3115561e945624413827a10161e887c70a9a10141708413131a31b2209c40508264d1420a844f0bf219d220ac335054e1cea209c4050bf24d141b682b71cca06fc33a440587a2100ea4d84c687f71854020c30d00810dee4c78bdc854f0cec38682b6853b1c2438388e7054d07662a28dbe83630adc0d981d91a6206c446d8aa883df09142c8830b04a607bc14e825100a31b7c00c856f00a2398c954837a80a31b7c00c804b0c1e097402887351f0d0dee11690a3002e26547c341ef8bd633fc531872d04dd006600c830d00821f1c031407787a2527c203404187a2010403b8617259d01063e38019027601dc02581ef05ce0104203804519b22a3c2a38acd04a242c41bd4045821210ac02240418f8e006409d807703de0b9c0208285821210940224041803204ec3e3807703de0b9c30b8041071e2b4c0f386d71255010609d804b03de2b3466c843b05ce09148a180410c06281a0f7c05d03dd01dea4d87c700320f4409e807684f700ec8628fcb04f6445a0e7ca6d1ff6395200cd3df0031019659b8b3d140a424459a401987a20062020ccc1276e131a00cd28d03d22d9c2c887c70032100c20285e50c1a1ebc7fd93ad1f49006694681e916ce0e342c887c7008215b42b885e50c1a073c3d783fb00323fec12c8065079e134484d4041871a16443e382850082186439a93b700ed01069db8041098e275c5988a4900764b82142cb67071a16443e3806308ba186439a93b7098e275c14243fb8bd2179430681cf0fb233041fd4405a51a07a45b385910f8e100c2b685710bd2179430680190fb2156c17344038772064c3af43fb85ce51cc01d8a1d16750a16142803b12ca28745a742858262397c142416f8d0e05bc89341938b0e346c1fd81930dd220da1ffc56f21f50fee68d827d12a50a765499143053a434c23043f98d2e05343a5943287d318bc34f863317990ce62928338828f051c9278d1487bf082428c8d58876f0edc71743d98ace15c42f48dd4809301241e891292296128c12893bb048a3d740ff946721150126377804887af190474e43d58b5203ea1e4c5a701f50f1e30f8d0a878309d482b43bd9396254428c89c887771b3c37b43b9a7461bda1dbc8650a090d8e466878b0521071e1b381c706d90cfe35286ad13c50cc60148362838f4c64563408f811e00d468d8da0811f346c5cb40359a360cfc9e98757006a18aca1a808f285a012c99782ad1a3609d403086391ed644648878e6d21f60914478408fa7a600d49fe87570c5650d401f8275011e0cc40618093055a346c1168be1142a27da01ad49f006903f607e82d8806b18a401f8275197e00d40e386271a36199438080b908b20804a358a22806b18aca1a82ad0c4e346c943803f04ea19941fa8cbf0a224f4c1d980610c721a2422c83ff006a31b40cf914b2046453c8a69139224e43148998f5b0056177c113859f12e2175434688128767346c32f93d30a010d2e1a6834b14f9)) (q (ReplayFast.packedGroup 6 0xcca4f910b27c24424123801b20fe07ec4928130827b04f44f2408b84ea00040f781df0476022c38c811902da076c1e881f3847e0154884910b03e63d3a02ad17f00aa43f2045c1ef0002046411d808b03d607bc75f423f8076480459c423b83de0004191416584ea05942c892ff0d31086e0b486c5046e19cc178420b8cde19c411b41ef84a207ba0fdc63f0aad07be9ab83d1006e09540008275048e04c48848b73221607bc31f809b813629420f7d0fd221241fc885863f1095077e000808883b700042c592cf143d020e00082750105075e53f8ffc83ab46cc62241cd842a4f6c95141a180f2171a0cec93d0459066601d90f71f8209fc85c415f80760aaa08ac11504ea346c03c946b249a00e4405824703f6288a08ac0791a3639dca73405182be066402893b31b2e11cc0f3875503424e547db943880a34df486481991256014402586ad022a086c0e6947f081e01e430c4051833a103c1d18051003e01ea028d37d125606740af80371d5a432417385cf00a106769be892b004646a49bd83f70805045601b937d02be045425b84bb2a1e103c3ad807905cd04569be853f1256012c1df868b1736057c01b8ead219251946bc8f6b0df62dc42fc840f097a3c8408a85cf1565057e1f08ae7068e101c25c81bc8297291c61b84f12a5230ec09cc19906fa42ac0f39394824729442748c62822b00dc173410da2860b9a083c0790cc9038e9b380e281db10ec06cc07905fd035e03c8d1b266d01e60478d1b07a2008c03c80370c723f0c87e803100c902b62cf85a12149025639785b2811300dc09840799a3601e401185b516e501e668d8aee80cb43fc8848e2921f9007600e8171079d017634f829680a3197419f8e86806f00dc02e805113190176028856f015a0432028c05100ba533419a830d0c422a1c35a8d1b0076077c5028b3714fa352c5418b3d160a10ec2fc8a9909da0194169887f15f101760288d1b251e008c1c88e9680a30b34028803b00ba025403c8089258a0d841af8b3b14fa2cf41408ec327e602ae43f8b3480f3017404a8079059a00ec58b80ab073200ec4b18b3b01da2c3a055c03b0096076a04ac051150e022203cc05111820c1c1c88078811300ec59b405d80762c12028c051007630b2028d45b03d2079c028854300760ab42ad814b0545014601d82ad0ab6014496d8a2100ba3a5c095805680f325ec62e402d9ade2e9a000c02d009600b40f5810716320004229802d03d6116c04a8139006e035c055802d0d560574345928310361ff41e8816f00f22adc0918a4880f305bc5d940018156114c01b810707a201e407490fd1e9e00040058345221643f42c08f4f04b216d45ff84e7011102ae22d827518ba035c01b802d03d6116c055877b009623b41c3881b0ffa1a2c5278bb902462af2055c0ab0059035e22d80d703d6304206bc1eb148207ac759802d03d6116c03c84ed01ae0344a91853e81af07ac3558c0a815707ac083823e805b07ac18f81eb214607ac08383d100f203a406b910b21fa3d3c15d90fb005a16040d28219017e0da40ea81151f860c4441780d906a21e8c85d80ab2a06021488040d783d6116c21d80d7033a01e40f5836d1ea20f44074818300e20574246815e81af114c03c80bf238624dc06b81ed08b601e426f8b990d9e136c1e6834301a1057e12982452345041e0b280230b22527c9db81050016041c53e85411609041e0af8023237201e408382cf049a075c12c93dd16b643920ebc023237201e4083824d0b222d9c0b2845b04ea17343ea85e908a6100414b89371e86075c5d281ef181a37bc23c828309bd07bea34861d04f5041e0118107271107568c088c71e4907464a38bdc83632ba4326409b89da3172017cd1f013500ae0158f3700523e82015c02b005e3caa0ceca5513e229041c58a4e832b0ad411b8bf10dfe4dc462a415f80f207b20abd195220e19048cb41458ef60bb45954113881a05149a3407b87a201ea087c3bf26c6145c52684e7189502662d385a508ae347203dc07b0132472c011917880f7092403d410b80762ce48e68aff0722145c4bd407b80f602648e5802316e501ee098803b1a3609542c5810b27c201ec7f78409239618640258a7d238e06bca4d905082173dec2c590a702620ab486f829f051e4b3c098803b1fde287c27040998bf204c48e4866507ad01ee8bc81310bf200ec13982531d062ce203cce7704aa055c03c81a51cee116c5cc83d1216101e60af807908b613ea03cc15f2372057c3e7848d02be026403c807b021e042c089845b287e00ec3b4819507e20fcc1288b0c82bf39dc12a815792961be20a3c33b21f504de23d8c5e806f00dc0f5856e81330f4403c807b021e042c089845302ca103409b809929fe141c389413788a6103404c94ff004a04dc23f41458bea523209ec04b16ce2e4c7c8409381263bf209dc41105cd04be310815d156e2ecc5248149061a002a07bc69f0dea46a414b931881b708542a54083828a2ce2031c3390ad5013e0ae845f0015012637f8771041e06341aa851f076e2bcc0138147036d01060c58209069a05a41608a8507061d043a1880d03a5009e1db850309f248e2011c041009e3c3c03180411a36009c09e804f0c261834025949f06160c342a8935f15b6189c02483f714c6428c1f781570276358c28492890046) (q (ReplayFast.packedGroup 6 0x3347008b38807f4d1400f8c570f8e2944609803f18ca009e03f8027187100fe35580f7004616bc5a687da803f017c01f8c65010641b400f403f807e01442658c4f0e1649e4091403f80a2132c627803f18ca1c2c09185af0d56008c02e403f866a007e00f803700be020c609877123da207c3d5836f157e081c0288a6b187203342658c4f091a243c4888a51024605ac01f80490dbe15342a781e32546027c05181e5031606240d4806b0efe4a245f98825112a4dc4a6885c507e20f9c47391d281071f1c028405fa68a014600f80e9006e0b9c0288c65003e317402f890f1222199c9b98abf00c62fca028c01f00be02240288c13257e007c074846101062942046c0231df50146028808d18ca024e1a78bba811b014419a8c5d0e1649e41cd405198ba01440468c6507c218ec73f408d80a2007c62e82150efa00dc1c2881f1106017c70f8667157d014600f8c5d042a1df401b8385103e1eac441805f01d230e423093d5013a02346328e1f00a22afa046c04b18ba00dc00f82150efa0e1440f87ab187211249ea405f81d2017ca39401f937200040f58c13011a31947d8801e811f07bc0f6408d937229440ef81ef0002045c01f401f83d6304c0ef8c5d003e2eec55f8a510e16077c0f7800103b2139c04e811d189d020e59c8c5d157e081401b84490106017c19c951f18ca1e9c3859299177613c41ab814918c606d493c818b1325017e074843b0fee0f8402f94111cfe1c2c3e9847301c5020e06281dd03c2032c5c48635010610eca644083840a0ce463285ef17760d5c0a481b50f7a230440186bd17bd01fe55f82050a3e063401b8771007e0d547178083103e26e43d580cd1bd64a8c0bd8d52804f00fc04189b9041e1dc401b871906fe41b41c2881f0f562afc40a88831c3e317403f810300d6012405187c1121e10445358c570a0a009c28f921d02860cf203fc0cd019630e45c4844f14d610d43048c56809300dc01f87710e320dfc836808313723b4c03f80cd187100fe55f803f08e231740ec8bba807f11c404e820f0ee200dc38c837f20da0e1440c88b9103e2afc62e84ed09e2311463184e7189e023401f8c5706fa012421d816114ee51ca046c20f0ee200dc38c837f20da0e1440f8abf09ce313c2788c6309da311404e843b06de029c4dc81ef009229dc61c837d065a315a024c43b041e1dc401b871906fe41b41c2881f102a2afc03f809d0092029c4dc81ef14ee38e462e84ed09e2311463184e7189e0df470b812718ad01fe1078771006e1c641bf906d070a207c3e08abf05ea29ac62e852503724dcc5f940498822083c3b880370e320dfc8368385103e205455f804918ba1114535884d18ae20c42828de3004d012621d820f0ee200dc38c837f20da0e1440c88b9103e2afc27684f1188a318c2738c4f0d9e00fc62b83e101e211cc289403f902a1f04107836f031a4f2c024817d01de078a019c07925f20b42007c08b27a600fc03083d1259e15a400d8037006609149f0949f011e024c8b08cbf13f2030c4b0808d172631b419a8389061a03f41cf83610f8e131c5248489130e1d948108f1716963dcc0599027001e4072019c03707a2022c03093d318da4f8401b949f27a604ec00d810b060e025c38c8037048a09449678569293e4f849e983d11116022c030803f016a06940618b9301260dac03f82d9062200cc08f80a92032420c89090dd21d616841cb8adc823f0e4c1d288252476047c4188121027a19b4194900120121684233413d9e9a43bc85c907d19720e7496a88cb29490486813832921ed00ce059912d1ec2432c8478be700663a041c9804d044e327a05ac01b02160c1c01b8251293e4f849e983d11116022c0308121016a44b2090c245259e15a41e8949f00c204f411285a102ae0e4c1d2884b1a2e20b4349868d0f9a17ec813914d110a372c09082d882af055c054410b8e3200dc00d824504a2527c9f093d307a2222c045806106da0694636813b027a042c054912d02af1c7c893413da11a423c38f9088827745448a9871f2295042e11283a5105a0e4c2d0884b1a2e02d434687cd0bf605547af40b5816600347b04097806e006c122808b011e14f4086808b007e549c2a7401ba59e15a42b3856507a24f84a4f808b00c2023c9e9800b003600ec59c8b9f07ea055c0ce813b03b645fc8c38033012e209491d8831016a433c3f9810b051a0a3c02593191b764254730813d048502d6047803f011642d405a88f883b700ec1eb917d11c646120ced19d07ae466a09dc71901164f84a4f801b011e00ec59c8b9f07a200fc1fa815700c2002c96785670e3e45fc8c38033012e209491d88310216433c85a819d21420b8c8ae410b80761fcca52828d0215006e045806100164b3c2b4856707a2527c047803f27a6442c73590fd0066006c1c890b503b6024c1d68825106204ec11c41dba17643f4735910d2216002c0d2804b06be4c2438e90e72356495c16b84c5280a266200dc3d121fa022c03093d3293e4f84005888b00363d3c0ed81a50019076ea4f910b007e022c03093d307a239ac9f083250622006c87e800b221a3d3c23790e7033a42ec2f0888b0756209c44b882b11562094418923b135608bc019839322120db406180930e3201fc11c86a12416098c31e86e10b7608ac149401b8116018400583d121fa) (ReplayFast.packedGroup 6 0x124246803509c601e432f8629266e18e401b805104a2091402e838f287e003c1e88065055201fc8418fc71ea6191c05280a700c6170203fc0790c7200dc4258373211a3eac111827f1c3241da032c0371f9a422c8948f5d0c8e029ca33806389e22af202ec04f004201440138d1b115a01e4943803703ca0e2419786e70259014668d8079250e4cdc946811503ca09645e880131c3208b444883328043013c024848d006a346c03c865f0c5251ac31c8037060e35cc010838d25be0f440078e2500c9013e024848d006a346c03c865f0c4e041c21d946b266e009c01b8137009e0c1c0b9928d1426079c72f86e70f09013e024848d006a009c68d810708760a6201acd1b00f2197c99b8027006e069490392e5138650fc01a8d1b00f218e453d83d104a2091413b8ae5073a057a024c027173100fe0138d1b00f2041c943946b0cbe189c0d08110804f202c013804f00f234bc68d8aef007e0124031805d06160144076827500de0dd403c8037239e236c10089b701a630dc6308bdd149e49a4311877128620d3c0b4806d026a206c40f8817103233a4401884903c61f9c45c822f043651b48ab818701020a441e985e3076a103418b83af032a22343a48c55249e063c2e840639016012401f804f00f200dc17f843b00c601448e788db2362293c630834f07f1018e03c94bd28dd017e0ae823100e1017603c8d1b29ce346c03c86a502b5014601f804f00a2036421d81b280a309d4027806f0616012401f8d1b15de009c1ba8079006e01444c4805d011219746c58d5d06f6186c31386250dfe146c3b8943102a2205c6c382370d92312a02ec43b00a209d4027806f0616012401f8d1b15de009c01b90a30702207c02f805d03ad017e4248c3718aa2f74527946d02d206aa02ec0370092013c01f90a300a210ec68d8aef00f2043c9c093e702b5014606c8201219209d4027806f009200fc68d8aef004e01e401b843b00a20174941881f09be33cc4249381074214841a18a6918622324206405d98c2310c5dc8a4f0d2e0d3ca18814d0e95014621d84f7034a09d431c804f00de0c2c024803f1a362bbc01380791a5e1b7c01b848d00a231844db8a25186e2ee45ee8a4f0a561dc49348135286205a443b886f0052207c40b8e570f46225c3f38081016217149df827f22a1014601b9283103e052c424946d07a64dec2068ae7096e39f2024c03f1a362bbc02780791a5e09d45338c09182208040248aa900a23db4864805d0616234459082fd06d209b41ac405d877614fa028c275009e269410a80371a362bbc6048c172756009c43d884528da0f4c3f393bf01961dbc06d804915522c84851827f1d72237c60786fb26f5012613a8639009e269410a80270c46032c60b8907120a00dc0d287ad1c3e484419c852500c6021443d887d1102028c3f392990f524efc95185e306c62e9c15b938c807f346c577804f04ea012c02e803f0092302c6078a6709ca2aa40c6802704ea013c4d280cb00962aa401b8b2100a25482024c04f04ea012c02e803f1a362bbc01b8049157a046c55b8abb0a2a01449b14049809e09d4025805d007e346c57780370092362c34e876309290126027827500960174013805f0196012202fc9b3136e258c29180ba80bb01e43559199141a071a024c04f009600dc01f804900a2017459b897726c501760c68037014e1a0c24c851d18850146025825c809331544bb80bb166900fe03c8d2f24d61c2c354873d02660bf41b340278c72013c03c8d2f1a3609d44bc8b77004e2e340258a8b15de2dfc0288b87087e00fc0248b850a460c045c04051872a06b44b740278c72007c03c8d2f009e2ddc3b8827512f2084c68d8037020e10ec5b4834f070a207c4418a1908b22e1c70f803f09da139c0138a8a809f346c03c804e807f007c03c8d2f1a3600fc545851900922ddc027c30d28d61bda024c01f00f234bc05d8af4807f007c03c8d2f006e012c5c685170c42236c5bb402797062e0409c8b84803f00fc9a28027003e013a013c027007f007c04d8c44804f4d1455f8027007e0c346098023003e311401b8bbb06da0d9c3b18c5724d6068c9b880e103fa540c570403f803e492c5284027803e31145288027157e13b49a28c5c804f2eec00f8c45004e0d3460992c50135009e00f8c451776053c0d28174803f2eec0248abf004e017400f835b18ca1dd40468cd8803f014400f803f0092419c01b911680bb014400f803f0092419c55f803717e60d0488b405180ba014400f8049157e00fc5289067006e2eec6478ee480bb01444dc801f009200fc833803708923f2a028c1eb004d0126013803f18ba2944278862118c5009e024804b007e3174609877d004e26e400f8c57157e063483388d51671012601389b9007e3174609877d042e007c62b803718ca1bfc28b80510092024c8f6923926c6207c2fc843b28e62054a14840f08160ebc1e983e307ca294427f84e71e5a118c62793a31975014601f8c5d003e315c6328517004e304c01b809d05ea02e40608b3906a64d8ca398a5109ce3cb4627920f0d9e05c47de84da809300fc62e801f18ae319428b8c13042e00dc55f906d076e48e49b183d30bf25272013cc13007e007c62b81ef14a2023c0138c6507821aac06880f6807f4d5c4dc854d007e4d1455f87c71826224c21d844f1872)))) (q (q (ReplayFast.packedGroup 6 0x1cc4039803d00f21cbc3ab82530cc60752039c15d00e501e621d804b0d5605744cb85430e161c3439886fb0efa00f40388077006a0c641c182bf103e220c03c83df017a296a03cc6a9250a1aac02589f3153e41942e54077947a0524552406f983a2b440ae80bd14b900f619b834d154900d60e98a61159d00c631c8144805b084c01a401f844a088200ec5790b35006601b8d30801304bc5914005804600041c880090046007400c8079049200142c286f50d961b344aa91ef2902001400c825500460d149708a2c803b006403c80fb0132000496280cf003201e412480050b0a16e42fc892123de520400f8ba716d2022c109864a800b008c0048005006e526c7864019a93e0f44a4d8009098e008c00486f900f2093c9f980cf020a1532004c0190012012c12e80090096008c05c93bb1cee1cd403c85f900e22d6401689f1140a01fc00f877b03e9002603c82fb0326163401192dd271200049a280090cf225546a18ad9003a0adc1ff401da1a60a82002c0010062001433f801c800b00e401880050b224f7400980170a9e0b6c0f3872b00461ebc86b853b060500c62c8891d268a49dc011949f00f219fc06783d1293615342618105057100760118005127e15341fe83f3089e0f0c2b184bf12f9001601180050da2064c37a400581f6008c2d583c914520c0a000c079000a347473180012a2e16147d1803d010603241e8808500de10ec018825f003a2b3403b401d83e20f4407d801d0c6e101c04984c680df001403c80012a2e17ac04180c925b60f4400c8e631a3a00f42dc8acd011e01bc03c8c4518862e04044861f2192075c614408f800a0f4403c8e631a3a000401e8402811301e42fc8c4518862e040bc89970c3e06c46108c28810b001403c8001010603241e88e631a3a00f42c280fb01a207dc04a8075142e137a041c00500f20004a8b85eb003246ec96d80dc80ef007c7ef8082800300040428079000a347423c8427085a01da042c001000a008c05685b5010a008c056807915fa16448ba80e2810b1644018c0790c3250dc13c4001800a01e47318d1d000200c40478401010a526c0de40858b220362018c037000a01e406a80c8800301e4044803b01920f4400084011b5602a2000c079011200ec064800501aa01e4044803b0192000420883f3017e452c7e591392266449c042857d00620ea441287811062379c65a83db1eb643142ec809704dd02fe0028079011200ec0648e631a3a067c2c8809580f203440f883ea811329f403c80bb167200142fc8b3d006e01f459b80c9042a14940008da30c3e2bd2002c04b00f202240648095000a1c141ea80d301be02a407d85ab0046035c307933d08ba309c0548a7d068a014a044c005012a01e41ea803b017e02ec0444005806e001205fc2ad00f2008c00080d3085e46ea002c079019202fc0008023015a183c30b80050e6616cc07280d318d207c40f4879681cb008c05680bf00f20324000809501ca05dc49540e58ca624aa002c079019202fc0008023015a001430786170096463c1c680d303e24cf497f8146817f01e40648023015a183c30b93ff19663fc43428425085601da002c61700f2008c39a83dd059219fc15680c90c6a02fc5538004812b008c07280ad0c2e183c10f80951f510396011807904fa03da071c023015a52bc01180ad032e4ffa044c08f0111037601b80c8815b00e412c40018c6a0394000402b914e228441688970b86167c056802b0751036e86a81ff1a2e168479f8183200100fe01f839481b315d453682ca80e728ac5f6807080bf0cec02f403397d601ca000c0010065035e000810c81a7000416840d18002073a066c0010779032600082e68187000452b40c18002084205fc001021102ee0008958817300040c040618002018205ac001062502c6000810080df000403740a980023bf2052c00111f1026e0008926812f000492640938002504a047c00108c102360008938811700044c24083800226ca040c001137901fe000893480fb00044b14065800226fa031c00112a1016e000899080ab00044cd4007856e0a9c39e4001800207bc08c816d07a2001c045849d006e07bc0008119062a02fc87d81650675001e0ef8275000e092402a803703de41fc8858cc31e9d001e045805b04ea2ce424e81df047e07bc00081f3000e43ec1ae835304322ac202dc1df04ea08fc7a5403987a207bc128803721fa091c01c807d00b6095488483091cee442472f910d0952345a02ece6b16190146010801e809f00dc7a8404987264bcc8c0403f80f20eca013c0371e9d008668d810708b2346c083843b004e00fc010831b1951008601b8021004e346c083843b007e236c03c946b250e22b45cc892b0a2e1a0452684f118b100fe024804b18c20124010802706fe0de401b8275136e084c1c3881f0f56206c3fe8c5f17720d3c34982eb05d20504092803f013a06f402794f10205013e010802706fe0de401b8275136e084c1c3881b1006317c0f080cb170e48bc40e822f288e2f7201fc021004e0dfc1bc803704ea26dc1098387103e1eac62f890b121200fc07f8ed301e6031406380c9245e20740e8921e80932af4010802706fe0de413a89b701ae00fc0538b36807f00dc06e4035841a2902010c80b007e0084013847c8043346c0838459004e346c010804f04ea) (ReplayFast.packedGroup 6 0x209c41488ab112e228c024805d0c021a542ae404980764064014857f0bfa01242dd8c6d2415008601d80230052010c38c868b04a6017c81280211f3209fc12883d105d63cc48e09019048a1fec35090010fce27549618f648043010c011805f004201c202fc03b00520a1c9e98f988087012c012d3bb00b60572010c04b001d000659e8025182e0004630808100a200845618241014e2bc40df8c3c804b00043e38c60804300049a28c6080030fb4000830d14aa150ca2d862103ce2b0c15e802518b60df403040118dea1bdc35286ad03f2392a000c0110002010a008c001182e29541f6808100a2110c01b802119d900060288081042a110c52a8c17167a00dc941881f0f5601945c6854300be09140288081042a110c52a8c17167a00dc941881f0f560fb424188170fce018c5f18065171a1f0440d880302fe060c676806b00da01a436f85431232245c00583e9000202c49ea80c503ba031c61e806f177e004411782f305de1d3c36382c3267e2e3c3c18579245900461528067002101be56182b7036900468b790a30122331c1b48fd48003295401b808100a2110c60b81830016085459e9283103e1eac1f68483102e01945c686cf02fe33b4276806b00da0dbc2a180011232245c04e80a1014e03ac561829b027205649eb8c5b0322063c5fb8011105e0e9c03d810504ca32ec48681c30972044a032c9f51b8a09fc1a440638102014401b830b1626459c117939d1719009602880810a322cf49b28357177d0086241817100a21de42a18081041a008c46d928315364dfc0e6881b013a07840658c3d0f6a2e340c28141035e2b0c6b480750dae45ec1e28021098e10341f18bcc804318d41d783b10aea255c9e6802507c609a4010406198a6139c630402f8b7208bc0564021804200ba02fc02101ad01760108c4480b3008459c4053804202ea00fc02125210076014833500aa44742bf872105ca09147cc825320020a1c812801d0072007c02991c100b204c402e8607114e0fc43d08f0880bb177c1f8901c803b01541728335223a094c81282452002168411280291f320a1c6b287210afe389480c805d07260ea476385570d1e1b8c370801d2616209441785dd04e2094490b87a30fda007c0298e03258602ba02ecee92031016e1e8804b2161006e02587c722c1000e2dc825500be094c88e801b0082092402e805b0bf24ba41b880e70005017624682dd1715000e013800b21fa3f0c85d800300b9017e1298f0c80b700140144055a21a0f44896805522a615f405982511ec20914847804d030630aa02ac2532219011e2f0858124aa0eb2014c02900723d7a014c02900c6016c0234029805201548a886e522a9011e02a908d00be01847e7915122560aa40238cb88053442c1e8912b00be01847e7802900aa45441228fff2119018ea3f805fa216017c129915080bf0f4415480392256409c69b882f0f323d7c02d86bf2119016e122910a80ab094c88540478b4203ac07a80f9005201341128e1b055244ac1c98ee9118e155c6158773104a485c11a823302d21ca445788b51006078c91581291c0901162d0823c808700e40134041863a0b5413588c1064900fe00486f8807b173436686f6806b002458c402b80560024011804b0e721c34186919900bd00ae004829d0e75007e7b082e51e610026354822d0086011c004803702dd0026355803500121f7402582bc80131aac00f86ab025e012c00480b90d521a8c5368005006a1cf4070833525e2278c4088c4517021d7401e877b070a205c3f3802b00c60194046934b277e08bc12d854f03ca079c9f7830500aa010402d402b8d5604bc02580b902ba1aa43518a6d000a00d439e833513c64bc401f812f10222e04622877b070a205c3f3861b119a08bc96180cb103e1eac36f871907a207241e382af28ea21e47008579013a01a4691840d06ca00aa004c6a90d4629b4002803500121cf419a86ab025e4bc44f18811188a2e0430d803d00961a2c38c88ed187e310c3bc806f008a0e141e382af00c6207c40b8579019651d43d587e702060cc41484045866a4db440f884900e60334032946d07a60112039d36d10361ff40659475035e0baa037c6ab003f04bc60540098d5604bc605803f00121aac09786a30d524bc44f18811188a2e04536804b04124db440f88170f821f9c00f8065277e096c0ae809b00e206dc99180e1030e4fbc02a401f807e002435586a30d52278c622812f25e220449b6881f0ef62e040a98a6d0c3600f4345801f00de4a2c0dd80c280df029c59f401fa6da205c3f392c3044e23340658209103e1f049c688490f5620843bd844118fe2bc495189a1083a25fc0e085e10146027c1cb801f04c20d8c3618703058e082c33b403f8d56012c55b40098d5600f4097804b00120d2c55540098d5600f41a68357001100f63558bb2806b1aac5d9870d0d5604bc0258035007a2fb201ac6ab00961cc40ba86ab025e012c01f80351012205c3868731043a21a4039403f806a202440b870d0e621aac097804b007e057405c8073188a00f43bd807101820e1201ac70b0e1a1cc437d86ab025e012c03c806f02ba01cc01e807100ee00d401f807f02ba01c4060830b21f501fe48a8a3880f31c3439886ab00960574039803d00f201c404d807f22e2110c622920529a501fe02586ab0e1a)) (q (ReplayFast.packedGroup 5 0x4eec851828500360002006c3d100720914011802921aa036c2c08c6d029a4f4c0094005800a003c01c83451301001600a800500720072002c0050df200fc88482bb00720f449dd82a9034a009c87e800d00150076007943f004e001c59e8b21140a428c5d4943303061d2a009c0391e6240947cc901900264602008c0110039007e133801c80330a8400e40018002003c0298af9166e0da400c8ba50a2e02aa00ec00f15e9000e1e8800280371f1c011934522c1005e158861f0fd622d4466802f0ca100560078b04800f001400a800700562daa00ac005002a002400d4015802e1f1c1878015089e4d1400e85cb01c22c6200ec00712f9005e00393450579001e01b800f00b24d1453e8015002e002421d87190f8e113c0188007003a0cd4597807d1676281447a8b21298e28c414a806d08362bc42748167013e0982003c017000a1f1c1e893450072123438c800701c2403c57040078052003c003910f217a4eec7718046803b00141e8873d278e1c242264017800a257a00ad3450f8e001458c83d1000a0712009c24502aa4002007c005007600a400780010bfe0142007c03b000a003c0258013002e007400a854f0f8e080c5d38035177a13a4043881f0f822ed45d3854d0876153c10184cb00a22a540458bb704ba2a6c0c681830369007600b8005001e007438685af1f29007600e800f00960d9c0158f94803b003c7ca800500121cdc18691a8802f0014007804b0076057400b84eb001212b40978b18802f0014007804b0f8e2c640048bbd002e13bc5d940178096057401d800f145e0f440b74015801e28b2009c00f009602d2007c04b0026016c118800e8027003c0048e7707a24f4c2ca822d0026005400b87310e6a1034207802504a6091400f8021003a540a00fc03b0e6a00a439880e11206002438c827702be066453d83930b02374c3508825105e17f43cc801f155e1f4c2468032803f1cd401d815f1ba620bc3cc80290e321a842fe88250b020e4c0708199081e10340048141003e1adc2ba848d0be200cc09f83ce8067485c1148033008a05244448ae5058a08d200fc7350d4e19e433e8ed10842007c2148162804b0cac0828021a62a19e433e87131da1005e002800f1cee0f449e9803b005200841228d810726160448180170752209401290e9009e3f148408229024a2754026819a804b00ec16f82871f8100869e984a0802f16541168017278e53f200ed2fb0db21f0a007c04b004a002c02587190076008c02180290042016c00e803b001e02940d3401d8076008c01480550afe00747cc8fe100e2094412983d100823cc478b90192026374c114866d1056) (q (ReplayFast.packedGroup 3 0xab4158801900ae003c0954003801e00041868005002a001c5078009007e0d14001400780020c3400540058002003c0e5800f287e0004028800f0eda1c64310838d28b629f41b581e905ee00142218e1f1106005c00382ad00321a1400f86cb11ce3bc41dc40078072001c0078a04800b00040078621002a516c0f4800d000a05740958010801b01440078a090562002e01c8007a5c20d1471540058002003c504800b02924b9453e4001806e00141298005001e016400a8245164201f40168a051722206c3fe8001287e0c3c59d80071752428c27482e9016e2cca000c005002a0f4401c800f140a091436f800d0086) (ReplayFast.packedGroup 0 0x21f1c007807d001e50fc0288001061a516c0f4803d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34618 : (runProg 6 (evenMask 217) (s34618,get4 s34618 0) p34618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h44 h76 h82 h84 h86 h88 h90 h100 h102 h110 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R Z7054 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1966 102),Z5703,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2774 u38 38),(R Z6364 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3761,(R Z7309 u88 88),(R u1 Z199 1)⟩,⟨Z1090,(R Z5083 u86 86),Z1090,Z1090⟩,⟨Z2122,Z5834,Z2122,Z2122⟩,⟨(R u113 Z2952 113),Z6536,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z377,(R (R Z4332 u36 36) u100 100),(R (R Z7504 u28 28) u88 88),Z377⟩,⟨Z1390,(R (R Z5328 u86 86) u90 90),Z1390,Z1390⟩,⟨Z2317,Z6022,Z2317,Z2317⟩,⟨(R u63 Z3128 63),(R Z6690 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z576,Z4812,(R Z7651 u28 28),Z576⟩,⟨(R Z1627 u28 28),(R (R Z5466 u36 36) u100 100),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u49 Z2547 49),Z6144,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,Z6854,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R Z7089 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R Z4961 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2006,Z5737,Z2006,Z2006⟩,⟨(R u63 Z2824 63),(R Z6398 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z250,Z3811,Z7351,Z250⟩,⟨(R Z1179 u88 88),Z5127,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,Z5855,Z2146,Z2146⟩,⟨Z2991,Z6564,Z2991,Z2991⟩⟩,⟨⟨Z406,Z4696,(R Z7523 u88 88),Z406⟩,⟨Z1480,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1480,Z1480⟩,⟨Z2360,Z6051,Z2360,Z2360⟩,⟨Z3195,Z6716,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z4847,Z7690,(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6246 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,Z6892,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,Z7119,(R u65 Z68 65)⟩,⟨Z960,(R (R (R Z5002 u36 36) u76 76) u100 100),Z960,Z960⟩,⟨Z2040,(R (R Z5769 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2872,(R Z6450 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u102 Z291 102),Z3854,(R Z7402 u88 88),(R u102 Z291 102)⟩,⟨Z1236,(R (R Z5155 u36 36) u100 100),Z1236,Z1236⟩,⟨(R (R Z2184 u108 108) u110 110),Z5930,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨(R u63 Z3025 63),Z6603,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4748 u76 76),(R Z7549 u88 88),Z459⟩,⟨Z1506,(R Z5392 u86 86),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6076,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),Z6768,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z705,Z4878,Z7731,Z705⟩,⟨Z1791,(R Z5562 u90 90),Z1791,Z1791⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6294 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3456,(R Z6946 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3726,Z7151,(R u65 Z128 65)⟩,⟨Z1048,(R Z5040 u76 76),Z1048,Z1048⟩,⟨(R Z2081 u100 100),(R (R Z5785 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z6492 u28 28),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,Z7451,(R u79 Z343 79)⟩,⟨Z1295,Z5186,Z1295,Z1295⟩,⟨(R u44 Z2245 44),Z5990,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3073,(R Z6639 u110 110),Z3073,Z3073⟩⟩,⟨⟨(R Z510 u90 90),(R Z4788 u86 86),(R Z7584 u110 110),(R Z510 u90 90)⟩,⟨Z1530,(R Z5414 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2521 49),Z6108,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3259 127),(R Z6805 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4899,Z7817,(R u15 Z735 15)⟩,⟨(R u102 Z1899 102),(R (R Z5615 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2707 49),(R Z6336 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R Z6981 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R Z7068 u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z761 15),(R (R Z4948 u76 76) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1973 102),(R (R Z5709 u36 36) u100 100),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2779 u38 38),(R Z6374 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3765,(R (R Z7316 u88 88) u110 110),(R u1 Z212 1)⟩,⟨(R Z1097 u18 18),(R Z5087 u86 86),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2134,Z5841,Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z6543,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z383,(R (R Z4573 u36 36) u100 100),(R (R Z7509 u28 28) u88 88),Z383⟩,⟨Z1427,(R (R Z5336 u86 86) u90 90),Z1427,Z1427⟩,⟨Z2339,Z6028,Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R Z6696 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4822 u90 90),(R Z7670 u28 28),(R u15 Z619 15)⟩,⟨Z1644,(R (R Z5470 u36 36) u100 100),Z1644,Z1644⟩,⟨(R u113 Z2570 113),Z6159,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3324,Z6868,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z7094 u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4965 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2013,Z5747,Z2013,Z2013⟩,⟨(R u127 Z2840 127),Z6408,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z268,Z3817,Z7360,Z268⟩,⟨Z1185,(R (R Z5138 u36 36) u100 100),Z1185,Z1185⟩,⟨(R u44 Z2150 44),Z5860,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3002,Z6570,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4735 u76 76) u86 86),(R Z7528 u88 88),(R u1 Z423 1)⟩,⟨Z1491,(R Z5370 u86 86),Z1491,Z1491⟩,⟨(R Z2369 u38 38),Z6059,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3200,Z6721,Z3200,Z3200⟩⟩,⟨⟨Z680,Z4855,Z7696,Z680⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5535 u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2623 113),Z6260,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,Z6917,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R Z7124 u110 110),Z88⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5773 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2878,(R Z6463 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z305 15),Z3868,(R Z7409 u88 88),(R u15 Z305 15)⟩,⟨Z1248,Z5168,Z1248,Z1248⟩,⟨Z2189,Z5955,Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z6615 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,Z4753,(R Z7556 u88 88),Z471⟩,⟨Z1510,(R Z5398 u86 86),Z1510,Z1510⟩,⟨(R u44 Z2467 44),(R Z6087 u110 110),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3237 63),Z6790,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z714,Z4884,Z7751,Z714⟩,⟨(R Z1812 u100 100),(R Z5569 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2678,Z6306,Z2678,Z2678⟩,⟨Z3463,(R Z6952 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7157,Z141⟩,⟨Z1065,(R Z5047 u76 76),Z1065,Z1065⟩,⟨Z2104,Z5818,Z2104,Z2104⟩,⟨(R u49 Z2917 49),Z6503,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z353,Z4039,(R Z7490 u88 88),Z353⟩,⟨(R (R Z1310 u18 18) u28 28),Z5190,(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨(R u44 Z2252 44),Z5996,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3099,Z6646,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z518 15),(R Z4795 u86 86),Z7631,(R u15 Z518 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5421 u36 36) u90 90) u100 100),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),(R Z6116 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6818 u28 28),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u79 Z744 79),Z4903,Z7852,(R u79 Z744 79)⟩,⟨(R u102 Z1906 102),Z5650,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2732 113),Z6343,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,(R Z6988 u110 110),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z7079,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R (R Z4952 u76 76) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,(R (R Z5713 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2790,(R (R Z6386 u88 88) u110 110),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R Z7332 u28 28),(R u65 Z226 65)⟩,⟨Z1153,(R Z5103 u90 90),Z1153,Z1153⟩,⟨(R u44 Z2138 44),Z5846,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2972,(R Z6554 u110 110),Z2972,Z2972⟩⟩,⟨⟨Z394,(R (R Z4579 u36 36) u100 100),(R Z7513 u88 88),Z394⟩,⟨Z1447,(R Z5349 u86 86),Z1447,Z1447⟩,⟨(R Z2345 u110 110),Z6038,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3163 127),Z6703,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4831,(R Z7675 u28 28),(R u15 Z634 15)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5492,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6167,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3351,Z6881,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R Z7110 u28 28),(R u1 Z42 1)⟩,⟨(R Z939 u20 20),(R (R Z4974 u76 76) u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2024,(R (R Z5761 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u127 Z2849 127),Z6419,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3829,(R Z7393 u110 110),(R Z272 u38 38)⟩,⟨Z1192,Z5145,Z1192,Z1192⟩,⟨Z2154,Z5866,Z2154,Z2154⟩,⟨Z3012,Z6590,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z440 65),(R Z4739 u76 76),(R Z7532 u88 88),(R u65 Z440 65)⟩,⟨Z1497,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1497,Z1497⟩,⟨Z2401,Z6066,Z2401,Z2401⟩,⟨Z3210,(R Z6734 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z690,(R (R Z4860 u36 36) u100 100),Z7715,Z690⟩,⟨(R u102 Z1756 102),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2634 113),Z6282,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,Z6929,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,Z7130,(R u1 Z100 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u102 Z2059 102),(R (R Z5777 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2884,(R (R Z6479 u28 28) u110 110),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z318 15),Z3876,(R Z7433 u28 28),(R u15 Z318 15)⟩,⟨Z1274,Z5174,Z1274,Z1274⟩,⟨Z2229,Z5970,Z2229,Z2229⟩,⟨(R u127 Z3051 127),Z6620,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z481,Z4761,(R Z7564 u88 88),Z481⟩,⟨Z1514,(R Z5402 u86 86),Z1514,Z1514⟩,⟨(R (R Z2504 u110 110) u128 128),Z6092,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨(R u63 Z3244 63),(R Z6795 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z721 u110 110),Z4888,Z7758,(R Z721 u110 110)⟩,⟨Z1817,(R Z5580 u90 90),Z1817,Z1817⟩,⟨(R u84 Z2686 84),Z6314,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3498,(R Z6958 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3745,Z7170,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5052 u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2109,Z5823,Z2109,Z2109⟩,⟨(R u49 Z2929 49),(R Z6519 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z359,(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7494 u88 88),Z359⟩,⟨(R Z1364 u28 28),(R Z5315 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2261 44),Z6004,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3118 u108 108) u128 128),Z6652,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4799 u90 90),(R Z7636 u28 28),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5440,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6127,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),Z6832,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1951 102),(R (R Z5668 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2743 113),(R Z6350 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3547,Z6998,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7085 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1990,Z5727,Z1990,Z1990⟩,⟨(R Z2801 u86 86),(R Z6392 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3795,Z7345,(R u65 Z239 65)⟩,⟨Z1171,(R Z5112 u90 90),Z1171,Z1171⟩,⟨Z2142,Z5850,Z2142,Z2142⟩,⟨Z2986,Z6559,Z2986,Z2986⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4587 u36 36) u100 100),(R Z7519 u88 88),(R Z402 u88 88)⟩,⟨Z1470,(R Z5356 u86 86),Z1470,Z1470⟩,⟨Z2352,Z6043,Z2352,Z2352⟩,⟨Z3177,Z6710,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4839 u36 36) u100 100),(R Z7685 u28 28),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5503,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6238 u88 88),Z2594,Z2594⟩,⟨Z3359,(R Z6887 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3649,(R Z7115 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u84 Z949 84),(R Z4984 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2029,(R (R Z5765 u36 36) u100 100),Z2029,Z2029⟩,⟨Z2859,Z6440,Z2859,Z2859⟩⟩,⟨⟨(R u102 Z282 102),Z3841,(R Z7398 u88 88),(R u102 Z282 102)⟩,⟨Z1202,(R (R Z5151 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2171,Z5872,Z2171,Z2171⟩,⟨(R Z3016 u90 90),Z6596,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4744 u76 76),(R (R Z7542 u88 88) u110 110),(R u65 Z449 65)⟩,⟨Z1502,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6071,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3225 u128 128),Z6745,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z695,(R (R Z4865 u36 36) u100 100),(R Z7727 u110 110),Z695⟩,⟨(R Z1786 u36 36),(R (R (R Z5547 u36 36) u90 90) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,Z6288,Z2647,Z2647⟩,⟨Z3451,Z6935,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,Z7135,(R u65 Z117 65)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z5032 u76 76),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u102 Z2070 102),(R (R Z5781 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2891,(R Z6486 u28 28),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z334 79),Z3880,Z7441,(R u79 Z334 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5178,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2238 u108 108),Z5980,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),Z6627,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z503,Z4766,(R Z7571 u28 28),Z503⟩,⟨Z1518,(R Z5410 u86 86),Z1518,Z1518⟩,⟨(R u49 Z2511 49),Z6098,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),(R Z6799 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4895,Z7766,(R u15 Z730 15)⟩,⟨(R Z1893 u38 38),(R (R Z5609 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2700,Z6322,Z2700,Z2700⟩,⟨Z3506,(R Z6973 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3756,Z7296,(R u84 Z173 84)⟩,⟨Z1080,(R (R Z5074 u86 86) u90 90),Z1080,Z1080⟩,⟨Z2115,Z5828,Z2115,Z2115⟩,⟨(R u113 Z2940 113),Z6527,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,(R Z4292 u86 86),(R Z7500 u88 88),Z366⟩,⟨Z1371,(R Z5323 u86 86),Z1371,Z1371⟩,⟨Z2300,(R Z6016 u110 110),Z2300,Z2300⟩,⟨(R (R Z3123 u108 108) u128 128),Z6667,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4803 u36 36) u100 100),(R Z7645 u28 28),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5457,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z6136,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),Z6838,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4918 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1957 102),Z5692,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2753,(R Z6358 u88 88),Z2753,Z2753⟩,⟨Z3561,Z7021,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R Z7056 u28 28),(R u1 Z4 1)⟩,⟨Z758,(R (R Z4941 u76 76) u86 86),Z758,Z758⟩,⟨(R u102 Z1969 102),Z5704,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2776 u38 38),(R Z6366 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R Z7310 u88 88),(R u1 Z200 1)⟩,⟨Z1091,(R Z5084 u86 86),Z1091,Z1091⟩,⟨Z2130,Z5835,Z2130,Z2130⟩,⟨(R u113 Z2953 113),Z6538,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z378,Z4364,(R (R Z7505 u28 28) u88 88),Z378⟩,⟨Z1392,(R (R Z5329 u86 86) u90 90),Z1392,Z1392⟩,⟨Z2318,Z6023,Z2318,Z2318⟩,⟨(R u63 Z3137 63),(R Z6691 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4815 u90 90),(R Z7658 u28 28),(R u44 Z580 44)⟩,⟨(R Z1629 u28 28),(R (R Z5467 u36 36) u100 100),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2549 49),Z6148,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,Z6860,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R (R Z7091 u88 88) u110 110),(R u65 Z32 65)⟩,⟨(R u79 Z794 79),(R Z4962 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2007,Z5739,Z2007,Z2007⟩,⟨(R u63 Z2826 63),(R Z6399 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z258,Z3813,Z7352,Z258⟩,⟨(R Z1180 u88 88),(R (R Z5128 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2147 44),Z5857,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2992,Z6566,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z408 1),Z4716,(R Z7524 u88 88),(R u1 Z408 1)⟩,⟨Z1481,(R Z5366 u86 86),Z1481,Z1481⟩,⟨Z2361,(R Z6054 u28 28),Z2361,Z2361⟩,⟨Z3196,(R Z6717 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),Z4848,(R Z7693 u110 110),(R u79 Z660 79)⟩,⟨Z1712,(R Z5525 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2610 49),(R Z6248 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,Z6894,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3670,Z7120,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z969 u81 81),(R Z5005 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2050,(R (R Z5770 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2874,(R Z6454 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R Z294 u86 86),Z3860,(R Z7404 u88 88),(R Z294 u86 86)⟩,⟨Z1238,(R (R Z5156 u36 36) u100 100),Z1238,Z1238⟩,⟨(R Z2186 u108 108),(R Z5938 u110 110),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3030 63),Z6604,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z460,(R Z4749 u76 76),(R Z7550 u88 88),Z460⟩,⟨Z1507,(R Z5393 u86 86),Z1507,Z1507⟩,⟨Z2454,Z6078,Z2454,Z2454⟩,⟨(R u63 Z3233 63),Z6777,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z708,Z4879,Z7732,Z708⟩,⟨Z1808,(R Z5563 u90 90),Z1808,Z1808⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6295 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3458,(R (R Z6947 u28 28) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3729,(R Z7154 u110 110),(R u65 Z129 65)⟩,⟨Z1049,(R Z5041 u76 76),Z1049,Z1049⟩,⟨Z2083,(R (R Z5786 u36 36) u100 100),Z2083,Z2083⟩,⟨(R (R Z2910 u88 88) u128 128),Z6494,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3976 u76 76),Z7472,(R u79 Z344 79)⟩,⟨Z1298,Z5187,Z1298,Z1298⟩,⟨(R u44 Z2246 44),Z5991,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3082,(R Z6640 u110 110),Z3082,Z3082⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4789 u36 36) u86 86) u100 100),Z7595,(R (R Z511 u76 76) u90 90)⟩,⟨Z1536,(R Z5415 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z6112,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),Z6815,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4900,Z7830,(R u15 Z741 15)⟩,⟨(R u102 Z1900 102),(R (R Z5616 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2719 49),Z6338,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,Z6982,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z7070 u28 28),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R (R Z4949 u76 76) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5710 u36 36) u100 100),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2781,(R Z6375 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z213 1),Z3767,(R Z7317 u88 88),(R u1 Z213 1)⟩,⟨(R Z1102 u18 18),(R (R Z5092 u36 36) u100 100),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2135,Z5843,Z2135,Z2135⟩,⟨Z2965,Z6544,Z2965,Z2965⟩⟩,⟨⟨Z386,(R (R Z4575 u36 36) u100 100),(R (R Z7510 u28 28) u88 88),Z386⟩,⟨(R u84 Z1429 84),(R (R Z5337 u86 86) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2342 u110 110),Z6030,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3153 127),(R Z6699 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4823 u90 90),(R Z7671 u28 28),(R u15 Z621 15)⟩,⟨(R Z1653 u88 88),(R (R Z5471 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6160,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3325,(R Z6878 u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R Z7107 u28 28),(R u1 Z37 1)⟩,⟨(R u84 (R u82 Z906 82) 84),(R (R Z4968 u76 76) u90 90),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2015,Z5749,Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6410,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3823,Z7368,(R Z269 u38 38)⟩,⟨Z1186,Z5141,Z1186,Z1186⟩,⟨(R u44 Z2151 44),Z5863,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3003,Z6574,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z426 1),(R Z4736 u76 76),(R Z7529 u88 88),(R u1 Z426 1)⟩,⟨Z1494,(R Z5371 u86 86),Z1494,Z1494⟩,⟨(R Z2370 u38 38),Z6062,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3201,Z6722,Z3201,Z3201⟩⟩,⟨⟨Z682,Z4856,(R Z7701 u110 110),Z682⟩,⟨(R Z1736 u36 36),(R Z5536 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2624 113),Z6264,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,(R Z6918 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,Z7125,(R u1 Z90 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2054 u38 38),(R (R Z5774 u36 36) u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2881,(R Z6464 u28 28),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R Z7410 u88 88),(R u15 Z308 15)⟩,⟨Z1259,Z5170,Z1259,Z1259⟩,⟨(R u44 Z2191 44),Z5956,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3045 127),(R Z6616 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R Z4754 u90 90),(R (R Z7561 u88 88) u110 110),Z472⟩,⟨Z1511,(R Z5399 u86 86),Z1511,Z1511⟩,⟨Z2478,(R Z6088 u110 110),Z2478,Z2478⟩,⟨(R u63 Z3238 63),Z6791,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,Z4885,Z7752,Z718⟩,⟨(R Z1813 u100 100),(R Z5571 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u84 Z2680 84),Z6310,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3464,(R (R Z6955 u88 88) u110 110),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z146,Z3741,(R Z7159 u110 110),Z146⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5049 u76 76),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2105,Z5819,Z2105,Z2105⟩,⟨(R u49 Z2920 49),Z6504,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z354,Z4044,(R Z7491 u88 88),Z354⟩,⟨(R (R Z1314 u18 18) u28 28),Z5191,(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R u44 Z2254 44),Z5998,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3101,Z6647,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),(R Z4796 u86 86),Z7632,(R u15 Z519 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5424 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),Z6120,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R Z6827 u28 28),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4905 u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,(R (R Z5653 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2733 113),Z6344,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3542,Z6989,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z7082 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4953 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1978,(R (R Z5714 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u102 Z2791 102),(R (R Z6388 u88 88) u110 110),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R Z7334 u28 28),(R u65 Z227 65)⟩,⟨Z1154,(R Z5104 u90 90),Z1154,Z1154⟩,⟨(R u44 Z2139 44),Z5847,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2978,(R Z6555 u110 110),Z2978,Z2978⟩⟩,⟨⟨Z397,(R (R Z4583 u36 36) u100 100),(R Z7515 u88 88),Z397⟩,⟨Z1452,(R Z5350 u86 86),Z1452,Z1452⟩,⟨Z2347,Z6039,Z2347,Z2347⟩,⟨(R u127 Z3164 127),Z6704,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4834,(R Z7677 u28 28),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5493,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z6168,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,Z6882,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R Z7111 u28 28),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R (R Z4975 u76 76) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2025,(R (R Z5762 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u127 Z2850 127),Z6428,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3830,(R Z7394 u110 110),(R Z273 u38 38)⟩,⟨Z1196,Z5147,Z1196,Z1196⟩,⟨Z2155,Z5867,Z2155,Z2155⟩,⟨(R Z3013 u90 90),Z6592,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4740 u76 76),(R (R Z7535 u88 88) u110 110),(R u65 Z441 65)⟩,⟨Z1499,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6067,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3212,(R Z6736 u28 28),Z3212,Z3212⟩⟩,⟨⟨Z691,(R (R Z4861 u36 36) u100 100),Z7716,Z691⟩,⟨(R Z1762 u100 100),(R (R (R Z5544 u36 36) u90 90) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2635 113),Z6284,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,Z6930,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3692,Z7131,(R u1 Z104 1)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u102 Z2060 102),(R (R Z5778 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2885,(R (R Z6480 u28 28) u110 110),Z2885,Z2885⟩⟩,⟨⟨(R u15 Z320 15),Z3877,Z7434,(R u15 Z320 15)⟩,⟨Z1280,Z5175,Z1280,Z1280⟩,⟨Z2230,(R Z5974 u88 88),Z2230,Z2230⟩,⟨(R u127 Z3056 127),Z6622,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z483,Z4763,(R Z7565 u88 88),Z483⟩,⟨Z1515,(R Z5404 u86 86),Z1515,Z1515⟩,⟨(R (R Z2505 u108 108) u128 128),Z6094,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R u63 Z3247 63),(R Z6796 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z722 u110 110),Z4890,(R Z7763 u110 110),(R Z722 u110 110)⟩,⟨Z1871,(R Z5581 u90 90),Z1871,Z1871⟩,⟨(R u84 Z2688 84),Z6316,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3500,Z6970,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3746,Z7171,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1075 u81 81),(R Z5053 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2110,Z5824,Z2110,Z2110⟩,⟨(R u49 Z2930 49),(R Z6520 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z360,(R Z4272 u86 86),(R (R Z7497 u88 88) u110 110),Z360⟩,⟨(R Z1366 u28 28),(R Z5316 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6008,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3119 u128 128),(R Z6660 u110 110),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z4800,(R Z7640 u28 28),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5451,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z6128,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R Z6835 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4914 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1953 102),(R (R Z5669 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2744 113),(R Z6352 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3553,Z6999,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7086 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),(R Z4958 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2001,Z5733,Z2001,Z2001⟩,⟨Z2806,(R Z6393 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z244,Z3799,Z7346,Z244⟩,⟨Z1174,(R Z5114 u90 90),Z1174,Z1174⟩,⟨Z2143,Z5851,Z2143,Z2143⟩,⟨Z2988,Z6560,Z2988,Z2988⟩⟩,⟨⟨(R Z403 u88 88),Z4665,(R Z7520 u88 88),(R Z403 u88 88)⟩,⟨Z1471,(R Z5360 u86 86),Z1471,Z1471⟩,⟨Z2354,Z6044,Z2354,Z2354⟩,⟨Z3185,Z6711,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z656 79),Z4842,(R Z7686 u28 28),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5504,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6240 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3372,(R Z6889 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R Z7116 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z950 84),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2030,(R (R Z5766 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2860,Z6444,Z2860,Z2860⟩⟩,⟨⟨Z284,Z3842,(R (R Z7399 u28 28) u88 88),Z284⟩,⟨(R Z1205 u20 20),(R (R Z5152 u36 36) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2172,Z5883,Z2172,Z2172⟩,⟨(R Z3017 u90 90),Z6599,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4745 u76 76),(R Z7543 u88 88),(R u65 Z450 65)⟩,⟨Z1503,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6072,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3226 u110 110) u128 128),Z6746,(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨Z697,(R (R Z4866 u36 36) u100 100),(R Z7728 u110 110),Z697⟩,⟨(R Z1787 u36 36),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,Z6290,Z2652,Z2652⟩,⟨Z3452,Z6936,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,Z7136,(R u65 Z118 65)⟩,⟨Z1023,(R Z5037 u76 76),Z1023,Z1023⟩,⟨(R u102 Z2071 102),(R (R Z5782 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2897,(R Z6487 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z335 79),Z3881,Z7442,(R u79 Z335 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5179,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2240 u108 108),(R Z5982 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),Z6628,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4767,(R Z7575 u28 28),(R (R Z506 u76 76) u90 90)⟩,⟨Z1519,(R Z5411 u86 86),Z1519,Z1519⟩,⟨(R u49 Z2513 49),Z6099,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3256 127),(R (R Z6802 u88 88) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4896,Z7767,(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),(R (R Z5610 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2701 49),Z6323,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,(R Z6975 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3758,Z7305,(R u84 Z179 84)⟩,⟨Z1084,(R Z5077 u86 86),Z1084,Z1084⟩,⟨Z2116,Z5829,Z2116,Z2116⟩,⟨(R u113 Z2943 113),Z6528,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z369,(R Z4300 u86 86),(R (R Z7501 u28 28) u88 88),Z369⟩,⟨Z1382,(R Z5324 u86 86),Z1382,Z1382⟩,⟨Z2303,Z6018,Z2303,Z2303⟩,⟨Z3124,Z6668,Z3124,Z3124⟩⟩,⟨⟨Z567,Z4809,(R Z7646 u28 28),Z567⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5461,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6139,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),Z6841,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4919 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1960 102),Z5694,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2755,(R Z6360 u88 88),Z2755,Z2755⟩,⟨Z3563,Z7034,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,Z7057,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5705,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R Z2777 u38 38),(R Z6370 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3763,(R Z7311 u88 88),(R u1 Z201 1)⟩,⟨Z1092,(R Z5085 u86 86),Z1092,Z1092⟩,⟨Z2131,Z5838,Z2131,Z2131⟩,⟨(R u113 Z2955 113),Z6539,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z379,(R (R Z4513 u36 36) u100 100),(R (R Z7506 u28 28) u88 88),Z379⟩,⟨Z1393,(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),Z1393,Z1393⟩,⟨Z2319,Z6024,Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z6692 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z586 u28 28),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z7664 u28 28),(R Z586 u28 28)⟩,⟨Z1630,(R (R Z5468 u36 36) u100 100),Z1630,Z1630⟩,⟨(R u113 Z2568 113),(R Z6155 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,Z6866,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3632,(R Z7092 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4963 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2009,Z5743,Z2009,Z2009⟩,⟨(R u127 Z2834 127),(R Z6400 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z259,Z3814,Z7353,Z259⟩,⟨Z1181,Z5131,Z1181,Z1181⟩,⟨(R u44 Z2148 44),Z5858,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2994,Z6567,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z414 1),Z4731,(R Z7525 u88 88),(R u1 Z414 1)⟩,⟨Z1482,(R Z5367 u86 86),Z1482,Z1482⟩,⟨Z2364,(R Z6055 u28 28),Z2364,Z2364⟩,⟨Z3197,(R Z6719 u28 28),Z3197,Z3197⟩⟩,⟨⟨Z671,(R (R Z4849 u36 36) u100 100),Z7694,Z671⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5531 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2621 113),Z6250,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,Z6898,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,Z7121,(R u65 Z70 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z5008 u76 76),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5771 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2875,(R Z6458 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z300,Z3861,(R (R Z7407 u88 88) u110 110),Z300⟩,⟨Z1239,Z5165,Z1239,Z1239⟩,⟨(R Z2187 u110 110),Z5942,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3031 63),Z6607,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z465,(R Z4750 u76 76),(R Z7551 u88 88),Z465⟩,⟨Z1508,(R Z5395 u86 86),Z1508,Z1508⟩,⟨(R u44 Z2465 44),Z6079,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3234 63),(R Z6779 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z709,Z4880,Z7746,Z709⟩,⟨Z1809,(R Z5567 u90 90),Z1809,Z1809⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6296 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3460,(R Z6948 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7155,(R u65 Z130 65)⟩,⟨Z1063,(R Z5043 u76 76),Z1063,Z1063⟩,⟨Z2084,(R (R Z5787 u36 36) u100 100),Z2084,Z2084⟩,⟨(R (R Z2911 u88 88) u128 128),Z6495,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z346 79),Z4036,Z7486,(R u79 Z346 79)⟩,⟨Z1307,Z5188,Z1307,Z1307⟩,⟨(R u44 Z2248 44),Z5992,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3085 44),Z6642,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z512,(R Z4792 u86 86),Z7596,Z512⟩,⟨Z1542,(R Z5416 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2525 113),(R Z6113 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),Z6816,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4901,(R Z7839 u110 110),(R u79 Z742 79)⟩,⟨(R u102 Z1901 102),Z5647,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2727 113),Z6340,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3531,Z6983,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3593,Z7071,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R (R Z4950 u76 76) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5711 u36 36) u100 100),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u102 Z2782 102),(R Z6376 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R Z7318 u88 88),(R u65 Z221 65)⟩,⟨Z1129,Z5099,Z1129,Z1129⟩,⟨Z2136,Z5844,Z2136,Z2136⟩,⟨Z2966,Z6547,Z2966,Z2966⟩⟩,⟨⟨Z390,(R (R Z4576 u36 36) u100 100),(R (R Z7511 u28 28) u88 88),Z390⟩,⟨(R u84 Z1438 84),(R (R Z5339 u86 86) u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2343 u110 110),Z6031,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3154 127),(R Z6700 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4825 u90 90),(R Z7672 u28 28),(R u15 Z622 15)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5472 u36 36) u100 100),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2572 113),Z6163,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3327,(R Z6879 u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z7108 u28 28),(R u1 Z39 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2016,Z5750,Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6412,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3826,Z7381,(R Z270 u38 38)⟩,⟨Z1190,Z5143,Z1190,Z1190⟩,⟨(R u44 Z2152 44),Z5864,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3005,Z6580,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4737 u76 76) u90 90),(R Z7530 u88 88),(R u65 Z434 65)⟩,⟨Z1495,(R Z5372 u86 86),Z1495,Z1495⟩,⟨(R Z2372 u38 38),Z6063,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3203,Z6728,Z3203,Z3203⟩⟩,⟨⟨Z688,Z4857,Z7703,Z688⟩,⟨(R Z1737 u38 38),(R Z5539 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2632 113),Z6272,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,(R Z6920 u28 28),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,Z7126,(R u1 Z91 1)⟩,⟨(R u84 Z1005 84),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5775 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2882,(R Z6472 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R Z7423 u28 28),(R u15 Z309 15)⟩,⟨Z1260,Z5172,Z1260,Z1260⟩,⟨(R u44 Z2197 44),Z5966,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3049 127),Z6618,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z475,Z4757,(R (R Z7562 u88 88) u110 110),Z475⟩,⟨Z1512,(R Z5400 u86 86),Z1512,Z1512⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6090,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨(R u63 Z3239 63),(R Z6793 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z719 u110 110),Z4886,Z7753,(R Z719 u110 110)⟩,⟨(R Z1814 u100 100),(R Z5573 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u84 Z2682 84),Z6311,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3465,(R Z6956 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3742,Z7162,Z152⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5050 u76 76),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2107,Z5820,Z2107,Z2107⟩,⟨(R u49 Z2921 49),Z6508,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z356,(R Z4064 u76 76),(R Z7492 u88 88),Z356⟩,⟨Z1341,(R (R Z5313 u86 86) u90 90),Z1341,Z1341⟩,⟨(R u44 Z2255 44),Z6002,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3106,Z6648,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z531 15),(R Z4797 u86 86),(R Z7633 u28 28),(R u15 Z531 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5428 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2530 113),(R Z6123 u28 28),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z6829,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4906 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1913,Z5656,Z1913,Z1913⟩,⟨(R u113 Z2738 113),Z6346,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3543,Z6990,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R Z7083 u28 28) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z4954 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1981,(R (R Z5715 u36 36) u100 100),Z1981,Z1981⟩,⟨(R u102 Z2793 102),(R Z6390 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R Z7341 u28 28),(R u65 Z232 65)⟩,⟨Z1167,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1167,Z1167⟩,⟨(R u44 Z2140 44),Z5848,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2981,(R Z6556 u110 110),Z2981,Z2981⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4584 u36 36) u100 100),(R Z7516 u88 88),(R Z400 u88 88)⟩,⟨Z1468,(R Z5352 u86 86),Z1468,Z1468⟩,⟨Z2349,Z6040,Z2349,Z2349⟩,⟨(R u127 Z3165 127),Z6707,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4835,(R (R Z7682 u28 28) u110 110),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5495,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6234,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3353,Z6883,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R Z7112 u28 28),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R (R Z4976 u76 76) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2027,(R (R Z5763 u36 36) u100 100),Z2027,Z2027⟩,⟨(R u127 Z2852 127),(R Z6436 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z275,Z3831,Z7395,Z275⟩,⟨Z1197,(R (R Z5149 u36 36) u100 100),Z1197,Z1197⟩,⟨Z2156,Z5869,Z2156,Z2156⟩,⟨(R Z3014 u90 90),Z6594,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7536 u88 88),(R u65 Z446 65)⟩,⟨Z1500,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6068,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3221,Z6737,Z3221,Z3221⟩⟩,⟨⟨Z692,(R (R Z4863 u36 36) u100 100),Z7717,Z692⟩,⟨Z1765,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2636 113),Z6286,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,(R Z6932 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R Z7133 u110 110),(R u65 Z115 65)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2065,(R (R Z5779 u36 36) u100 100),Z2065,Z2065⟩,⟨Z2886,(R Z6482 u28 28),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z328 79),Z3878,Z7435,(R u79 Z328 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5176,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2236 u108 108),(R Z5975 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),Z6623,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z484,Z4764,(R Z7566 u88 88),Z484⟩,⟨Z1516,(R Z5407 u86 86),Z1516,Z1516⟩,⟨(R u49 Z2509 49),Z6095,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),(R Z6797 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z723 u110 110),Z4892,(R Z7764 u110 110),(R Z723 u110 110)⟩,⟨Z1886,(R Z5583 u90 90),Z1886,Z1886⟩,⟨(R u84 Z2691 84),Z6318,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3501,(R Z6971 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3747,Z7172,(R (R Z166 u20 20) u36 36)⟩,⟨Z1078,(R Z5054 u76 76),Z1078,Z1078⟩,⟨Z2112,Z5825,Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z6522,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z364,(R (R (R Z4273 u36 36) u86 86) u100 100),(R Z7498 u88 88),Z364⟩,⟨Z1369,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1369,Z1369⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6014 u110 110),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6663,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4801,(R Z7641 u28 28),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5453,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6131,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3270 63),Z6836,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4916 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1954 102),(R (R Z5670 u36 36) u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2745 113),(R (R Z6354 u28 28) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3555,(R Z7018 u110 110),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R Z7087 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R Z4959 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2002,Z5734,Z2002,Z2002⟩,⟨(R u63 Z2814 63),(R Z6394 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3800,(R Z7349 u110 110),Z247⟩,⟨(R Z1176 u88 88),(R (R Z5117 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,Z5853,Z2144,Z2144⟩,⟨Z2989,Z6562,Z2989,Z2989⟩⟩,⟨⟨(R Z404 u88 88),Z4669,(R Z7521 u88 88),(R Z404 u88 88)⟩,⟨Z1478,(R Z5361 u86 86),Z1478,Z1478⟩,⟨Z2355,(R Z6046 u88 88),Z2355,Z2355⟩,⟨Z3191,Z6712,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z657 79),Z4845,(R Z7687 u28 28),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5506,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),Z6242,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3373,Z6890,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R Z7117 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z951 84),(R Z4995 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2038,(R (R Z5767 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2870,Z6446,Z2870,Z2870⟩⟩,⟨⟨(R u102 Z286 102),Z3847,(R Z7400 u88 88),(R u102 Z286 102)⟩,⟨(R Z1208 u20 20),(R (R Z5153 u36 36) u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2182,Z5890,Z2182,Z2182⟩,⟨Z3018,Z6600,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R Z4746 u76 76),(R Z7546 u88 88),(R u65 Z452 65)⟩,⟨Z1504,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6074,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3227 u110 110) u128 128),Z6747,(R (R Z3227 u110 110) u128 128),(R (R Z3227 u110 110) u128 128)⟩⟩,⟨⟨Z702,(R (R Z4867 u36 36) u100 100),(R Z7729 u110 110),Z702⟩,⟨(R Z1788 u36 36),(R (R (R Z5549 u36 36) u90 90) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2668 u36 36),Z6291,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3454,Z6943,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,Z7144,(R u65 Z126 65)⟩,⟨Z1025,(R Z5038 u76 76),Z1025,Z1025⟩,⟨(R u102 Z2072 102),(R (R Z5783 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2906 u128 128),(R Z6488 u28 28),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z340 79),Z3882,Z7445,(R u79 Z340 79)⟩,⟨(R Z1287 u81 81),Z5183,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,(R Z5984 u28 28),Z2241,Z2241⟩,⟨Z3068,Z6631,Z3068,Z3068⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4784 u86 86),(R Z7576 u28 28),(R (R Z508 u76 76) u90 90)⟩,⟨Z1520,(R Z5412 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2514 49),Z6100,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R Z6803 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4897,Z7768,(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),(R (R Z5613 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2705 49),Z6324,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3519,(R Z6979 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3759,(R Z7307 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1085,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1085,Z1085⟩,⟨Z2119,Z5831,Z2119,Z2119⟩,⟨(R u113 Z2946 113),Z6532,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z372,(R Z4305 u86 86),(R (R Z7502 u28 28) u88 88),Z372⟩,⟨Z1388,(R Z5325 u86 86),Z1388,Z1388⟩,⟨Z2304,Z6019,Z2304,Z2304⟩,⟨(R u63 Z3125 63),Z6671,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u44 Z569 44),Z4810,(R Z7649 u28 28),(R u44 Z569 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5462,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z6140,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),Z6845,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4920 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1962 102),Z5696,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2757,(R Z6362 u88 88),Z2757,Z2757⟩,⟨Z3566,Z7035,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z7066,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R (R Z4945 u76 76) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5706,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R Z2778 u38 38),(R Z6372 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3764,(R Z7313 u88 88),(R u1 Z206 1)⟩,⟨Z1096,(R Z5086 u86 86),Z1096,Z1096⟩,⟨Z2133,Z5839,Z2133,Z2133⟩,⟨(R u113 Z2956 113),Z6542,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z380,(R (R Z4515 u36 36) u100 100),(R (R (R Z7508 u28 28) u88 88) u110 110),Z380⟩,⟨(R u84 Z1425 84),(R (R Z5333 u86 86) u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2338,Z6027,Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R Z6695 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,(R Z4819 u90 90),(R Z7665 u28 28),Z618⟩,⟨(R Z1631 u28 28),(R (R Z5469 u36 36) u100 100),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2569 113),(R Z6156 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3321,Z6867,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7093 u88 88),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4964 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2010,Z5746,Z2010,Z2010⟩,⟨(R u127 Z2837 127),(R Z6402 u28 28),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z261,Z3816,Z7355,Z261⟩,⟨Z1184,Z5137,Z1184,Z1184⟩,⟨(R u44 Z2149 44),Z5859,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2997,Z6568,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z415 1),(R Z4733 u76 76),(R (R Z7527 u88 88) u110 110),(R u1 Z415 1)⟩,⟨Z1490,(R Z5369 u86 86),Z1490,Z1490⟩,⟨Z2367,(R Z6056 u28 28),Z2367,Z2367⟩,⟨Z3199,Z6720,Z3199,Z3199⟩⟩,⟨⟨Z676,Z4852,Z7695,Z676⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5532 u36 36) u90 90) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2622 113),Z6256,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3393,Z6900,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3684,Z7122,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5772 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2877,(R Z6460 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u15 Z302 15),Z3866,(R Z7408 u88 88),(R u15 Z302 15)⟩,⟨Z1242,Z5167,Z1242,Z1242⟩,⟨(R (R Z2188 u108 108) u110 110),Z5954,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u63 Z3036 63),Z6608,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z470,(R Z4752 u86 86),(R (R Z7553 u88 88) u110 110),Z470⟩,⟨Z1509,(R Z5397 u86 86),Z1509,Z1509⟩,⟨(R u44 Z2466 44),Z6080,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3235 63),Z6782,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z711,Z4881,(R Z7750 u110 110),Z711⟩,⟨Z1811,(R Z5568 u90 90),Z1811,Z1811⟩,⟨(R (R Z2673 u20 20) u36 36),Z6298,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3462,(R Z6949 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3737,Z7156,Z139⟩,⟨Z1064,(R Z5045 u76 76),Z1064,Z1064⟩,⟨Z2096,(R (R Z5788 u36 36) u100 100),Z2096,Z2096⟩,⟨Z2912,Z6496,Z2912,Z2912⟩⟩,⟨⟨Z349,Z4037,(R (R Z7489 u28 28) u88 88),Z349⟩,⟨(R (R Z1309 u18 18) u28 28),Z5189,(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨(R u44 Z2249 44),Z5994,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3093 u28 28),Z6644,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4793 u86 86),Z7630,(R u15 Z513 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5417 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),(R Z6115 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3262 127),Z6817,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4902,(R Z7850 u110 110),(R u79 Z743 79)⟩,⟨(R u102 Z1905 102),Z5648,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2731 113),Z6342,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,Z6985,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,Z7072,(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R (R Z4951 u76 76) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5712 u36 36) u100 100),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u102 Z2787 102),(R Z6380 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3771,(R Z7319 u88 88),(R u65 Z225 65)⟩,⟨Z1130,Z5100,Z1130,Z1130⟩,⟨(R u44 Z2137 44),Z5845,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2969,Z6548,Z2969,Z2969⟩⟩,⟨⟨Z392,(R (R Z4577 u36 36) u100 100),(R Z7512 u88 88),Z392⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5342 u36 36) u86 86) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2344 u110 110),Z6032,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3162 127),Z6702,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4828 u36 36) u100 100),(R (R Z7674 u28 28) u110 110),(R u15 Z631 15)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5484,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2573 113),Z6164,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3328,(R Z6880 u110 110),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z7109 u28 28),(R u1 Z40 1)⟩,⟨Z917,(R (R Z4972 u76 76) u90 90),Z917,Z917⟩,⟨Z2022,Z5751,Z2022,Z2022⟩,⟨(R u127 Z2847 127),Z6416,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3828,Z7382,(R Z271 u38 38)⟩,⟨Z1191,Z5144,Z1191,Z1191⟩,⟨Z2153,Z5865,Z2153,Z2153⟩,⟨Z3008,(R Z6588 u110 110),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z437 65),(R Z4738 u76 76),(R Z7531 u88 88),(R u65 Z437 65)⟩,⟨Z1496,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1496,Z1496⟩,⟨(R Z2374 u38 38),Z6064,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3208,Z6729,Z3208,Z3208⟩⟩,⟨⟨Z689,Z4858,(R Z7714 u110 110),Z689⟩,⟨(R u102 Z1755 102),(R Z5541 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2633 113),(R Z6280 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,Z6921,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,Z7127,(R u1 Z92 1)⟩,⟨(R u84 Z1006 84),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u102 Z2058 102),(R (R Z5776 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2883,(R (R Z6478 u28 28) u110 110),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z315 15),Z3875,(R Z7432 u28 28),(R u15 Z315 15)⟩,⟨Z1273,Z5173,Z1273,Z1273⟩,⟨(R u44 Z2198 44),Z5968,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3050 127),Z6619,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z478,(R (R Z4758 u36 36) u100 100),(R (R Z7563 u88 88) u110 110),Z478⟩,⟨Z1513,(R Z5401 u86 86),Z1513,Z1513⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6091,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨(R u63 Z3241 63),(R (R Z6794 u28 28) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z720 u110 110),Z4887,(R Z7755 u110 110),(R Z720 u110 110)⟩,⟨(R Z1815 u100 100),(R Z5577 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,Z6312,Z2684,Z2684⟩,⟨Z3467,(R Z6957 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3743,(R Z7169 u110 110),(R Z163 u36 36)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5051 u76 76),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2108,Z5822,Z2108,Z2108⟩,⟨(R u49 Z2926 49),Z6512,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z357,(R (R (R Z4081 u36 36) u76 76) u100 100),(R Z7493 u88 88),Z357⟩,⟨(R Z1362 u28 28),(R Z5314 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2258 44),Z6003,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3112,Z6651,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z550 79),(R Z4798 u86 86),(R Z7634 u28 28),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5430 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6124 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),Z6831,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4910 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R (R Z5665 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6348,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3546,Z6994,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7084 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),(R Z4955 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1989,(R (R Z5716 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u102 Z2796 102),(R Z6391 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,Z7343,(R u65 Z237 65)⟩,⟨Z1168,(R Z5108 u90 90),Z1168,Z1168⟩,⟨Z2141,Z5849,Z2141,Z2141⟩,⟨Z2984,Z6558,Z2984,Z2984⟩⟩,⟨⟨Z401,(R (R Z4585 u36 36) u100 100),(R (R Z7518 u88 88) u110 110),Z401⟩,⟨Z1469,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1469,Z1469⟩,⟨Z2351,Z6042,Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z6708,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4836,(R (R Z7683 u28 28) u110 110),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5502,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6236,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3357,Z6885,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R (R Z7114 u28 28) u110 110),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R (R Z4978 u76 76) u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2028,(R (R Z5764 u36 36) u100 100),Z2028,Z2028⟩,⟨Z2855,Z6438,Z2855,Z2855⟩⟩,⟨⟨(R u102 Z277 102),Z3832,Z7397,(R u102 Z277 102)⟩,⟨Z1198,(R (R Z5150 u36 36) u100 100),Z1198,Z1198⟩,⟨Z2170,Z5870,Z2170,Z2170⟩,⟨(R Z3015 u90 90),Z6595,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4743 u76 76),(R Z7538 u88 88),(R u65 Z447 65)⟩,⟨Z1501,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6070,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3224 u110 110) u128 128),Z6739,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨Z694,(R (R Z4864 u36 36) u100 100),(R Z7719 u110 110),Z694⟩,⟨Z1783,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1783,Z1783⟩,⟨Z2645,Z6287,Z2645,Z2645⟩,⟨Z3437,(R Z6934 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,Z7134,(R u65 Z116 65)⟩,⟨(R u84 Z1016 84),(R Z5029 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2066,(R (R Z5780 u36 36) u100 100),Z2066,Z2066⟩,⟨Z2888,(R Z6484 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z331 79),Z3879,Z7437,(R u79 Z331 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5177,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2237 u108 108),Z5978,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),Z6624,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,Z4765,(R Z7567 u28 28),Z492⟩,⟨Z1517,(R Z5408 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2510 49),Z6096,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),(R Z6798 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4894,(R Z7765 u110 110),(R u15 Z728 15)⟩,⟨(R Z1892 u38 38),(R Z5585 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2694 u100 100),Z6319,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3505,(R Z6972 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3749,(R Z7293 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z1079,(R Z5055 u76 76),Z1079,Z1079⟩,⟨Z2113,Z5827,Z2113,Z2113⟩,⟨Z2935,Z6524,Z2935,Z2935⟩⟩,⟨⟨Z365,(R (R (R Z4276 u36 36) u86 86) u100 100),(R Z7499 u88 88),Z365⟩,⟨Z1370,(R Z5320 u86 86),Z1370,Z1370⟩,⟨Z2295,(R Z6015 u110 110),Z2295,Z2295⟩,⟨(R (R Z3122 u108 108) u128 128),Z6664,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4802,(R Z7642 u28 28),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5454 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,Z6132,Z2541,Z2541⟩,⟨(R u63 Z3271 63),Z6837,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4917 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1956 102),(R (R Z5671 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2750,(R (R Z6356 u28 28) u88 88),Z2750,Z2750⟩,⟨Z3560,Z7020,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R Z7088 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z792 79),(R Z4960 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2004,Z5735,Z2004,Z2004⟩,⟨(R u63 Z2815 63),(R Z6396 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z3810,Z7350,Z249⟩,⟨(R Z1177 u88 88),Z5120,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,Z5854,Z2145,Z2145⟩,⟨Z2990,Z6563,Z2990,Z2990⟩⟩,⟨⟨(R Z405 u88 88),Z4680,(R Z7522 u88 88),(R Z405 u88 88)⟩,⟨Z1479,(R Z5362 u86 86),Z1479,Z1479⟩,⟨Z2358,(R Z6048 u88 88),Z2358,Z2358⟩,⟨Z3194,Z6713,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4846,Z7689,(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5507,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6244,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,Z6891,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3665,Z7118,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u84 Z952 84),(R Z5000 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2039,(R (R Z5768 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2871,Z6447,Z2871,Z2871⟩⟩,⟨⟨(R u102 Z288 102),Z3848,(R Z7401 u88 88),(R u102 Z288 102)⟩,⟨Z1235,(R (R Z5154 u36 36) u100 100),Z1235,Z1235⟩,⟨(R (R Z2183 u108 108) u110 110),Z5918,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u63 Z3019 63),Z6602,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z455,(R Z4747 u76 76),(R (R Z7548 u88 88) u110 110),Z455⟩,⟨Z1505,(R Z5390 u86 86),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6075,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3229 u110 110) u128 128),(R Z6765 u88 88),(R (R Z3229 u110 110) u128 128),(R (R Z3229 u110 110) u128 128)⟩⟩,⟨⟨Z703,Z4876,Z7730,Z703⟩,⟨(R Z1789 u36 36),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2669 u20 20),Z6292,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3455,Z6944,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,Z7149,(R u65 Z127 65)⟩,⟨Z1046,(R Z5039 u76 76),Z1046,Z1046⟩,⟨Z2076,(R (R Z5784 u36 36) u100 100),Z2076,Z2076⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6491 u28 28),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,Z7446,(R u79 Z341 79)⟩,⟨Z1294,Z5185,Z1294,Z1294⟩,⟨(R u44 Z2243 44),Z5986,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3071,Z6632,Z3071,Z3071⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4785 u86 86) u90 90),(R Z7577 u28 28),(R (R Z509 u76 76) u90 90)⟩,⟨Z1529,(R Z5413 u86 86),Z1529,Z1529⟩,⟨(R u49 Z2515 49),Z6106,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R Z6804 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4898,Z7796,(R u15 Z734 15)⟩,⟨Z1897,(R (R Z5614 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R Z6334 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R Z6980 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z194,Z3760,(R (R Z7308 u28 28) u88 88),Z194⟩,⟨Z1086,(R Z5081 u86 86),Z1086,Z1086⟩,⟨Z2121,Z5833,Z2121,Z2121⟩,⟨(R u113 Z2947 113),Z6534,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z376,(R Z4307 u86 86),(R (R Z7503 u28 28) u88 88),Z376⟩,⟨Z1389,(R Z5326 u86 86),Z1389,Z1389⟩,⟨Z2316,Z6020,Z2316,Z2316⟩,⟨(R u63 Z3127 63),Z6672,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z574 44),Z4811,(R Z7650 u28 28),(R u44 Z574 44)⟩,⟨Z1606,(R (R Z5465 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6143,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,Z6846,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4937 u76 76) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1963 102),Z5702,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2768,(R Z6363 u88 88),Z2768,Z2768⟩,⟨Z3572,Z7036,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34618 ok34618)
